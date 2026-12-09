/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "IPConstantPropagation.h"

#include <future>
#include <optional>

#include "AtomicStatCounter.h"
#include "ConfigFiles.h"
#include "ConstantEnvironment.h"
#include "ConstantPropagationAnalysis.h"
#include "ConstantPropagationState.h"
#include "ConstructorParams.h"
#include "Debug.h"
#include "DefinitelyAssignedIFields.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IPConstantPropagationAnalysis.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "PassManager.h"
#include "Purity.h"
#include "ScopedMetrics.h"
#include "Show.h"
#include "StaticFieldAccessAnalysis.h"
#include "StringBuilderAppendChain.h"
#include "Timer.h"
#include "Trace.h"
#include "Walkers.h"
#include "WrappedPrimitives.h"

namespace mog = method_override_graph;

namespace {

// Whether, for a given type, a non-top value represents useful information.
bool is_useful(DexType* type, const ConstantValue& value) {
  always_assert(!value.is_top());
  if (type::is_boolean(type)) {
    // Since a boolean value can only have 1 and 0 as values, "GEZ" tells us
    // nothing useful.
    return !value.equals(SignedConstantDomain(sign_domain::Interval::GEZ)) &&
           !value.equals(SignedConstantDomain(0, 1));
  }
  return true;
}

} // namespace

namespace constant_propagation {

namespace interprocedural {

using CombinedAnalyzer =
    InstructionAnalyzerCombiner<ClinitFieldAnalyzer,
                                ImmutableAttributeAnalyzer,
                                WholeProgramAwareAnalyzer,
                                EnumFieldAnalyzer,
                                BoxedBooleanAnalyzer,
                                StringAnalyzer,
                                ConstantClassObjectAnalyzer,
                                ApiLevelAnalyzer,
                                PackageNameAnalyzer,
                                NewObjectAnalyzer,
                                ResourceIdAnalyzer,
                                PrimitiveAnalyzer>;

namespace {

// Where code that each class initializer runs may read the class's static
// fields. `call_graph` is the pass's own graph, which may be the
// multiple-callee graph. Interface default methods are dex 037 features, which
// passes do not accept yet. Once they do, that graph must link a call of an
// interface method to the default methods that its subinterfaces declare for
// it; otherwise this analysis misses those callees.
ClinitReadsMap analyze_clinit_reads_in(
    const Scope& scope,
    const call_graph::Graph& call_graph,
    const method_override_graph::Graph& method_override_graph) {
  Timer t("Analyze class initializer reads");
  // Sequential: the analysis memoizes summaries and is not thread-safe.
  StaticFieldAccessAnalysis analysis(call_graph, method_override_graph,
                                     /* allowed_opaque_callee_names */ {});
  ClinitReadsMap clinit_reads;
  for (const auto* cls : scope) {
    const auto* clinit = cls->get_clinit();
    if (clinit != nullptr && clinit->get_code() != nullptr) {
      clinit_reads.emplace(cls->get_type(), analysis.analyze_clinit_reads(cls));
    }
  }
  return clinit_reads;
}

// Per class: for each instruction of its initializer that is not a call but
// may start other class initializers, the static fields of the class that those
// may write; and the static fields of the class that the initializers that run
// before it may write.
struct ClinitWrites {
  StaticFieldAccessAnalysis::ClinitWrites at_insn;
  StaticFieldAccessAnalysis::Result written_before;
};
using ClinitWritesMap = UnorderedMap<const DexType*, ClinitWrites>;

ClinitWritesMap analyze_clinit_writes_in(
    const Scope& scope,
    const call_graph::Graph& call_graph,
    const method_override_graph::Graph& method_override_graph) {
  Timer t("Analyze class initializer writes");
  // Sequential: the analysis memoizes summaries and is not thread-safe.
  StaticFieldAccessAnalysis analysis(call_graph, method_override_graph,
                                     /* allowed_opaque_callee_names */ {});
  ClinitWritesMap clinit_writes;
  for (const auto* cls : scope) {
    const auto* clinit = cls->get_clinit();
    if (clinit != nullptr && clinit->get_code() != nullptr) {
      clinit_writes.emplace(
          cls->get_type(),
          ClinitWrites{analysis.analyze_started_clinit_writes(cls),
                       analysis.analyze_writes_before_clinit(cls)});
    }
  }
  return clinit_writes;
}

class AnalyzerGenerator {
  UnorderedSet<const DexField*> m_clinit_only_fields;
  // m_calls_running_no_app_code refers to this graph, which is kept alive
  // here because the FixpointIterator that owns this generator outlives
  // PassImpl::analyze(), which builds the graph.
  std::shared_ptr<const method_override_graph::Graph> m_method_override_graph;
  CallsRunningNoAppCode m_calls_running_no_app_code;
  ClinitWritesMap m_clinit_writes;
  ImmutableAttributeAnalyzerState* m_immut_analyzer_state;
  ApiLevelAnalyzerState* m_api_level_analyzer_state;
  BoxedBooleanAnalyzerState m_boxed_boolean_analyzer_state{};
  EnumFieldAnalyzerState m_enum_field_analyzer_state;
  StringAnalyzerState* m_string_analyzer_state;
  PackageNameState* m_package_name_state;
  const NullCheckMethods& m_null_check_methods;

 public:
  explicit AnalyzerGenerator(
      const Scope& scope,
      const call_graph::Graph& call_graph,
      std::shared_ptr<const method_override_graph::Graph> method_override_graph,
      ImmutableAttributeAnalyzerState* immut_analyzer_state,
      ApiLevelAnalyzerState* api_level_analyzer_state,
      StringAnalyzerState* string_analyzer_state,
      PackageNameState* package_name_state,
      const NullCheckMethods& null_check_methods,
      const method::MethodHandlePins& method_handle_pins)
      : m_clinit_only_fields(
            get_clinit_only_written_fields(scope, method_handle_pins)),
        m_method_override_graph(std::move(method_override_graph)),
        m_calls_running_no_app_code(*m_method_override_graph),
        m_clinit_writes(analyze_clinit_writes_in(
            scope, call_graph, *m_method_override_graph)),
        m_immut_analyzer_state(immut_analyzer_state),
        m_api_level_analyzer_state(api_level_analyzer_state),
        m_string_analyzer_state(string_analyzer_state),
        m_package_name_state(package_name_state),
        m_null_check_methods(null_check_methods) {}

  std::unique_ptr<IntraproceduralAnalysis> operator()(
      const DexMethod* method,
      const WholeProgramState& wps,
      ArgumentDomain args) {
    always_assert(method->get_code() != nullptr);
    const auto& code = *method->get_code();
    // Currently, our callgraph does not include calls to non-devirtualizable
    // virtual methods. So those methods may appear unreachable despite being
    // reachable.
    if (args.is_bottom()) {
      args.set_to_top();
    } else if (!args.is_top()) {
      TRACE(ICONSTP, 3, "Have args for %s: %s", SHOW(method), SHOW(args));
    }

    auto env = env_with_params(is_static(method), &code, args);
    DexType* class_under_init{nullptr};
    const StaticFieldAccessAnalysis::ClinitWrites* clinit_writes{nullptr};
    if (method::is_clinit(method)) {
      class_under_init = method->get_class();
      // Every class initializer with code has an entry.
      const auto& writes = m_clinit_writes.at(class_under_init);
      clinit_writes = &writes.at_insn;
      set_clinit_entry_values(type_class(class_under_init),
                              writes.written_before, &env);
    }
    TRACE(ICONSTP, 5, "%s", SHOW(code.cfg()));

    auto wps_accessor = std::make_unique<WholeProgramStateAccessor>(wps);
    auto* wps_accessor_ptr = wps_accessor.get();
    return std::make_unique<IntraproceduralAnalysis>(
        std::move(wps_accessor), code.cfg(),
        CombinedAnalyzer(
            ClinitFieldAnalyzerState(class_under_init, &m_clinit_only_fields,
                                     &m_calls_running_no_app_code,
                                     clinit_writes),
            m_immut_analyzer_state, wps_accessor_ptr,
            m_enum_field_analyzer_state, m_boxed_boolean_analyzer_state,
            m_string_analyzer_state, nullptr, *m_api_level_analyzer_state,
            m_package_name_state, m_immut_analyzer_state, nullptr, nullptr),
        make_wps_aware_no_throw_analyzer(&m_null_check_methods,
                                         wps_accessor_ptr),
        std::move(env));
  }
};

} // namespace

/*
 * This algorithm is based off the approach in this paper[1]. We start off by
 * assuming no knowledge of any field values or method return values, i.e. we
 * just interprocedurally propagate constants from const opcodes. Then, we use
 * the result of that "bootstrap" run to build an approximation of the field
 * and method return values, which is represented by a WholeProgramState. We
 * re-run propagation using that WholeProgramState until we reach a fixpoint or
 * a configurable limit. These rounds only narrow, so a value the bootstrap
 * leaves unknown stays unknown; Venet and Brat [1, Sect. 2] describe the same
 * persistence of bootstrap imprecision. With field_search_max_rounds set,
 * search_field_values() runs first: it computes instance field values from
 * below, as an ascending fixpoint with widening [2]. When it converges, the
 * refinement starts from that state; otherwise analyze() discards it and runs
 * the bootstrap.
 *
 * [1]: Venet, Arnaud and Brat, Guillaume. Precise and Efficient Static Array
 *      Bound Checking for Large Embedded C Programs. PLDI 2004.
 *      https://ntrs.nasa.gov/search.jsp?R=20040081118
 * [2]: Cousot, Patrick and Cousot, Radhia. Abstract interpretation: a unified
 *      lattice model for static analysis of programs by construction or
 *      approximation of fixpoints. POPL 1977.
 */
std::unique_ptr<FixpointIterator> PassImpl::analyze(
    const Scope& scope,
    ImmutableAttributeAnalyzerState* immut_analyzer_state,
    ApiLevelAnalyzerState* api_level_analyzer_state,
    StringAnalyzerState* string_analyzer_state,
    PackageNameState* package_name_state,
    const NullCheckMethods& null_check_methods) {
  const auto method_handle_pins = method::gather_method_handle_pins(scope);
  std::shared_ptr<const mog::Graph> method_override_graph =
      mog::build_graph(scope);
  std::shared_ptr<call_graph::Graph> cg;
  {
    cg = m_config.use_multiple_callee_callgraph
             ? std::make_shared<call_graph::Graph>(
                   call_graph::multiple_callee_graph(
                       *method_override_graph, scope,
                       m_config.big_override_threshold))
             : std::make_shared<call_graph::Graph>(
                   call_graph::single_callee_graph(*method_override_graph,
                                                   scope));
  }
  auto cg_for_wps = m_config.use_multiple_callee_callgraph ? cg : nullptr;
  auto cg_stats = get_num_nodes_edges(*cg);
  m_stats.callgraph_nodes = cg_stats.num_nodes;
  m_stats.callgraph_edges = cg_stats.num_edges;
  m_stats.callgraph_callsites = cg_stats.num_callsites;
  // Once for all rounds: the rounds change no code, so the instructions that
  // key `clinit_reads` stay valid.
  const auto clinit_reads =
      analyze_clinit_reads_in(scope, *cg, *method_override_graph);
  auto fp_iter = std::make_unique<FixpointIterator>(
      cg,
      AnalyzerGenerator(scope, *cg, method_override_graph, immut_analyzer_state,
                        api_level_analyzer_state, string_analyzer_state,
                        package_name_state, null_check_methods,
                        method_handle_pins),
      cg_for_wps);
  auto non_true_virtuals =
      mog::get_non_true_virtuals(*method_override_graph, scope);
  UnorderedSet<const DexField*> definitely_assigned_ifields;
  if (m_config.compute_definitely_assigned_ifields) {
    definitely_assigned_ifields =
        definitely_assigned_ifields::get_definitely_assigned_ifields(scope);
  }
  m_stats.definitely_assigned_ifields = definitely_assigned_ifields.size();
  if (m_config.field_search_max_rounds == 0 ||
      !search_field_values(scope,
                           WholeProgramState::make_field_search_start(
                               scope, *fp_iter, non_true_virtuals,
                               m_config.field_blocklist, method_handle_pins,
                               definitely_assigned_ifields, clinit_reads,
                               cg_for_wps),
                           fp_iter.get())) {
    // Run the bootstrap. All field value and method return values are
    // represented by Top.
    auto top = std::make_unique<WholeProgramState>(cg_for_wps);
    top->set_to_top();
    fp_iter->set_whole_program_state(std::move(top));
    fp_iter->run(Domain{{CURRENT_PARTITION_LABEL, ArgumentDomain()}});
  }
  for (size_t i = 0; i < m_config.max_heap_analysis_iterations; ++i) {
    // Build an approximation of all the field values and method return values.
    auto wps = std::make_unique<WholeProgramState>(
        scope, *fp_iter, non_true_virtuals, m_config.field_blocklist,
        method_handle_pins, definitely_assigned_ifields, clinit_reads,
        cg_for_wps);
    // If this approximation is not better than the previous one, we are done.
    if (fp_iter->get_whole_program_state().leq(*wps)) {
      break;
    }
    // Use the refined WholeProgramState to propagate more constants via
    // the stack and registers.
    fp_iter->set_whole_program_state(std::move(wps));
    fp_iter->run(Domain{{CURRENT_PARTITION_LABEL, ArgumentDomain()}});
    m_stats.heap_analysis_iterations++;
  }
  compute_analysis_stats(fp_iter->get_whole_program_state(),
                         definitely_assigned_ifields);
  return fp_iter;
}

/*
 * The refinement in analyze() starts from Top, so a field whose writes copy the
 * field itself (a copy constructor, a data class `copy`) stays Top there: each
 * run reads Top and writes it back. This search goes the other way. It assumes
 * that each instance field holds only its initial value (no value for a field
 * that every constructor assigns, zero otherwise) and that method results are
 * unknown. Each round adds what the analysis writes to each field. When a round
 * writes nothing new, the assumed values hold in every execution, and the
 * refinement starts from them. A field that keeps growing is widened to Top so
 * that the search ends. Returns whether the search converged within the limit;
 * if not, its state is unproven, and analyze() discards it.
 */
bool PassImpl::search_field_values(const Scope& scope,
                                   std::unique_ptr<WholeProgramState> start,
                                   FixpointIterator* fp_iter) {
  // Needs no guard for exceptions: Redex catches none from a pass, so a throw
  // here ends the run and no analysis uses fp_iter afterwards.
  fp_iter->start_recording_field_writes(scope);
  fp_iter->set_whole_program_state(std::move(start));
  fp_iter->run(Domain{{CURRENT_PARTITION_LABEL, ArgumentDomain()}});
  auto writes = fp_iter->collect_field_writes();
  for (size_t round = 1;; ++round) {
    auto growth = fp_iter->grow_field_values(
        writes, m_config.field_search_widening_delay);
    m_stats.field_search_widened += growth.widened;
    if (growth.grown == 0 || round == m_config.field_search_max_rounds) {
      m_stats.field_search_rounds = round;
      m_stats.field_search_converged = growth.grown == 0 ? 1 : 0;
      fp_iter->stop_recording_field_writes();
      return growth.grown == 0;
    }
    writes =
        fp_iter->rerun_incrementally(m_config.field_search_max_growing_sweeps);
  }
}

void PassImpl::compute_analysis_stats(
    const WholeProgramState& wps,
    const UnorderedSet<const DexField*>& definitely_assigned_ifields) {
  if (!wps.get_field_partition().is_top()) {
    for (const auto& pair : wps.get_field_partition().bindings()) {
      const auto* field = pair.first;
      // The partition also binds fields whose value the analysis does not
      // track, such as kept fields; reads see Top.
      const auto value = wps.get_field_value(field);
      if (value.is_top() || !is_useful(field->get_type(), value)) {
        continue;
      }
      if (definitely_assigned_ifields.count(field) != 0u) {
        ++m_stats.constant_definitely_assigned_ifields;
        TRACE(ICONSTP, 4, "definitely assigned field partition for %s: %s",
              SHOW(field), SHOW(value));
      } else {
        TRACE(ICONSTP, 4, "field partition for %s: %s", SHOW(field),
              SHOW(value));
      }
      ++m_stats.constant_fields;
    }
  }
  if (!wps.get_method_partition().is_top()) {
    for (const auto& pair : wps.get_method_partition().bindings()) {
      const auto* method = pair.first;
      const auto& value = pair.second;
      if (value.is_top() ||
          !is_useful(method->get_proto()->get_rtype(), value)) {
        continue;
      }
      TRACE(ICONSTP, 4, "method partition for %s: %s", SHOW(method),
            SHOW(value));
      ++m_stats.constant_methods;
    }
  }
}

/*
 * Transform all methods using the information about constant method arguments
 * that analyze() obtained.
 */
void PassImpl::optimize(
    const Scope& scope,
    const TypeSystem& type_system,
    const XStoreRefs& xstores,
    const XDexMethodRefs* x_dex_refs,
    const FixpointIterator& fp_iter,
    const ImmutableAttributeAnalyzerState* immut_analyzer_state,
    const NullCheckMethods& null_check_methods) {
  const auto& pure_methods = ::get_pure_methods();
  // `String.concat` is a method ref, which InterDex budgets per dex, so one it
  // has already packed may have no room for it.
  const bool reduce_concat =
      m_config.reduce_stringbuilder_concat && !m_interdex_has_run;
  AtomicStatCounter<size_t> appends_merged{0};
  AtomicStatCounter<size_t> stringbuilder_constant_tostrings_replaced{0};
  AtomicStatCounter<size_t> concat_reduced{0};
  m_transform_stats =
      walk::parallel::methods<Transform::Stats>(scope, [&](DexMethod* method) {
        if (!method::is_optimizable(method)) {
          return Transform::Stats();
        }
        auto& code = *method->get_code();
        auto ipa = fp_iter.get_intraprocedural_analysis(method);

        if (m_config.create_runtime_asserts) {
          RuntimeAssertTransform rat(m_config.runtime_assert);
          rat.apply(ipa->fp_iter, fp_iter.get_whole_program_state(), method);
          return Transform::Stats();
        } else {
          Transform::Config config(m_config.transform);
          config.class_under_init =
              method::is_clinit(method) ? method->get_class() : nullptr;
          config.getter_methods_for_immutable_fields =
              &immut_analyzer_state->attribute_methods;
          config.pure_methods = &pure_methods;
          config.x_dex_refs = x_dex_refs;
          Transform tf(config, null_check_methods);
          tf.legacy_apply_constants_and_prune_unreachable(
              ipa->fp_iter,
              fp_iter.get_whole_program_state(),
              code.cfg(),
              &xstores,
              method->get_class());
          // If configured, plug in IPCP state to do additional transforms
          // (API unwrapping to primitives for known ObjectWithImmutAttr
          // instances).
          wrapped_primitives::optimize_method(type_system, ipa->fp_iter,
                                              fp_iter.get_whole_program_state(),
                                              method, code.cfg());
          // The merge goes first: shortening a chain to two appends brings it
          // within the concat reduction's reach, and the concatenation it
          // materializes is a const-string, which that reduction requires to be
          // provably non-null.
          if (m_config.merge_adjacent_constant_appends) {
            appends_merged +=
                stringbuilder_append_chain::merge_adjacent_constant_appends(
                    ipa->fp_iter, code.cfg());
          }
          // This must come after merge_adjacent_constant_appends because it can
          // take advantage of the result of merge_adjacent_constant_appends,
          // which increases the number of of StringBuilder-append-toString
          // chains that contain only one append on constant.
          if (m_config
                  .replace_constant_stringbuilder_tostring_with_const_string) {
            stringbuilder_constant_tostrings_replaced +=
                stringbuilder_append_chain::
                    replace_constant_tostring_with_const_string(ipa->fp_iter,
                                                                code.cfg());
          }
          if (reduce_concat) {
            concat_reduced +=
                stringbuilder_append_chain::reduce_two_append_concats(
                    ipa->fp_iter, code.cfg());
          }
          return tf.get_stats();
        }
      });
  m_appends_merged = appends_merged.load();
  m_stringbuilder_constant_tostrings_replaced =
      stringbuilder_constant_tostrings_replaced.load();
  m_concat_reduced = concat_reduced.load();
}

void PassImpl::run(const DexStoresVector& stores,
                   const ConfigFiles& conf,
                   int min_sdk,
                   const std::optional<std::string>& package_name) {
  // reset statistics, to be meaningful when pass runs multiple times
  m_stats = Stats();
  m_transform_stats = Transform::Stats();

  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, conf.normal_primary_dex());
  // InterDex packed each dex up to its reference limits, so a rewrite may add
  // only types its method's dex already refers to.
  std::optional<XDexMethodRefs> x_dex_refs;
  if (m_interdex_has_run) {
    x_dex_refs.emplace(stores);
  }

  walk::parallel::code(scope, [&](const DexMethod* /*method*/, IRCode& code) {
    always_assert(code.cfg_built());
    code.cfg().calculate_exit_block();
  });

  // Hold the analyzer state of ImmutableAttributeAnalyzer.
  ImmutableAttributeAnalyzerState immut_analyzer_state;
  immutable_state::analyze_constructors(scope, &immut_analyzer_state);
  ApiLevelAnalyzerState api_level_analyzer_state{min_sdk};
  auto string_analyzer_state = StringAnalyzerState::make_default();
  auto package_name_state = PackageNameState::make(package_name);
  NullCheckMethods null_check_methods;
  // Ensure java.lang.Object's DexClass and methods exist before launching the
  // async TypeSystem construction. The TypeSystem constructor calls
  // create_object_class(), which mutates java.lang.Object by adding methods
  // when they do not exist yet. If that runs concurrently with analyze()'s
  // parallel class walkers (which read the same method vectors), it causes a
  // heap-use-after-free.
  create_object_class();
  // Start TypeSystem construction in background -- only reads scope now that
  // java.lang.Object is fully initialized. Hides its cost behind analyze().
  auto type_system_future =
      std::async(std::launch::async, [&scope]() { return TypeSystem(scope); });
  auto fp_iter =
      analyze(scope, &immut_analyzer_state, &api_level_analyzer_state,
              &string_analyzer_state, &package_name_state, null_check_methods);
  m_stats.fp_iter = fp_iter->get_stats();
  auto type_system = type_system_future.get();
  optimize(scope, type_system, xstores, x_dex_refs ? &*x_dex_refs : nullptr,
           *fp_iter, &immut_analyzer_state, null_check_methods);
}

void PassImpl::eval_pass(DexStoresVector& /*stores*/,
                         ConfigFiles& /*conf*/,
                         PassManager&) {
  StringAnalyzerState::make_default().set_methods_as_root();
}

void PassImpl::run_pass(DexStoresVector& stores,
                        ConfigFiles& config,
                        PassManager& mgr) {
  if (m_config.create_runtime_asserts) {
    m_config.runtime_assert =
        RuntimeAssertTransform::Config(config.get_proguard_map());
  }

  m_interdex_has_run = mgr.interdex_has_run();

  const auto& options = mgr.get_redex_options();
  run(stores, config, options.min_sdk, options.package_name);

  ScopedMetrics sm(mgr);
  m_transform_stats.log_metrics(sm, /* with_scope= */ false);

  mgr.incr_metric("definitely_assigned_ifields",
                  m_stats.definitely_assigned_ifields);
  mgr.incr_metric("constant_definitely_assigned_ifields",
                  m_stats.constant_definitely_assigned_ifields);
  mgr.incr_metric("constant_fields", m_stats.constant_fields);
  mgr.incr_metric("constant_methods", m_stats.constant_methods);
  mgr.incr_metric("callgraph_edges", m_stats.callgraph_edges);
  mgr.incr_metric("callgraph_nodes", m_stats.callgraph_nodes);
  mgr.incr_metric("callgraph_callsites", m_stats.callgraph_callsites);
  mgr.incr_metric("heap_analysis_iterations", m_stats.heap_analysis_iterations);
  mgr.incr_metric("field_search_rounds", m_stats.field_search_rounds);
  mgr.incr_metric("field_search_converged", m_stats.field_search_converged);
  mgr.incr_metric("field_search_widened", m_stats.field_search_widened);
  mgr.incr_metric("fp_iter.method_cache_hits",
                  m_stats.fp_iter.method_cache_hits);
  mgr.incr_metric("fp_iter.method_cache_misses",
                  m_stats.fp_iter.method_cache_misses);

  mgr.set_metric("config.max_heap_analysis_iterations",
                 m_config.max_heap_analysis_iterations);
  mgr.set_metric("config.field_search_max_rounds",
                 m_config.field_search_max_rounds);
  mgr.set_metric("config.field_search_widening_delay",
                 m_config.field_search_widening_delay);
  mgr.set_metric("config.field_search_max_growing_sweeps",
                 m_config.field_search_max_growing_sweeps);
  mgr.incr_metric("stringbuilder_appends_merged", m_appends_merged);
  mgr.incr_metric("stringbuilder_constant_tostrings_replaced",
                  m_stringbuilder_constant_tostrings_replaced);
  mgr.incr_metric("stringbuilder_concat_reduced", m_concat_reduced);
}

static PassImpl s_pass;

} // namespace interprocedural

} // namespace constant_propagation
