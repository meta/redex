/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "FinalInlineV2.h"

#include <vector>

#include "CFGMutation.h"
#include "ConfigFiles.h"
#include "ConstantPropagationState.h"
#include "Debug.h"
#include "DexUtil.h"
#include "IFieldAnalysisUtil.h"
#include "IRCode.h"
#include "InitDeps.h"
#include "LocalDce.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "PassManager.h"
#include "Resolver.h"
#include "Show.h"
#include "Shrinker.h"
#include "Timer.h"
#include "Trace.h"
#include "Walkers.h"
#include "WorkQueue.h"

/*
 * dx-generated class initializers often use verbose bytecode sequences to
 * initialize static fields, instead of relying on the more compact
 * encoded_value formats. This pass determines the values of the static
 * fields after the <clinit> has finished running, which it uses to generate
 * their encoded_value equivalents. This applies to both final statics and
 * non-final statics.
 *
 * Additionally, for static final fields, this pass inlines sgets to them where
 * possible, replacing them with const / const-wide / const-string opcodes.
 */

namespace cp = constant_propagation;

using namespace sparta;
using namespace init_deps;

namespace {

using CombinedAnalyzer =
    InstructionAnalyzerCombiner<cp::ClinitFieldAnalyzer,
                                cp::WholeProgramAwareAnalyzer,
                                cp::StringAnalyzer,
                                cp::ConstantClassObjectAnalyzer,
                                cp::ResourceIdAnalyzer,
                                cp::PrimitiveAnalyzer>;

using CombinedInitAnalyzer =
    InstructionAnalyzerCombiner<cp::ConstructorFieldAnalyzer,
                                cp::InitFieldAnalyzer,
                                cp::WholeProgramAwareAnalyzer,
                                cp::StringAnalyzer,
                                cp::ConstantClassObjectAnalyzer,
                                cp::ResourceIdAnalyzer,
                                cp::PrimitiveAnalyzer>;
/*
 * Converts a ConstantValue into its equivalent encoded_value. Returns null if
 * no such encoding is known.
 */
class encoding_visitor
    : public boost::static_visitor<std::unique_ptr<DexEncodedValue>> {
 public:
  explicit encoding_visitor(const DexField* field,
                            const XStoreRefs* xstores,
                            const DexType* declaring_type)
      : m_field(field), m_xstores(xstores), m_declaring_type(declaring_type) {}

  std::unique_ptr<DexEncodedValue> operator()(
      const SignedConstantDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return nullptr;
    }
    auto ev = DexEncodedValue::zero_for_type(m_field->get_type());
    ev->value(static_cast<uint64_t>(*cst));
    return ev;
  }

  std::unique_ptr<DexEncodedValue> operator()(const StringDomain& dom) const {
    auto cst = dom.get_constant();

    // Older DalvikVM handles only two types of classes:
    // https://android.googlesource.com/platform/dalvik.git/+/android-4.3_r3/vm/oo/Class.cpp#3846
    // Without this checking, we may mistakenly accept a "const-string" and
    // "sput-object Ljava/lang/CharSequence;" pair. Such pair can cause a
    // libdvm.so abort with "Bogus static initialization".
    if (cst && m_field->get_type() == type::java_lang_String()) {
      return std::unique_ptr<DexEncodedValue>(new DexEncodedValueString(*cst));
    } else {
      return nullptr;
    }
  }

  std::unique_ptr<DexEncodedValue> operator()(
      const ConstantClassObjectDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return nullptr;
    }
    if (m_field->get_type() != type::java_lang_Class()) {
      // See above: There's a limitation in older DalvikVMs
      return nullptr;
    }
    auto* type = const_cast<DexType*>(*cst);
    if ((m_xstores == nullptr) ||
        m_xstores->illegal_ref(m_declaring_type, type)) {
      return nullptr;
    }
    return std::unique_ptr<DexEncodedValue>(new DexEncodedValueType(type));
  }

  template <typename Domain>
  std::unique_ptr<DexEncodedValue> operator()(const Domain&) const {
    return nullptr;
  }

 private:
  const DexField* m_field;
  const XStoreRefs* m_xstores;
  const DexType* m_declaring_type;
};

class ClassInitStrategy final : public call_graph::SingleCalleeStrategy {
 public:
  explicit ClassInitStrategy(
      const method_override_graph::Graph& method_override_graph,
      const Scope& scope)
      : call_graph::SingleCalleeStrategy(method_override_graph, scope) {}

  // Besides calls, links each instruction to the class initializers it may
  // start, so that a graph rooted at only some of the class initializers still
  // holds all the code they may run.
  call_graph::CallSites get_callsites(const DexMethod* method) const override {
    auto callsites = SingleCalleeStrategy::get_callsites(method);
    const auto* code = method->get_code();
    if (code == nullptr) {
      return callsites;
    }
    cfg_adapter::iterate_with_iterator(
        const_cast<IRCode*>(code), [&](const IRList::iterator& it) {
          for (auto* clinit : get_clinits_run_by(method, it->insn)) {
            callsites.emplace_back(clinit, it->insn);
          }
          return cfg_adapter::LOOP_CONTINUE;
        });
    return callsites;
  }

  call_graph::RootAndDynamic get_roots() const override {
    call_graph::RootAndDynamic root_and_dynamic;
    auto& roots = root_and_dynamic.roots;

    walk::methods(m_scope, [&](DexMethod* method) {
      if (method::is_clinit(method)) {
        roots.insert(method);
      }
    });
    return root_and_dynamic;
  }
};

void encode_values(DexClass* cls,
                   const FieldEnvironment& field_env,
                   const PatriciaTreeSet<const DexField*>& blocklist,
                   const XStoreRefs* xstores) {
  for (auto* field : cls->get_sfields()) {
    if (blocklist.contains(field)) {
      continue;
    }
    auto value = field_env.get(field);
    auto encoded_value = ConstantValue::apply_visitor(
        encoding_visitor(field, xstores, cls->get_type()), value);
    if (encoded_value == nullptr) {
      continue;
    }
    field->set_value(std::move(encoded_value));
    TRACE(FINALINLINE, 2, "Found encodable field: %s %s", SHOW(field),
          SHOW(value));
  }
}

// Joins into `values` each field's value on entry to every initializer
// instruction that runs code which may read it (`reads.at_insn`). `fp_iter`
// has run on `cfg`.
void join_values_seen_during_clinit(
    const final_inline::StaticFieldReadAnalysis::ClinitReads& reads,
    const cp::intraprocedural::FixpointIterator& fp_iter,
    const cfg::ControlFlowGraph& cfg,
    cp::ConstantFieldPartition* values) {
  if (reads.at_insn.empty()) {
    return;
  }
  for (cfg::Block* b : cfg.blocks()) {
    auto env = fp_iter.get_entry_state_at(b);
    auto last_insn = b->get_last_insn();
    for (const auto& mie : InstructionIterable(b)) {
      auto* insn = mie.insn;
      auto it = reads.at_insn.find(insn);
      if (it != reads.at_insn.end()) {
        for (const auto* field : it->second.elements()) {
          values->update(field, [&](ConstantValue* value) {
            value->join_with(env.get_field_environment().get(field));
          });
        }
      }
      fp_iter.analyze_instruction(insn, &env, insn == last_insn->insn);
    }
  }
}

// Calls `f` on each static field that `insn` reads. A read is recorded as the
// field it resolves to, as writes are; a handle reads the field that ART
// resolves for it.
template <typename F>
void for_each_static_field_read(const IRInstruction* insn, F&& f) {
  for_each_field_access(insn, [&](IROpcode op, DexFieldRef* field_ref,
                                  const DexMethodHandle* method_handle) {
    if (!opcode::is_an_sget(op)) {
      return;
    }
    auto* field = method_handle == nullptr
                      ? resolve_field(field_ref, FieldSearch::Static)
                      : resolve_field_handle(method_handle);
    if (field != nullptr) {
      f(field);
    }
  });
}

} // namespace

namespace final_inline {

call_graph::Graph build_class_init_graph(const Scope& scope) {
  Timer t("Build class init graph");
  auto graph = call_graph::Graph(
      ClassInitStrategy(*method_override_graph::build_graph(scope), scope));
  return graph;
}

StaticFieldReadAnalysis::StaticFieldReadAnalysis(
    const call_graph::Graph& call_graph,
    const UnorderedSet<std::string>& allowed_opaque_callee_names)
    : m_graph(call_graph) {

  // By default, the analysis gives up when it sees a true virtual callee.
  // However, we can allow some methods to be treated as if no field is read
  // from the callees so the analysis gives up less often.
  for (const auto& name : UnorderedIterable(allowed_opaque_callee_names)) {
    DexMethodRef* callee = DexMethod::get_method(name);
    if (callee != nullptr) {
      m_allowed_opaque_callees.emplace(callee);
    }
  }
}

/*
 * This analysis is an interprocedural analysis that collects all static field
 * reads from the current method, the methods it calls and the class
 * initializers its instructions start.
 */

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze(
    const DexMethod* method) {
  UnorderedSet<const DexMethod*> pending;

  Result last = Result::bottom();
  while (true) {
    Result new_result = analyze(method, pending);
    if (pending.count(method) == 0 || new_result == last) {
      pending.erase(method);
      m_finalized.emplace(method);
      return new_result;
    } else {
      last = new_result;
    }
  }
}

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze(
    const DexMethod* method, UnorderedSet<const DexMethod*>& pending_methods) {

  if (method == nullptr) {
    return {};
  }

  if (m_finalized.count(method) != 0u) {
    return m_summaries.at(method);
  }

  auto* code = const_cast<IRCode*>(method->get_code());
  if (code == nullptr) {
    // The public `analyze` marks every method it is given as finalized, even
    // one without code, and later answers it with `m_summaries.at`, so the
    // method needs an entry.
    m_summaries[method] = Result{};
    return {};
  }

  Result ret{};
  cfg_adapter::iterate_with_iterator(code, [&](const IRList::iterator& it) {
    for_each_static_field_read(it->insn,
                               [&](const DexField* field) { ret.add(field); });
    return cfg_adapter::LOOP_CONTINUE;
  });

  pending_methods.emplace(method);
  m_summaries[method] = ret;

  bool callee_pending = false;

  // Joins what `callees` read into `ret`; returns false once `ret` is top.
  auto join_callees = [&](const call_graph::MethodSet& callees) {
    for (const DexMethod* callee : UnorderedIterable(callees)) {
      Result callee_result;
      if (pending_methods.count(callee) != 0u) {
        callee_pending = true;
        callee_result = m_summaries.at(callee);
      } else {
        callee_result = analyze(callee, pending_methods);
      }
      ret.join_with(callee_result);
      if (ret.is_top()) {
        callee_pending = false;
        return false;
      }
      if (pending_methods.count(callee) != 0u) {
        callee_pending = true;
      }
    }
    return true;
  };

  cfg_adapter::iterate_with_iterator(code, [&](const IRList::iterator& it) {
    if (!for_each_method_set_run_by(method, it->insn, join_callees)) {
      ret = Result::top();
      callee_pending = false;
    }
    return ret.is_top() ? cfg_adapter::LOOP_BREAK : cfg_adapter::LOOP_CONTINUE;
  });
  if (!callee_pending) {
    pending_methods.erase(method);
  }
  m_summaries[method] = ret;
  return ret;
}

template <typename F>
bool StaticFieldReadAnalysis::for_each_method_set_run_by(
    const DexMethod* method, const IRInstruction* insn, F&& f) {
  if (opcode::is_invoke_polymorphic(insn->opcode()) ||
      opcode::is_invoke_custom(insn->opcode()) ||
      (opcode::is_a_method_invoke(insn->opcode()) &&
       method::runs_method_handle_target(insn->get_method()))) {
    // The method handle or call site decides at run time what runs.
    return false;
  }
  // The class initializers an instruction starts run whatever else it runs,
  // even when it calls a method assumed to read nothing.
  call_graph::MethodSet clinits;
  for (auto* clinit : get_clinits_run_by(method, insn)) {
    clinits.insert(clinit);
  }
  if (!clinits.empty() && !f(clinits)) {
    return true;
  }
  bool known = true;
  bool keep_going = true;
  for_each_invoke(insn, [&](IROpcode op, DexMethodRef* method_ref,
                            const DexMethodHandle* method_handle) {
    if (!keep_going) {
      return;
    }
    // Like the callee of an invoke, a method that is external or allowed to
    // be opaque is assumed to read none of the fields.
    auto reads_nothing = [&](const DexMethod* callee) {
      return is_external_call(method_ref, callee) ||
             (callee != nullptr &&
              (!callee->is_concrete() ||
               m_allowed_opaque_callees.count(callee) != 0u));
    };
    auto give_up = [&]() {
      TRACE(FINALINLINE, 2, "%s has opaque callees %s", SHOW(method),
            SHOW(method_ref));
      known = false;
      keep_going = false;
    };
    bool dispatches =
        opcode::is_invoke_virtual(op) || opcode::is_invoke_interface(op);
    if (method_handle != nullptr && !dispatches) {
      // The call graph has no edges for the calls that method handles make.
      // A handle that does not dispatch runs one of these methods, which for
      // an invoke-direct handle can depend on the ART version.
      auto handle_callees =
          resolve_method_handle_callees(method_handle, method);
      if (handle_callees.empty()) {
        // Its target is unknown, unless it is external.
        if (!reads_nothing(nullptr)) {
          give_up();
        }
        return;
      }
      call_graph::MethodSet analyzed_callees;
      for (auto* callee : handle_callees) {
        if (!reads_nothing(callee)) {
          analyzed_callees.insert(callee);
        }
      }
      keep_going = f(analyzed_callees);
      return;
    }
    auto* callee_method_def =
        method_handle == nullptr ? resolve_method_deprecated(
                                       method_ref, opcode_to_search(op), method)
                                 : resolve_method_handle(method_handle, method);
    if (reads_nothing(callee_method_def)) {
      return;
    }
    // A call whose target is unknown, and a method handle that dispatches,
    // have no callees in the graph, so the analysis gives up on them. The
    // graph also links the call to the class initializers it may start,
    // which are joined above and are not callees.
    call_graph::MethodSet callees;
    if (method_handle == nullptr) {
      for (const auto* callee :
           UnorderedIterable(resolve_callees_in_graph(m_graph, insn))) {
        if (!method::is_clinit(callee)) {
          callees.insert(callee);
        }
      }
    }
    if (callees.empty()) {
      give_up();
      return;
    }
    keep_going = f(callees);
  });
  return known;
}

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze_code_run_by(
    const DexMethod* method, const IRInstruction* insn) {
  Result ret;
  bool known =
      for_each_method_set_run_by(method, insn, [&](const auto& methods) {
        for (const DexMethod* m : UnorderedIterable(methods)) {
          ret.join_with(analyze(m));
          if (ret.is_top()) {
            return false;
          }
        }
        return true;
      });
  return known ? ret : Result::top();
}

StaticFieldReadAnalysis::ClinitReads StaticFieldReadAnalysis::analyze_clinit(
    const DexClass* cls) {
  const auto* clinit = cls->get_clinit();
  always_assert_log(clinit != nullptr && clinit->get_code() != nullptr,
                    "%s has no class initializer with code", SHOW(cls));
  ClinitReads reads;
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return reads;
  }
  for (const auto& mie :
       cfg::ConstInstructionIterable(clinit->get_code()->cfg())) {
    const auto* insn = mie.insn;
    // Code that is unknown (top) may read every field of the class.
    auto at_insn = analyze_code_run_by(clinit, insn);
    at_insn.meet_with(own_fields);
    // The initializer's own reads are modeled by its own constant propagation
    // and only keep the field unencoded.
    for_each_static_field_read(insn, [&](const DexField* field) {
      if (field->get_class() == cls->get_type()) {
        reads.read_during_clinit.add(field);
      }
    });
    reads.read_during_clinit.join_with(at_insn);
    if (!at_insn.empty()) {
      reads.at_insn.emplace(insn, std::move(at_insn));
    }
  }
  return reads;
}

StaticFieldReadAnalysis::Result
StaticFieldReadAnalysis::analyze_reads_before_clinit(const DexClass* cls) {
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return own_fields;
  }
  Result reads;
  for (const auto* before : get_clinits_run_before(cls)) {
    reads.join_with(analyze(before));
  }
  reads.meet_with(own_fields);
  return reads;
}

/*
 * This method determines the values of the static fields after the <clinit>
 * has finished running and generates their encoded_value equivalents.
 *
 * Additionally, for static final fields, it returns, as a WholeProgramState,
 * the values that code outside the <clinit> can see.
 */
cp::WholeProgramState analyze_and_simplify_clinits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const UnorderedSet<std::string>& allowed_opaque_callee_names,
    const cp::NullCheckMethods& null_check_methods,
    const method_override_graph::Graph& method_override_graph,
    const method::MethodHandleFields& method_handle_fields,
    const init_deps::ClinitOrder& clinit_order,
    size_t* deleted_methods) {
  const UnorderedSet<DexMethodRef*> pure_methods = get_pure_methods();
  cp::WholeProgramState wps(blocklist_types);
  const auto clinit_only_fields =
      cp::get_clinit_only_written_fields(scope, method_handle_fields);

  auto graph =
      call_graph::Graph(ClassInitStrategy(method_override_graph, scope));
  StaticFieldReadAnalysis analysis(graph, allowed_opaque_callee_names);

  for (DexClass* cls : clinit_order.ordered) {
    auto* clinit = cls->get_clinit();
    if (clinit != nullptr && !method::is_optimizable(clinit)) {
      continue;
    }
    ConstantEnvironment env;
    cp::set_encoded_values(cls, &env);
    // The values that code other than the initializer may read from the
    // fields, besides their values at its end in `env`.
    cp::ConstantFieldPartition seen;
    if (clinit != nullptr) {
      auto* code = clinit->get_code();
      {
        auto& cfg = code->cfg();
        cfg.calculate_exit_block();
        constant_propagation::WholeProgramStateAccessor wps_accessor(wps);
        cp::intraprocedural::FixpointIterator intra_cp(
            cfg,
            CombinedAnalyzer(cp::ClinitFieldAnalyzerState(cls->get_type(),
                                                          &clinit_only_fields),
                             &wps_accessor, nullptr, nullptr, nullptr, nullptr),
            cp::intraprocedural::make_default_no_throw_analyzer(
                &null_check_methods));
        const ConstantEnvironment entry_env = env;
        intra_cp.run(entry_env);
        env = intra_cp.get_exit_state_at(cfg.exit_block());
        // Compute this before the re-run and the transform below, which
        // replace the constant-propagation states and the instructions
        // `reads.at_insn` is keyed by. The pass keeps the encoded values of the
        // fields in `reads.at_insn` as they are, so the values this
        // constant-propagation run computed for them are the values those
        // reads see.
        const auto reads = analysis.analyze_clinit(cls);
        join_values_seen_during_clinit(reads, intra_cp, cfg, &seen);

        // Generate the new encoded_values and, if needed, re-run the analysis.
        // When what a clinit instruction runs is unknown, read_during_clinit
        // holds every field of the class, so nothing is encoded.
        encode_values(cls, env.get_field_environment(),
                      reads.read_during_clinit.elements(), xstores);
        auto fresh_env = ConstantEnvironment();
        cp::set_encoded_values(cls, &fresh_env);
        // Encoding changes nothing else the analysis reads, so from the same
        // entry state it would reach the same fixpoint on the unchanged code.
        if (!fresh_env.equals(entry_env)) {
          intra_cp.run(fresh_env);
        }

        // Detect any field writes made redundant by the new encoded_values and
        // remove those sputs.
        cp::Transform::Config transform_config;
        transform_config.class_under_init = cls->get_type();
        cp::Transform(transform_config, null_check_methods)
            .legacy_apply_constants_and_prune_unreachable(
                intra_cp, wps, cfg, xstores, cls->get_type());
        // Delete the instructions rendered dead by the removal of those sputs.
        LocalDce(&init_classes_with_side_effects, pure_methods)
            .dce(cfg, /* normalize_new_instances */ true, clinit->get_class());
      }
      // If the clinit is empty now, delete it.
      if (method::is_trivial_clinit(*code)) {
        cls->remove_method(clinit);
        (*deleted_methods)++;
      }
    }
    auto field_env = env.get_field_environment();
    for (const auto* field : cls->get_sfields()) {
      field_env.update(field, [&](const ConstantValue& value) {
        return value.join(seen.get(field));
      });
    }
    // The initializers that run before this one read the fields before ART
    // installs their encoded values, so they see the default values. That
    // holds whatever the encoded values are, so those reads do not prevent
    // encoding.
    const auto read_before_clinit = analysis.analyze_reads_before_clinit(cls);
    for (const auto* field : read_before_clinit.elements()) {
      field_env.update(field, [](const ConstantValue& value) {
        return value.join(ConstantValue(SignedConstantDomain(0)));
      });
    }
    wps.collect_static_finals(cls, field_env);
  }
  return wps;
}

/*
 * Similar to analyze_and_simplify_clinits().
 * This method determines the values of the instance fields after the <init>
 * has finished running and generates their encoded_value equivalents.
 *
 * Unlike static field, if instance field were changed outside of <init>, the
 * instance field might have different value for different class instance. And
 * for class with multiple <init>, the outcome of ifields might be different
 * based on which constructor was used when initializing the instance. So
 * we are only considering class with only one <init>.
 */
cp::WholeProgramState analyze_and_simplify_inits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const cp::EligibleIfields& eligible_ifields,
    const UnorderedSet<const DexField*>& constructor_only_ifields,
    const cp::NullCheckMethods& null_check_methods,
    size_t& possible_cycles) {
  const UnorderedSet<DexMethodRef*> pure_methods = get_pure_methods();
  UnorderedSet<const DexField*> eligible_fields;
  insert_unordered_iterable(eligible_fields, eligible_ifields);
  cp::WholeProgramState wps(blocklist_types);
  // Analyzes the <init> of `cls` and returns the values of its instance fields
  // after it, or nothing if the class is not analyzed. It finds in `wps` the
  // same values as when the classes ran one at a time: those of the classes it
  // reads fields of, which earlier levels have recorded, and no others. A
  // class it reads through a cycle comes in a later level, and a field written
  // outside its own class's <init> is never recorded.
  auto analyze_and_simplify_init =
      [&](DexClass* cls) -> std::optional<FieldEnvironment> {
    if (cls->is_external()) {
      return std::nullopt;
    }
    auto ctors = cls->get_ctors();
    if (ctors.size() > 1) {
      return std::nullopt;
    }
    if (ctors.size() == 1) {
      bool has_same_type_arg = false;
      auto* cls_type = cls->get_type();
      for (auto* arg_type : *(ctors[0]->get_proto()->get_args())) {
        if (arg_type == cls_type) {
          has_same_type_arg = true;
        }
      }
      if (has_same_type_arg) {
        return std::nullopt;
      }
    }
    ConstantEnvironment env;
    cp::set_ifield_values(cls, eligible_ifields, &env);
    always_assert(ctors.size() <= 1);
    if (ctors.size() == 1) {
      auto* ctor = ctors[0];
      if (!method::is_optimizable(ctor)) {
        return std::nullopt;
      }
      auto* code = ctor->get_code();
      auto& cfg = code->cfg();
      cfg.calculate_exit_block();
      constant_propagation::WholeProgramStateAccessor wps_accessor(wps);
      // Only constructor-only fields are inlined, and they stay tracked when
      // `this` escapes, so no constructor needs to be known to keep it.
      const auto class_fields =
          cp::ClassConstructorFields::create(cls, {}, constructor_only_ifields);
      // The constructor may call itself on `this` after storing to a field.
      class_fields.initialize_fields(ctor, eligible_fields, &env);
      const auto& constructor_fields = class_fields.constructors.at(ctor);
      cp::intraprocedural::FixpointIterator intra_cp(
          cfg,
          CombinedInitAnalyzer(&constructor_fields, cls->get_type(),
                               &wps_accessor, nullptr, nullptr, nullptr,
                               nullptr),
          cp::intraprocedural::make_default_no_throw_analyzer(
              &null_check_methods));
      intra_cp.run(env);
      env = intra_cp.get_exit_state_at(cfg.exit_block());

      // Remove redundant iputs in inits
      cp::Transform::Config transform_config;
      transform_config.constructor_fields = &constructor_fields;
      cp::Transform(transform_config, null_check_methods)
          .legacy_apply_constants_and_prune_unreachable(
              intra_cp, wps, cfg, xstores, cls->get_type());
      // Delete the instructions rendered dead by the removal of those iputs.
      LocalDce(&init_classes_with_side_effects, pure_methods)
          .dce(cfg, /* normalize_new_instances */ true, ctor->get_class());
    }
    return env.get_field_environment();
  };
  for (const auto& level : group_by_init_deps(scope, possible_cycles)) {
    std::vector<std::optional<FieldEnvironment>> field_envs(level.size());
    workqueue_run_for<size_t>(0, level.size(), [&](size_t i) {
      field_envs[i] = analyze_and_simplify_init(level[i]);
    });
    // Recording after the whole level keeps `wps` unchanged while it is read.
    for (size_t i = 0; i < level.size(); ++i) {
      if (field_envs[i]) {
        wps.collect_instance_finals(level[i], eligible_ifields,
                                    std::move(*field_envs[i]));
      }
    }
  }
  return wps;
}

} // namespace final_inline

namespace {

FinalInlinePassV2::Stats inline_final_gets(
    std::optional<DexStoresVector*> stores,
    const Scope& scope,
    const ConfigFiles& conf,
    int min_sdk,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const cp::WholeProgramState& wps,
    const UnorderedSet<const DexType*>& blocklist_types,
    cp::FieldType field_type) {
  std::atomic<size_t> inlined_count{0};
  std::atomic<size_t> init_classes{0};
  using namespace shrinker;

  ShrinkerConfig shrinker_config;
  shrinker_config.run_const_prop = true;
  shrinker_config.run_cse = true;
  shrinker_config.run_copy_prop = true;
  shrinker_config.run_local_dce = true;
  shrinker_config.compute_pure_methods = false;

  auto maybe_shrinker =
      stores ? std::make_optional<Shrinker>(**stores, scope,
                                            init_classes_with_side_effects,
                                            conf, shrinker_config, min_sdk)
             : std::nullopt;

  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    if (field_type == cp::FieldType::STATIC && method::is_clinit(method)) {
      return;
    }
    if (method->rstate.no_optimizations()) {
      return;
    }
    cfg::CFGMutation mutation(code.cfg());
    size_t replacements = 0;
    for (auto* block : code.cfg().blocks()) {
      auto ii = InstructionIterable(block);
      for (auto it = ii.begin(); it != ii.end(); it++) {
        auto* insn = it->insn;
        auto op = insn->opcode();
        if (opcode::is_an_iget(op) || opcode::is_an_sget(op)) {
          auto* field = resolve_field(insn->get_field());
          if (field == nullptr ||
              (blocklist_types.count(field->get_class()) != 0u)) {
            continue;
          }
          if (field_type == cp::FieldType::INSTANCE &&
              method::is_init(method) &&
              method->get_class() == field->get_class()) {
            // Don't propagate a field's value in ctors of its class with
            // value after ctor finished.
            continue;
          }
          auto cfg_it = block->to_cfg_instruction_iterator(it);
          auto replacement = ConstantValue::apply_visitor(
              cp::value_to_instruction_visitor(
                  code.cfg().move_result_of(cfg_it)->insn,
                  xstores,
                  method->get_class()),
              wps.get_field_value(field));
          if (replacement.empty()) {
            continue;
          }
          auto* init_class_insn =
              opcode::is_an_sget(op)
                  ? init_classes_with_side_effects.create_init_class_insn(
                        field->get_class())
                  : nullptr;
          if (init_class_insn != nullptr) {
            replacement.insert(replacement.begin(), init_class_insn);
            init_classes++;
          }
          mutation.replace(cfg_it, replacement);
          replacements++;
        }
      }
    }
    mutation.flush();
    if (replacements > 0 && maybe_shrinker) {
      maybe_shrinker->shrink_method(method);
    }
    inlined_count.fetch_add(replacements);
  });
  return {(size_t)inlined_count, (size_t)init_classes};
}

} // namespace

FinalInlinePassV2::Stats FinalInlinePassV2::run(
    const Scope& scope,
    const ConfigFiles& conf,
    int min_sdk,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const cp::NullCheckMethods& null_check_methods,
    const method_override_graph::Graph& method_override_graph,
    const method::MethodHandleFields& method_handle_fields,
    const Config& config,
    std::optional<DexStoresVector*> stores) {
  size_t deleted_clinits = 0;
  const auto clinit_order = reverse_tsort_by_clinit_deps(scope);
  auto wps = final_inline::analyze_and_simplify_clinits(
      scope, init_classes_with_side_effects, xstores, config.blocklist_types,
      {}, null_check_methods, method_override_graph, method_handle_fields,
      clinit_order, &deleted_clinits);
  auto res = inline_final_gets(stores, scope, conf, min_sdk,
                               init_classes_with_side_effects, xstores, wps,
                               config.blocklist_types, cp::FieldType::STATIC);
  return {res.inlined_count, res.init_classes, clinit_order.init_cycles,
          deleted_clinits, clinit_order.left_out.size()};
}

FinalInlinePassV2::Stats FinalInlinePassV2::run_inline_ifields(
    const Scope& scope,
    const ConfigFiles& conf,
    int min_sdk,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const cp::EligibleIfields& eligible_ifields,
    const UnorderedSet<const DexField*>& constructor_only_ifields,
    const cp::NullCheckMethods& null_check_methods,
    const Config& config,
    std::optional<DexStoresVector*> stores) {
  size_t possible_cycles = 0;
  auto wps = final_inline::analyze_and_simplify_inits(
      scope, init_classes_with_side_effects, xstores, config.blocklist_types,
      eligible_ifields, constructor_only_ifields, null_check_methods,
      possible_cycles);
  auto ret = inline_final_gets(stores, scope, conf, min_sdk,
                               init_classes_with_side_effects, xstores, wps,
                               config.blocklist_types, cp::FieldType::INSTANCE);
  ret.possible_cycles = possible_cycles;
  return ret;
}

void FinalInlinePassV2::run_pass(DexStoresVector& stores,
                                 ConfigFiles& conf,
                                 PassManager& mgr) {
  always_assert_log(
      !mgr.init_class_lowering_has_run(),
      "Implementation limitation: FinalInlinePassV2 could introduce new "
      "init-class instructions.");
  auto scope = build_class_scope(stores);
  auto min_sdk = mgr.get_redex_options().min_sdk;
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, conf.create_init_class_insns());
  XStoreRefs xstores(stores, conf.normal_primary_dex());
  cp::NullCheckMethods null_check_methods;
  // The steps below change method bodies and delete <clinit>s, but never which
  // virtual methods exist, so one graph serves both field analyses.
  auto method_override_graph = method_override_graph::build_graph(scope);
  const auto method_handle_fields = method::gather_method_handle_fields(scope);
  auto sfield_stats = run(scope, conf, min_sdk, init_classes_with_side_effects,
                          &xstores, null_check_methods, *method_override_graph,
                          method_handle_fields, m_config, &stores);
  FinalInlinePassV2::Stats ifield_stats{};
  if (m_config.inline_instance_field) {
    const auto constructor_only_ifields = cp::gather_constructor_only_ifields(
        scope, local_pointers::analyze_constructors(scope, {}),
        method_handle_fields);
    cp::EligibleIfields eligible_ifields =
        cp::gather_safely_inferable_ifield_candidates(
            scope, constructor_only_ifields, m_config.allowlist_method_names,
            *method_override_graph);
    ifield_stats =
        run_inline_ifields(scope, conf, min_sdk, init_classes_with_side_effects,
                           &xstores, eligible_ifields, constructor_only_ifields,
                           null_check_methods, m_config, &stores);
    always_assert(ifield_stats.init_classes == 0);
  }
  mgr.incr_metric("num_static_finals_inlined", sfield_stats.inlined_count);
  mgr.incr_metric("num_instance_finals_inlined", ifield_stats.inlined_count);
  mgr.incr_metric("num_init_classes", sfield_stats.init_classes);
  mgr.incr_metric("num_possible_clinit_cycles", sfield_stats.possible_cycles);
  mgr.incr_metric("num_possible_init_cycles", ifield_stats.possible_cycles);
  mgr.incr_metric("num_classes_left_out_of_clinit_order",
                  sfield_stats.left_out_classes);
}

static FinalInlinePassV2 s_pass;
