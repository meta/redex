/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "FinalInlineV2.h"

#include <vector>

#include "CFGMutation.h"
#include "ClassInitStrategy.h"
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
#include "Purity.h"
#include "Resolver.h"
#include "Show.h"
#include "Shrinker.h"
#include "StaticFieldAccessAnalysis.h"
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

// ART stores a class's encoded static values right before it runs the class's
// own initializer, once the initialization of its superclasses and of its
// superinterfaces that declare default methods has finished or is already in
// progress on the same thread. `written_before` holds the fields of the class
// that those initializers may write. The dex file lists the values in the order
// of the fields and stops at the last nonzero one, and later passes may still
// change that order by renaming, removing or adding fields. So when
// `written_before` is not empty, encoding never changes whether a field's value
// is zero (no value, or 0, false, null or 0.0, but not -0.0). Then, whatever
// order the fields end up in, ART stores into the same fields as it would
// without this encoding, so the encoding never makes ART overwrite, or stop
// overwriting, a value those initializers wrote. Keeps L22. This does not stop
// a later pass that renames, removes or adds fields from changing those stores.
// Example: a superclass initializer writes 7 to `A0`. Encoding `A = 5` would
// store nothing into `A0` while `A` sorts first, but would store 0 into it
// once renaming moves `A` after `A0`.
void encode_values(DexClass* cls,
                   const FieldEnvironment& field_env,
                   const PatriciaTreeSet<const DexField*>& blocklist,
                   const cp::StaticFieldAccessAnalysis::Result& written_before,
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
    if (!written_before.empty()) {
      // DexField::set_value gives every static field a value, zero if the dex
      // file encodes none.
      const auto* old_value = field->get_static_value();
      always_assert_log(old_value != nullptr, "%s has no static value",
                        SHOW(field));
      if (encoded_value->is_zero() != old_value->is_zero()) {
        continue;
      }
    }
    field->set_value(std::move(encoded_value));
    TRACE(FINALINLINE, 2, "Found encodable field: %s %s", SHOW(field),
          SHOW(value));
  }
}

} // namespace

namespace final_inline {

/*
 * This method determines the values of the static fields after the <clinit>
 * has finished running and generates their encoded_value equivalents.
 *
 * Additionally, for static final fields, it returns, as a WholeProgramState,
 * the values that code outside the <clinit> can see.
 *
 * Relies on L02: app code that a library call in the <clinit> runs may see a
 * field's encoded value before the <clinit> would have stored it.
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
    const method::MethodHandlePins& method_handle_pins,
    const init_deps::ClinitOrder& clinit_order,
    size_t* deleted_methods) {
  const UnorderedSet<DexMethodRef*> pure_methods = get_pure_methods();
  cp::WholeProgramState wps(blocklist_types);
  const auto clinit_only_fields =
      cp::get_clinit_only_written_fields(scope, method_handle_pins);

  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, method_override_graph,
                                         allowed_opaque_callee_names);

  for (DexClass* cls : clinit_order.ordered) {
    auto* clinit = cls->get_clinit();
    if (clinit != nullptr && !method::is_optimizable(clinit)) {
      continue;
    }
    const auto written_before = analysis.analyze_writes_before_clinit(cls);
    ConstantEnvironment env;
    cp::set_clinit_entry_values(cls, written_before, &env);
    // The values that code other than the initializer may read from the
    // fields, besides their values at its end in `env`.
    cp::ConstantFieldPartition seen;
    if (clinit != nullptr) {
      auto* code = clinit->get_code();
      {
        auto& cfg = code->cfg();
        cfg.calculate_exit_block();
        const auto clinit_writes = analysis.analyze_clinit_writes(cls);
        constant_propagation::WholeProgramStateAccessor wps_accessor(wps);
        // Every call of the unchanged <clinit> has an entry in
        // `clinit_writes`, so the analysis needs no `CallsRunningNoAppCode`.
        cp::intraprocedural::FixpointIterator intra_cp(
            cfg,
            CombinedAnalyzer(cp::ClinitFieldAnalyzerState(
                                 cls->get_type(), &clinit_only_fields,
                                 /* calls */ nullptr, &clinit_writes),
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
        const auto reads = analysis.analyze_clinit_reads(cls);
        cp::join_values_seen_during_clinit(reads, intra_cp, cfg, &seen);

        // Generate the new encoded_values and, if needed, re-run the analysis.
        // When what a clinit instruction runs is unknown, read_during_clinit
        // holds every field of the class, so nothing is encoded.
        encode_values(cls, env.get_field_environment(),
                      reads.read_during_clinit.elements(), written_before,
                      xstores);
        auto fresh_env = ConstantEnvironment();
        cp::set_clinit_entry_values(cls, written_before, &fresh_env);
        // Encoding changes nothing else the analysis reads, so from the same
        // entry state it would reach the same fixpoint on the unchanged code.
        if (!fresh_env.equals(entry_env)) {
          intra_cp.run(fresh_env);
        }

        // Detect any field writes made redundant by the new encoded_values and
        // remove those sputs.
        cp::Transform::Config transform_config;
        transform_config.class_under_init = cls->get_type();
        // ConstantPropagationPass does the areEqual swap and branch forwarding.
        transform_config.swap_kotlin_areequal = false;
        transform_config.forward_targets = false;
        cp::Transform(transform_config, null_check_methods)
            .apply(intra_cp, wps, cfg, xstores, /* is_static */ true,
                   cls->get_type(), clinit->get_proto());
        // Delete the instructions rendered dead by the removal of those sputs.
        LocalDce(&init_classes_with_side_effects, pure_methods)
            .dce(cfg, /* normalize_new_instances */ true, is_static(clinit),
                 clinit->get_class());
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
    // encoding. Keeps L22: joining 0 keeps those reads from being folded to the
    // values the <clinit> stores.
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
 *
 * The recorded values are those at the end of the constructor. Where one is a
 * constant, reads elsewhere that the pass can replace get that constant. Relies
 * on L17 (specbreaker.md): synchronization can rule out the exit constant for a
 * particular racy read, but the pass still replaces the read with it. When this
 * pass simplifies another class's constructor, it can also keep a racy read of
 * the field in place but remove a branch for the default or an overwritten
 * value that the read can still return. Relies on L18: for these fields, Redex
 * disregards the default that an object created without a constructor would
 * expose.
 *
 * Accounts for L15 (specbreaker.md), which lets a constructor of any
 * superclass, not only of the direct one, initialize an object: without the
 * `relaxed_init_inline` option, the inliner inlines a constructor that calls a
 * superclass's constructor only at a `this(...)` call in another constructor of
 * its own class. With the option, it may inline such a constructor into any
 * caller, such as a subclass's constructor or the code that creates an object.
 * The caller then calls that superclass's constructor directly on the object.
 * For example, `M()` sets an `int` field `x` to 1, and `T()`, the constructor
 * of `M`'s subclass `T`, calls the empty `M(boolean)`. Once `M(boolean)` is
 * inlined into `T()` and deleted, `T()` calls `Object`'s constructor directly.
 * `M()` is then the only constructor of `M`, but `x` stays 0 on a new `T`, and
 * replacing reads of `x` on a `T` with 1 would be wrong. So the values at the
 * end of a class's constructor need not hold for every object of the class or
 * of its subclasses. This analysis therefore leaves out every class that
 * `gather_classes_with_skipped_constructors` returns: each class of the app
 * whose constructors a constructor call in `scope` may skip (never
 * `java.lang.Object`, whose constructor sets no field).
 */
cp::WholeProgramState analyze_and_simplify_inits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const cp::InferableIfields& inferable_ifields,
    const UnorderedSet<const DexField*>& constructor_only_ifields,
    const cp::NullCheckMethods& null_check_methods,
    size_t& possible_cycles) {
  const auto& eligible_ifields = inferable_ifields.fields;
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
  const auto classes_with_skipped_constructors =
      cp::gather_classes_with_skipped_constructors(scope);
  auto analyze_and_simplify_init =
      [&](DexClass* cls) -> std::optional<FieldEnvironment> {
    if (cls->is_external() ||
        classes_with_skipped_constructors.count(cls->get_type()) != 0u) {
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
      for (auto* field : cls->get_ifields()) {
        auto it = inferable_ifields.observed_from.find(field);
        if (it != inferable_ifields.observed_from.end() &&
            !cp::keeps_final_value_from(cfg, intra_cp, field, it->second,
                                        env.get(field))) {
          // Other code may read the field while it holds a value that its
          // final value does not cover, so the class's result marks the field
          // unknown.
          env.set(field, ConstantValue::top());
        }
      }

      // Remove redundant iputs in inits
      cp::Transform::Config transform_config;
      transform_config.constructor_fields = &constructor_fields;
      // ConstantPropagationPass does the areEqual swap and branch forwarding.
      transform_config.swap_kotlin_areequal = false;
      transform_config.forward_targets = false;
      cp::Transform(transform_config, null_check_methods)
          .apply(intra_cp, wps, cfg, xstores, /* is_static */ false,
                 cls->get_type(), ctor->get_proto());
      // Delete the instructions rendered dead by the removal of those iputs.
      LocalDce(&init_classes_with_side_effects, pure_methods)
          .dce(cfg, /* normalize_new_instances */ true, is_static(ctor),
               ctor->get_class());
    }
    // When constant propagation finds no path to an exit of the constructor,
    // the exit state is Bottom, as when every path calls a method on null and
    // nothing catches the exception. No object finishes construction. Yet code
    // may read the fields of one that escaped before the exception, and
    // env.set() above does not change a Bottom state. So record nothing:
    // WholeProgramState::get_field_value then answers Top for every field of
    // the class. Recording the Bottom state would bind the fields to Bottom, a
    // claim that they never hold a value.
    if (env.is_bottom()) {
      return std::nullopt;
    }
    return env.get_field_environment();
  };
  for (const auto& level : group_by_init_deps(scope, possible_cycles)) {
    auto field_envs = workqueue_map<std::optional<FieldEnvironment>>(
        level.size(), [&](size_t i, std::optional<FieldEnvironment>& env) {
          env = analyze_and_simplify_init(level[i]);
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
          // This pass does not preserve `DexLimitsObeyed`, so it runs before
          // InterDex packs the dexes.
          auto replacement = ConstantValue::apply_visitor(
              cp::value_to_instruction_visitor(
                  code.cfg().move_result_of(cfg_it)->insn,
                  xstores,
                  /* x_dex_refs */ nullptr,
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
          // Relies on L05: replacing an iget removes it, so a null receiver
          // no longer throws NullPointerException here. L05 allows this only
          // for an iget that can complete normally; this code does not check
          // for a receiver that is always null.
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
    const method::MethodHandlePins& method_handle_pins,
    const Config& config,
    std::optional<DexStoresVector*> stores) {
  size_t deleted_clinits = 0;
  const auto clinit_order = reverse_tsort_by_clinit_deps(scope);
  auto wps = final_inline::analyze_and_simplify_clinits(
      scope, init_classes_with_side_effects, xstores, config.blocklist_types,
      {}, null_check_methods, method_override_graph, method_handle_pins,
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
    const cp::InferableIfields& inferable_ifields,
    const UnorderedSet<const DexField*>& constructor_only_ifields,
    const cp::NullCheckMethods& null_check_methods,
    const Config& config,
    std::optional<DexStoresVector*> stores) {
  size_t possible_cycles = 0;
  auto wps = final_inline::analyze_and_simplify_inits(
      scope, init_classes_with_side_effects, xstores, config.blocklist_types,
      inferable_ifields, constructor_only_ifields, null_check_methods,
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
  // virtual methods exist, so one graph serves both field analyses. They may
  // remove method handles but add none, and keep every field, so the pins stay
  // a superset of what the remaining handles pin.
  auto method_override_graph = method_override_graph::build_graph(scope);
  const auto method_handle_pins = method::gather_method_handle_pins(scope);
  auto sfield_stats = run(scope, conf, min_sdk, init_classes_with_side_effects,
                          &xstores, null_check_methods, *method_override_graph,
                          method_handle_pins, m_config, &stores);
  FinalInlinePassV2::Stats ifield_stats{};
  if (m_config.inline_instance_field) {
    const auto constructor_only_ifields = cp::gather_constructor_only_ifields(
        scope, local_pointers::analyze_constructors(scope, {}),
        method_handle_pins);
    // Relies on L17 (specbreaker.md): consider the stores the constructor
    // makes to a field before the first point where another thread could get
    // the object or code outside the constructor could read the field. Redex
    // treats those stores as already done, in constructor order, for a thread
    // that gets the object through a data race. For each field, the early-read
    // check records the constructor instructions where it finds a possible
    // read or escape. When it checks a callee whose name the option
    // allowlist_methods_name_checking_ifields_read lists, it skips only the
    // field reads in that callee's own code.
    // run_inline_ifields may replace reads outside the constructor with a
    // constant inferred at normal return. The field must already hold that
    // constant at every recorded instruction and keep it on every path from
    // there, including paths that throw.
    const auto inferable_ifields = cp::gather_inferable_ifields(
        scope, constructor_only_ifields, m_config.allowlist_method_names,
        *method_override_graph);
    ifield_stats = run_inline_ifields(
        scope, conf, min_sdk, init_classes_with_side_effects, &xstores,
        inferable_ifields, constructor_only_ifields, null_check_methods,
        m_config, &stores);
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
