/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>

#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "ConstantPropagationState.h"
#include "ConstantPropagationWholeProgramState.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "InitClassesWithSideEffects.h"
#include "InitDeps.h"
#include "MethodUtil.h"
#include "Pass.h"

class FinalInlinePassV2 : public Pass {
 public:
  struct Config {
    UnorderedSet<const DexType*> blocklist_types;
    UnorderedSet<std::string> allowlist_method_names;
    bool inline_instance_field;
    Config() : inline_instance_field(false) {}
  };

  FinalInlinePassV2() : Pass("FinalInlinePassV2") {}

  std::string get_config_doc() override {
    return "Moves provably safe static field values into the dex class "
           "definition and removes redundant initializer code. Replaces "
           "eligible reads of constant `static final` fields, preserving "
           "class initialization where needed; `inline_instance_field` "
           "extends this to eligible instance fields. Run before "
           "`InitClassLoweringPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
    };
  }

  void bind_config() override {
    bind("inline_instance_field", true, m_config.inline_instance_field,
         "Replaces eligible instance-field reads with constants when Redex "
         "can prove the field has the same value after construction. It "
         "skips classes with multiple constructors and leaves reads inside "
         "the field's own class constructors alone.");
    bind("blocklist_types",
         {},
         m_config.blocklist_types,
         "List of types that this optimization will omit.");
    bind("allowlist_methods_name_checking_ifields_read",
         {},
         m_config.allowlist_method_names,
         "List of methods names that can be ignored when checking on instance "
         "field read in methods invoked by <init>");
  }

  struct Stats {
    size_t inlined_count{0};
    size_t init_classes{0};
    size_t possible_cycles{0};
    size_t deleted_methods{0};
    // Classes left out of the initialization order because they are in, or
    // depend on, an initialization cycle.
    size_t left_out_classes{0};
  };
  static Stats run(
      const Scope&,
      const ConfigFiles& conf,
      int min_sdk,
      const init_classes::InitClassesWithSideEffects&
          init_classes_with_side_effects,
      const XStoreRefs*,
      const constant_propagation::NullCheckMethods& null_check_methods,
      const method_override_graph::Graph& method_override_graph,
      const method::MethodHandleFields& method_handle_fields,
      const Config& config = Config(),
      std::optional<DexStoresVector*> stores = std::nullopt);
  static Stats run_inline_ifields(
      const Scope&,
      const ConfigFiles& conf,
      int min_sdk,
      const init_classes::InitClassesWithSideEffects&
          init_classes_with_side_effects,
      const XStoreRefs*,
      const constant_propagation::EligibleIfields& eligible_ifields,
      const UnorderedSet<const DexField*>& constructor_only_ifields,
      const constant_propagation::NullCheckMethods& null_check_methods,
      const Config& config = Config(),
      std::optional<DexStoresVector*> stores = std::nullopt);

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  Config m_config;
};

namespace final_inline {

// Simplifies the class initializers of the classes in `clinit_order.ordered`,
// which must be `init_deps::reverse_tsort_by_clinit_deps(scope)`.
// `method_handle_fields` are those of the whole program, also when `scope`
// holds only some of its classes.
constant_propagation::WholeProgramState analyze_and_simplify_clinits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const UnorderedSet<std::string>& allowed_opaque_callee_names,
    const constant_propagation::NullCheckMethods& null_check_methods,
    const method_override_graph::Graph& method_override_graph,
    const method::MethodHandleFields& method_handle_fields,
    const init_deps::ClinitOrder& clinit_order,
    size_t* deleted_methods);

class StaticFieldReadAnalysis {
 public:
  using Result = sparta::PatriciaTreeSetAbstractDomain<const DexField*>;

  /*
   * Where the static fields of a class may be read while its initializer runs.
   *
   * `at_insn`: for each instruction of the initializer, the fields of the
   * class that the code it runs (the methods it calls and the class
   * initializers it starts) may read. For a field that only the initializer
   * writes (`get_clinit_only_written_fields`), that code sees its value on
   * entry to the instruction. Instructions whose code reads none of the
   * class's fields are left out. The keys point into the initializer's code,
   * so the map is valid only until that code changes.
   *
   * `read_during_clinit`: the fields that must stay unencoded. These are the
   * fields in `at_insn` plus the ones the initializer reads itself, since any
   * of these reads may run before the initializer writes the field, and
   * encoding the field would change the default value that read sees.
   * Keeping a field unencoded only when such a read can actually precede the
   * write would take a dominance check, and static fields are rarely read
   * while their class initializer runs, so it is not attempted.
   */
  struct ClinitReads {
    UnorderedMap<const IRInstruction*, Result> at_insn;
    Result read_during_clinit;
  };

  StaticFieldReadAnalysis(
      const call_graph::Graph& call_graph,
      const UnorderedSet<std::string>& allowed_opaque_callee_names);

  // The static fields that `method` and the code it runs may read: the
  // methods it calls and the class initializers it starts.
  Result analyze(const DexMethod* method);

  // The static fields of `cls` that the class initializers that run before its
  // own, those of its superclasses and of its superinterfaces that declare
  // default methods, may read.
  Result analyze_reads_before_clinit(const DexClass* cls);

  // Requires `cls` to have a class initializer with code.
  ClinitReads analyze_clinit(const DexClass* cls);

 private:
  const call_graph::Graph& m_graph;
  UnorderedMap<const DexMethod*, Result> m_summaries;
  UnorderedSet<const DexMethod*> m_finalized;
  UnorderedSet<const DexMethodRef*> m_allowed_opaque_callees;

  Result analyze(const DexMethod* method,
                 UnorderedSet<const DexMethod*>& pending_methods);

  // The static fields that the code `insn` in `method` runs may read.
  Result analyze_code_run_by(const DexMethod* method,
                             const IRInstruction* insn);

  // Calls `f` on the sets of methods that `insn` in `method` may run: first
  // the class initializers it starts, then its callees, until `f` returns
  // false. Returns false if what `insn` runs is unknown. If `f` stops first,
  // it returns true without looking at the rest, which is safe because every
  // caller's `f` stops only once its result is top.
  template <typename F>
  bool for_each_method_set_run_by(const DexMethod* method,
                                  const IRInstruction* insn,
                                  F&& f);
};

call_graph::Graph build_class_init_graph(const Scope& scope);

} // namespace final_inline
