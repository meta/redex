/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>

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
         "skips classes with multiple constructors. It also skips a class "
         "`C` when a constructor call may initialize an object of `C`, or of "
         "a subclass, without running any constructor of `C`. For example, "
         "once Redex inlines a constructor of `C` into a constructor of a "
         "subclass, or into code that creates a `C`, that code may call a "
         "constructor of a superclass of `C` instead of a constructor of `C`. "
         "It leaves reads inside the field's own class constructors alone.");
    bind("blocklist_types",
         {},
         m_config.blocklist_types,
         "List of types that this optimization will omit.");
    bind("allowlist_methods_name_checking_ifields_read",
         {},
         m_config.allowlist_method_names,
         "Names of methods whose instance field reads are ignored when "
         "checking which fields may be read while an object is constructed. "
         "Only the reads in their own code are ignored: their calls, and any "
         "store or throw of the object, are still checked. A method that "
         "Redex has no code for, or that is excluded from optimization, is "
         "never exempt.");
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
      const method::MethodHandlePins& method_handle_pins,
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
// `method_handle_pins` and `method_override_graph` are those of the whole
// program, also when `scope` holds only some of its classes.
constant_propagation::WholeProgramState analyze_and_simplify_clinits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const UnorderedSet<std::string>& allowed_opaque_callee_names,
    const constant_propagation::NullCheckMethods& null_check_methods,
    const method_override_graph::Graph& method_override_graph,
    const method::MethodHandlePins& method_handle_pins,
    const init_deps::ClinitOrder& clinit_order,
    size_t* deleted_methods);

} // namespace final_inline
