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
#include "IFieldAnalysisUtil.h"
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
           "extends this to eligible instance fields: reads of such a field "
           "outside its class's single constructor can be replaced with the "
           "constant that every normal return of the constructor leaves in "
           "the field. If other code may read the field during "
           "construction, the field must already hold that constant at "
           "every point where such a read could start and keep it from "
           "there on, including on paths that throw. Run before "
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
         "Replaces eligible instance-field reads with constants. To use "
         "the value at the end of construction, Redex must prove that "
         "every object of the class holds the same constant then and keeps "
         "it, and that other code cannot see a different value during "
         "construction. It skips classes with multiple constructors. It "
         "also skips a class `C` when a constructor call may initialize an "
         "object of `C`, or of a subclass, without running any constructor "
         "of `C`. For example, once Redex inlines a constructor of `C` into "
         "a constructor of a subclass, or into code that creates a `C`, "
         "that code may call a constructor of a superclass of `C` instead "
         "of a constructor of `C`. In a constructor of the field's class, "
         "it replaces a read only when it can prove the field's value at "
         "that read; the value after construction alone is not enough.");
    bind("blocklist_types",
         {},
         m_config.blocklist_types,
         "List of types that this optimization will omit.");
    bind("allowlist_methods_name_checking_ifields_read",
         {},
         m_config.allowlist_method_names,
         "Names of methods whose instance field reads are ignored when "
         "finding the fields that methods called by a constructor may read "
         "during construction. Only the reads in their own code are ignored: "
         "the calls those methods make, and any store or throw of the object, "
         "are still checked. A method that Redex has no code for, or that is "
         "excluded from optimization, is never exempt.");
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
  // Replaces reads of the fields in `inferable_ifields.fields`, outside their
  // class's constructors, with their known values at the end of the class's
  // only constructor. For a field in `observed_from`, that value is used only
  // if it covers every value the field may hold at and after each instruction
  // listed for it (see keeps_final_value_from). A field missing from
  // `observed_from` gets no such check. For a class with one constructor, every
  // field that other code may read during construction must be listed there or
  // left out of `fields`. The reads of the fields of a class with several
  // constructors stay. The reads of a class's fields stay when constant
  // propagation finds no path to an exit of its constructor.
  static Stats run_inline_ifields(
      const Scope&,
      const ConfigFiles& conf,
      int min_sdk,
      const init_classes::InitClassesWithSideEffects&
          init_classes_with_side_effects,
      const XStoreRefs*,
      const constant_propagation::InferableIfields& inferable_ifields,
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

// Simplifies the constructors it analyzes in `scope` and returns what it
// infers about the fields in `inferable_ifields.fields` at the end of
// construction. It skips external classes, classes with more than one
// constructor and classes whose constructors may be skipped by a constructor
// call in `scope` (see gather_classes_with_skipped_constructors). It also skips
// a class if its only constructor has no code, is excluded from optimization or
// takes an argument of the class's own type. The fields of skipped classes read
// as Top (unknown). A field also reads as Top when its class is in
// `blocklist_types`, when it is `transient`, `volatile` or kept, or when
// keeps_final_value_from rejects its value at the end of construction. The
// values at the end of construction are those at the end of the constructor's
// CFG exit block. A block ending in a return or an uncaught throw can be a CFG
// exit. For a loop with no outgoing edge, the CFG picks one block as an exit
// even though the constructor may run forever. If there are several exits, the
// CFG joins them in a single block. If constant propagation finds no reachable
// state at the end of the exit block, the class gets no field values, so
// get_field_value answers Top for its fields.
constant_propagation::WholeProgramState analyze_and_simplify_inits(
    const Scope& scope,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    const XStoreRefs* xstores,
    const UnorderedSet<const DexType*>& blocklist_types,
    const constant_propagation::InferableIfields& inferable_ifields,
    const UnorderedSet<const DexField*>& constructor_only_ifields,
    const constant_propagation::NullCheckMethods& null_check_methods,
    size_t& possible_cycles);

} // namespace final_inline
