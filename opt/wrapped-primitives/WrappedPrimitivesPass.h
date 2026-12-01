/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// A wrapped primitive is a type with a constructor taking a primitive, that is
// largely used to achieve some special kind of type safety above just a
// primitive. Configurations will specify the wrapper type name, and APIs that
// it is sanctioned to be used in. For wrapper instances that can be replaced
// directly with the primitive itself safely (based on easily understood
// instantiation) this pass will make modifications.
class WrappedPrimitivesPass : public Pass {
 public:
  WrappedPrimitivesPass() : Pass("WrappedPrimitivesPass") {}

  std::string get_config_doc() override {
    return "Rewrites configured calls to pass a wrapper's known primitive "
           "value instead of the wrapper object. Put this pass after the "
           "`InterproceduralConstantPropagationPass` runs that should "
           "rewrite those calls: it ends the rewriting window and stops "
           "protecting the replacement methods from removal.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {UltralightCodePatterns, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void bind_config() override;
  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  // Used for later validation and informational metrics.
  std::set<std::string> m_wrapper_type_names;
  friend class ValidateWrappedPrimitivesPass;
};

class ValidateWrappedPrimitivesPass : public Pass {
 public:
  ValidateWrappedPrimitivesPass() : Pass("ValidateWrappedPrimitivesPass") {}

  std::string get_config_doc() override {
    return "Run after `WrappedPrimitivesPass` to count remaining fields of "
           "each recognized wrapper type and static fields that are written "
           "but never read, including how many cannot be deleted. The pass "
           "only reports metrics and does nothing if `WrappedPrimitivesPass` "
           "is not enabled.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return redex_properties::simple::preserves_all();
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
