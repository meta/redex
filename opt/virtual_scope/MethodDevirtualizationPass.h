/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class MethodDevirtualizationPass : public Pass {
 public:
  MethodDevirtualizationPass() : Pass("MethodDevirtualizationPass") {}

  std::string get_config_doc() override {
    return "Turns private instance methods (other than constructors) and "
           "virtual methods that neither override nor are overridden into "
           "static methods, rewriting their calls to `invoke-static`. By "
           "default only methods that never read `this` are converted, "
           "dropping the receiver argument, so converted calls no longer "
           "check the receiver for null; methods named by method handles, "
           "annotated with one of `no_devirtualize_annos`, or that keep rules "
           "forbid deleting or renaming (unless `ignore_keep` is set) are "
           "skipped.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
    };
  }

  void bind_config() override {
    bind("staticize_vmethods_not_using_this",
         true,
         m_staticize_vmethods_not_using_this,
         "Converts virtual methods that neither override nor are "
         "overridden and never read `this` into static methods, dropping "
         "the receiver argument from their calls; converted calls no "
         "longer check the receiver for null.");
    bind("staticize_vmethods_using_this",
         false,
         m_staticize_vmethods_using_this,
         "Converts virtual methods that neither override nor are "
         "overridden but do read `this` into static methods that take the "
         "receiver as an explicit first parameter. Converted calls no "
         "longer check the receiver for null; a null receiver now fails "
         "only where the method dereferences it, if at all.");
    bind("staticize_dmethods_not_using_this",
         true,
         m_staticize_dmethods_not_using_this,
         "Converts private instance methods (other than constructors) that "
         "never read `this` into static methods, dropping the receiver "
         "argument from their calls in the app.");
    bind("staticize_dmethods_using_this",
         false,
         m_staticize_dmethods_using_this,
         "Converts private instance methods (other than constructors) that "
         "do read `this` into static methods that take the receiver as an "
         "explicit first parameter, turning their `invoke-direct` calls "
         "into `invoke-static`.");
    bind("ignore_keep", false, m_ignore_keep,
         "Also converts methods that keep rules forbid deleting or "
         "renaming; by default they are skipped. They still become static, "
         "which breaks reflective or external callers that expect an "
         "instance method.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  bool m_staticize_vmethods_not_using_this;
  bool m_staticize_vmethods_using_this;
  bool m_staticize_dmethods_not_using_this;
  bool m_staticize_dmethods_using_this;
  bool m_ignore_keep;
};
