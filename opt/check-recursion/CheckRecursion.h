/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class CheckRecursionPass : public Pass {
 public:
  CheckRecursionPass() : Pass("CheckRecursionPass") {}

  std::string get_config_doc() override {
    return "Works around excessive dex2oat memory use when compiling heavily "
           "self-recursive methods on Android versions before 7.0; it does "
           "nothing when the minimum SDK is 24 or higher. A method with at "
           "least `bad_recursion_count` self-call instructions and no catch "
           "handler gets one self-call wrapped in a catch-all handler that "
           "rethrows, which discourages the compiler from inlining the "
           "method into itself.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  int bad_recursion_count{4};

  void bind_config() override {
    bind("bad_recursion_count", 4, bad_recursion_count,
         "Minimum number of call instructions in a method that resolve to "
         "the method itself (a static count, not recursion depth) for the "
         "anti-inlining handler to be added. Lower values patch more "
         "methods, each with a small rethrowing handler.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
