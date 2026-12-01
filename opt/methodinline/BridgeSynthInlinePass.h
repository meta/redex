/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class BridgeSynthInlinePass : public Pass {
 public:
  BridgeSynthInlinePass() : Pass("BridgeSynthInlinePass") {}

  std::string get_config_doc() override {
    return "Inlines simple forwarding helpers such as synthetic field "
           "getters and constructor wrappers, then removes inlined helpers "
           "that are no longer needed. It also replaces calls from "
           "compiler-generated bridges to abstract superclass methods with "
           "an explicit `AbstractMethodError`. Run before "
           "`InitClassLoweringPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
        // This may be too conservative as the inliner can be configured not to
        // DCE in the shrinker.
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
        {NoWriteBarrierInstructions, Destroys},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
