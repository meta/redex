/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "MethodInliner.h"
#include "Pass.h"

class MethodInlinePass : public Pass {
 public:
  MethodInlinePass() : Pass("MethodInlinePass") {}

  std::string get_config_doc() override {
    return "Copies eligible method bodies into their call sites across the "
           "whole app, using a code-size estimate to choose where to inline, "
           "and can remove callees that are no longer needed. Run it before "
           "InterDexPass and before class-initialization lowering; after dex "
           "assignment use IntraDexInlinePass.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {NoResolvablePureRefs, Preserves},
        // This may be too conservative as the inliner can be configured not to
        // DCE in the shrinker.
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
        {NoWriteBarrierInstructions, Destroys},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  InlinerCostConfig m_inliner_cost_config;
  HotColdInliningBehavior m_hot_cold_inlining_behavior;
  bool m_partial_hot_hot;
};
