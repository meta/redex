/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "ShrinkerConfig.h"

class ShrinkerPass : public Pass {
 public:
  ShrinkerPass() : Pass("ShrinkerPass") {}

  std::string get_config_doc() override {
    return "Cleans up eligible method bodies throughout the app by folding "
           "constants, eliminating redundant work and dead code, and merging "
           "duplicate blocks or shared branch prefixes. You can choose the "
           "cleanup steps and optionally run register allocation. Run it "
           "after `IntrinsifyNullChecksPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        // This may be too conservative as the shrinker can be configured not to
        // DCE.
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
    };
  }

  void bind_config() override;
  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  shrinker::ShrinkerConfig m_config;
};
