/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class BranchPrefixHoistingPass : public Pass {
 public:
  BranchPrefixHoistingPass() : Pass("BranchPrefixHoistingPass") {}

  std::string get_config_doc() override {
    return "Moves identical opening instructions from all arms of an `if` or "
           "`switch` to before the branch, so the code appears only once. "
           "After register allocation, Redex skips moves that would need a "
           "scratch register to save the branch condition. If a moved "
           "instruction throws, the reported line may come from a different "
           "arm.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
        {NoUnreachableInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {RenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
