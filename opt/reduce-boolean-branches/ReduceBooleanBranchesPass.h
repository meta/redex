/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "ReduceBooleanBranches.h"

class ReduceBooleanBranchesPass : public Pass {
 public:
  ReduceBooleanBranchesPass() : Pass("ReduceBooleanBranchesPass") {}

  std::string get_config_doc() override {
    return "Replaces branches that only produce a boolean, such as `b ? true "
           ": false`, `b ? false : true` and `o != null ? true : false`, "
           "with straight-line code (`b`, `b ^ 1`, `o instanceof Object`), "
           "and removes double negations such as `!!b`. It then cleans up "
           "with copy propagation and local dead code elimination, saving "
           "branches and instructions in code that tests booleans or "
           "nullness.";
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

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  reduce_boolean_branches_impl::Config m_config;
};
