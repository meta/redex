/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

// Accounts for L16: lowers the store-store barrier that follows the stores of
// a constructor whose fields lost `final`.
class WriteBarrierLoweringPass : public Pass {
 public:
  WriteBarrierLoweringPass() : Pass("WriteBarrierLoweringPass") {}

  std::string get_config_doc() override {
    return "Turns internal write barriers, such as those needed after "
           "inlining certain constructors, into writes to a generated "
           "volatile field so earlier field stores stay ordered. Run it "
           "after inlining passes that can emit barriers and before final "
           "register allocation.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoWriteBarrierInstructions, Establishes},
        {NoUnreachableInstructions, Preserves},
        {RenameClass, Preserves},
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
    };
  }

  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  std::optional<ReserveRefsInfoHandle> m_reserved_refs_handle;
};
