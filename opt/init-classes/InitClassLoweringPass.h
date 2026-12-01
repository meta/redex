/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

class InitClassLoweringPass : public Pass {
 public:
  InitClassLoweringPass() : Pass("InitClassLoweringPass") {}

  std::string get_config_doc() override {
    return "Keeps class initializers running when earlier optimizations "
           "remove the code that used to trigger them. It removes redundant "
           "`init-class` instructions and normally lowers the rest to static "
           "field reads, adding a field only when needed. Run it after the "
           "last pass that can introduce `init-class` instructions.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Establishes},
        {NoResolvablePureRefs, Preserves},
        {RenameClass, Preserves},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  bool m_drop{false};
  bool m_log_init_classes{false};
  bool m_log_in_clinits{false};
};
