/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

class CommonSubexpressionEliminationPass : public Pass {
 public:
  CommonSubexpressionEliminationPass()
      : Pass("CommonSubexpressionEliminationPass") {}

  std::string get_config_doc() override {
    return "Reuses results within a method, such as repeated arithmetic, "
           "reads across which the value is known not to change, and "
           "repeated pure calls. It also prunes impossible branches and runs "
           "copy propagation and dead-code elimination after changes. The "
           "global `pure_methods` and `finalish_field_names` options can "
           "make more results reusable.";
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

  void bind_config() override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  bool m_debug;
  bool m_runtime_assertions;
};
