/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class ReorderInterfacesDeclPass : public Pass {
 public:
  ReorderInterfacesDeclPass() : Pass("ReorderInterfacesDeclPass") {}

  std::string get_config_doc() override {
    return "Sorts each class's declared interfaces so that interfaces whose "
           "methods are called from more places in the app come first, "
           "breaking ties by type name. The intent is to shorten runtime "
           "lookups that scan this list in order.";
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

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
