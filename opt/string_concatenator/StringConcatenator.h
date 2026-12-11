/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L14: drops the initializer's StringBuilder allocations.
class StringConcatenatorPass : public Pass {
 public:
  StringConcatenatorPass() : Pass("StringConcatenatorPass") {}

  std::string get_config_doc() override {
    return "Folds `StringBuilder` concatenations of known strings in simple "
           "static initializers into encoded values of `static final String` "
           "fields, then deletes the initializer. Run it after "
           "`FinalInlinePassV2` to expose string constants.";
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
