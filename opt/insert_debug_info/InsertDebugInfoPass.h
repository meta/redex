/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class InsertDebugInfoPass : public Pass {
 public:
  InsertDebugInfoPass() : Pass("InsertDebugInfoPass") {}

  std::string get_config_doc() override {
    return "Adds a source position at a method's entry when it has none, so "
           "its first instructions have a source location. It copies the "
           "method's lowest-line position, preferring positions that name "
           "the method itself, and skips the method if those positions come "
           "from different files; a method with no positions and no debug "
           "info gets a synthetic position at line 0 of `UnknownSource`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
