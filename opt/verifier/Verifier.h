/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class VerifierPass : public Pass {
 public:
  VerifierPass() : Pass("VerifierPass") {}

  std::string get_config_doc() override {
    return "Writes class references found in bytecode to "
           "`redex-class-dependencies.txt` as `store:Source->store:Target` "
           "lines and reports the number of distinct class pairs. A "
           "reference to a store that the source store does not depend on is "
           "only logged as trace output, not reported as a build error.";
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
