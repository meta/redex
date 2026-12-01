/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include <vector>

class PeepholePass : public Pass {
 public:
  PeepholePass() : Pass("PeepholePass") {}

  std::string get_config_doc() override {
    return "Simplifies short instruction sequences within a basic block, for "
           "example by combining adjacent appends of string literals, "
           "folding string length calls on literals, and replacing "
           "multiplication by a power of two with a shift. It also removes "
           "some redundant casts on method results.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {};
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void bind_config() override {
    bind("disabled_peepholes", {}, config.disabled_peepholes,
         "Turns off rewrites by exact name, such as `Arith_MulLit_Power2` "
         "for replacing multiplication by a power of two with a shift, or "
         "`Remove_Redundant_CheckCast` for redundant casts. Unknown names "
         "are ignored.");
  }

 private:
  struct Config {
    std::vector<std::string> disabled_peepholes;
  };
  Config config;
};
