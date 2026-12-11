/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

namespace static_relo_v2 {

// Relies on L08: moves static methods, even those kept only with
// allowshrinking and allowobfuscation, to other classes.
class StaticReloPassV2 : public Pass {
 public:
  StaticReloPassV2() : Pass("StaticReloPassV2") {}

  std::string get_config_doc() override {
    return "Moves eligible static methods from fieldless utility classes "
           "into the one outside class that reaches them, directly or "
           "through other utility methods. Moved methods become public, and "
           "a later pass such as `RemoveUnreachablePass` can remove utility "
           "classes left empty and unreferenced.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  static std::vector<DexClass*> gen_candidates(const Scope&);
  static int run_relocation(const Scope&, std::vector<DexClass*>&);
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
} // namespace static_relo_v2
