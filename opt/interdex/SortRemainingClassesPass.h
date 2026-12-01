/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class SortRemainingClassesPass : public Pass {
 public:
  explicit SortRemainingClassesPass() : Pass("SortRemainingClassesPass") {}

  std::string get_config_doc() override {
    return "Reorders classes within each dex for better compression without "
           "moving them between files. Performance-sensitive classes and "
           "canaries stay in their existing relative order at the front, "
           "followed by classes ordered using method profiles or a startup "
           "method list. Run after `InterDexPass` and set `enable_pass` to "
           "turn it on; compression sorting skips the primary dex by "
           "default.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, RequiresAndEstablishes},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void bind_config() override {
    bind("enable_pass", false, m_enable_pass,
         "Whether to enable SortRemainingClassesPass.");
    bind("sort_primary_dex", false, m_sort_primary_dex,
         "Whether to sort classes in primary dex.");
    bind("sort_for_speed", false, m_sort_for_speed,
         "Whether to sort classes based on profiles.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  // This pass should be enabled only for apps which have betamaps and deep data
  // enabled.
  bool m_enable_pass;
  // Whether the classes in primary dex should be sorted.
  bool m_sort_primary_dex;
  // Whether classes should be ordered based on profiling data. This applies to
  // the primary dex as well.
  bool m_sort_for_speed;
};
