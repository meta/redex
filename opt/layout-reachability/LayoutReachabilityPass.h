/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

/**
 * This pass is meant to be run after OptimizeResourcesPass. Its purpose is
 * simply to define a discrete place in the pass order for the reachability of
 * classes to be recomputed, after dead resource files have been removed.
 */
class LayoutReachabilityPass : Pass {
 public:
  LayoutReachabilityPass() : Pass("LayoutReachabilityPass") {}

  std::string get_config_doc() override {
    return "Recomputes which classes and methods are kept because the app's "
           "XML resources use them -- classes named in layouts, together "
           "with their constructors, and `android:onClick` handler methods "
           "-- by clearing those marks and rescanning the resources in the "
           "global `apk_dir`. Run it after a pass that deletes or rewrites "
           "resource files, such as `OptimizeResourcesPass`, so that later "
           "unreachable-code removal can drop classes only the removed "
           "resources referred to.";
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
