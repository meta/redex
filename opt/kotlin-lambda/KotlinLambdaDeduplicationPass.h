/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string_view>

#include "Pass.h"

class KotlinLambdaDeduplicationPass : public Pass {
 public:
  // Name used for canonical INSTANCE fields after deduplication.
  // Not named "INSTANCE" to prevent KotlinStatelessLambdaSingletonRemovalPass
  // from inlining the singleton access.
  static constexpr std::string_view kDedupedInstanceName =
      "INSTANCE$redex$dedup";

  KotlinLambdaDeduplicationPass() : Pass("KotlinLambdaDeduplicationPass") {}

  // We require DexLimitsObeyed to ensure this pass runs after InterDex. This
  // allows us to pick the canonical lambda from the lowest-indexed dex file
  // (e.g., classes.dex < classes2.dex) so that higher-indexed dexes can
  // reference it without creating illegal cross-dex references.
  // The canonical lambda can be a package-private class in another package
  // than code redirected to it. We establish NeedsEverythingPublic, so the
  // pass-order check requires a later MakePublicPass to widen access.
  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, RequiresAndPreserves},
        {NeedsEverythingPublic, Establishes},
    };
  }

  std::string get_config_doc() override {
    return R"(
This pass deduplicates Kotlin lambdas that have identical code.

For singleton lambdas (with INSTANCE fields):
1. Picks the canonical lambda from the lowest-indexed dex file (e.g.,
   classes.dex < classes2.dex) so higher-indexed dexes can reference it
2. Renames the canonical's INSTANCE field to prevent later passes from
   inlining it
3. Rewrites all usages of duplicate lambda INSTANCEs to use the canonical's
   INSTANCE

For non-singleton, non-capturing lambdas (without INSTANCE fields, with no-arg
constructors):
1. Picks the canonical lambda from the lowest-indexed dex file
2. Rewrites all new-instance and constructor calls of duplicate lambdas to
   use the canonical's type and constructor

In both cases, every other reference to a duplicate lambda's type or methods
is redirected to the canonical lambda too. The canonical lambda can be a
package-private class in another package, so `MakePublicPass` must run after
this pass.
    )";
  }

  void bind_config() override {
    bind("min_duplicate_group_size",
         kDefaultMinDuplicateGroupSize,
         m_min_duplicate_group_size,
         "Minimum number of lambdas with identical code required to form a "
         "duplicate group for deduplication");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  // If a lambda is not deduped, KotlinStatelessLambdaSingletonRemovalPass
  // rewrites each of its usages with 3 instructions. Slightly more than 4 (5
  // here) may be a good default to start with.
  static constexpr size_t kDefaultMinDuplicateGroupSize = 5;

  size_t m_min_duplicate_group_size{kDefaultMinDuplicateGroupSize};
};
