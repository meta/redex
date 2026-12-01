/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class PerfMethodInlinePass : public Pass {
 public:
  PerfMethodInlinePass();

  std::string get_config_doc() override {
    return "Uses method profiles to inline the caller/callee pairs judged "
           "hot, even where that grows code; `decision_mode` chooses how "
           "pairs are picked. It adds no new references to a dex, so it can "
           "run after InterDexPass, but it needs source blocks, must run "
           "before class-initialization lowering, and skips builds without "
           "method profiles or with instrumentation enabled.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {DexLimitsObeyed, Preserves},
        {HasSourceBlocks, RequiresAndEstablishes},
        {NoResolvablePureRefs, Preserves},
        // This may be too conservative as the inliner can be configured not to
        // DCE in the shrinker.
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
        {InitialRenameClass, Preserves},
        {NoWriteBarrierInstructions, Destroys},
    };
  }

  ~PerfMethodInlinePass() override;

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  struct Config;
  std::unique_ptr<Config> m_config{nullptr};
};
