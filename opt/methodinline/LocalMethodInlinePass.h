/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class LocalMethodInlinePass : public Pass {
 public:
  LocalMethodInlinePass() : Pass("LocalMethodInlinePass") {}

  std::string get_config_doc() override {
    return "Inlines calls when the cost of the specialized body is no higher "
           "than keeping the call, without relying on savings from deleting "
           "the callee. Run it before `MethodInlinePass` to keep more "
           "inlining opportunities affordable higher up the call graph. "
           "Requires `use_call_site_summaries` and must run before "
           "`InitClassLoweringPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {NoResolvablePureRefs, Preserves},
        // This may be too conservative as the inliner can be configured not to
        // DCE in the shrinker.
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
        {NoWriteBarrierInstructions, Destroys},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
