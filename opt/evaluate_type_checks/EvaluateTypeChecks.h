/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "Shrinker.h"

class DexType;
class DexMethod;
class XStoreRefs;

namespace check_casts {

class EvaluateTypeChecksPass : public Pass {
 public:
  EvaluateTypeChecksPass() : Pass("EvaluateTypeChecksPass") {}

  std::string get_config_doc() override {
    return "Removes casts that cannot fail, simplifies `instance-of` checks "
           "to false or to a null test when the inferred type permits, and "
           "treats a cast result as null when only null can pass it. Run "
           "after `IntrinsifyNullChecksPass`; run `ReserveAreEqualRefPass` "
           "after the last pass that runs constant propagation, including "
           "this pass's cleanup.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
        {InitialRenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  // Exposed for testing.
  static std::optional<int32_t> evaluate(const DexType* src_type,
                                         const DexType* test_type);
  static void optimize(DexMethod* m, shrinker::Shrinker& shrinker);
};

} // namespace check_casts
