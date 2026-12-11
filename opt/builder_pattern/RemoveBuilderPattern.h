/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

namespace builder_pattern {

// Relies on L14: removed builder allocations no longer fail.
class RemoveBuilderPatternPass : public Pass {
 public:
  RemoveBuilderPatternPass() : Pass("RemoveBuilderPatternPass") {}

  std::string get_config_doc() override {
    return "Replaces eligible builders' fields with registers after inlining "
           "the calls that use them. Set `roots` to choose builder base "
           "classes; only leaf subclasses are candidates. Redex skips "
           "builders whose instances escape and types listed in `blocklist` "
           "or used as field types.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, RequiresAndPreserves},
    };
  }

  explicit RemoveBuilderPatternPass(const std::string& name) : Pass(name) {}

  void bind_config() override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  std::unique_ptr<Pass> clone(const std::string& new_name) const override {
    return std::make_unique<RemoveBuilderPatternPass>(new_name);
  }

 private:
  std::vector<const DexType*> m_roots;
  std::vector<const DexType*> m_blocklist;
  size_t m_max_num_inline_iteration;
};

} // namespace builder_pattern
