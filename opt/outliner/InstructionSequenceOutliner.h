/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "OutliningProfileGuidance.h"
#include "Pass.h"

namespace outliner {

struct Config {
  size_t min_insns_size{3};
  size_t max_insns_size{77};
  bool reorder_with_method_profiles{true};
  bool derive_method_profiles_stats{false};
  bool reuse_outlined_methods_across_dexes{true};
  size_t max_outlined_methods_per_class{100};
  size_t savings_threshold{10};
  bool outline_from_primary_dex{false};
  bool full_dbg_positions{false};
  bool debug_make_crashing{false};
  ProfileGuidanceConfig profile_guidance;
  bool outline_control_flow{true};
  bool obfuscate_method_names{false};
  size_t cost_method_metadata{8};
  size_t cost_method_body{8};
  size_t cost_invoke_with_result{4};
  size_t cost_invoke_without_result{3};
  size_t max_args{5};
  UnorderedSet<std::string> outline_blocklist_prefixes;
};

} // namespace outliner

// Relies on L14: outlined code runs one frame deeper.
class InstructionSequenceOutliner : public Pass {
 public:
  InstructionSequenceOutliner() : Pass("InstructionSequenceOutlinerPass") {}

  std::string get_config_doc() override {
    return "Shrinks dex code by replacing repeated instruction sequences, "
           "including some branches that rejoin, with calls to a shared "
           "helper method. It looks for repeats within each dex and can "
           "protect hot code using profiles. Run it after `InterDexPass` and "
           "before register allocation, preferably before "
           "`DedupStringsPass`. `MakePublicPass` must run after this pass: "
           "an outlined method can live in an existing class that some of "
           "its callers cannot access, and its code can name members that "
           "its host class cannot access.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {HasSourceBlocks, RequiresAndEstablishes},
        {NoResolvablePureRefs, Preserves},
        {SpuriousGetClassCallsInterned, RequiresAndEstablishes},
        {InitialRenameClass, Preserves},
        {NeedsEverythingPublic, Establishes},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector& stores,
                ConfigFiles& config,
                PassManager& mgr) override;

 private:
  outliner::Config m_config;
  size_t m_iteration{0};
};
