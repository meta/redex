/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <cstdint>

#include "HotCallsites.h"
#include "Pass.h"
#include "PassManager.h"

class ArtProfileWriterPass : public Pass {
 public:
  // See `never_inline_analysis::kDefaultMinHotCallsitesMinCodeUnits`.
  static constexpr uint32_t kDefaultNeverInlineMinHotCallsitesMinCodeUnits =
      never_inline_analysis::kDefaultMinHotCallsitesMinCodeUnits;

  ArtProfileWriterPass() : Pass("ArtProfileWriterPass") {}

  std::string get_config_doc() override {
    return "Writes human-readable ART baseline profiles from the app's "
           "profile data, including `<config>-baseline-profile.txt` for each "
           "generated configuration. It writes only root-store entries and "
           "drops methods that ART cannot compile. Run it near the end, "
           "after passes that change the code.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return redex_properties::simple::preserves_all();
  }

  void bind_config() override;
  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  bool m_never_inline_estimate;
  bool m_never_inline_attach_annotations;
  float m_never_inline_hot_block_appear_threshold;
  float m_never_inline_hot_method_appear_threshold;
  size_t m_never_inline_max_caller_instructions;
  size_t m_never_inline_max_caller_registers;
  uint32_t m_never_inline_max_callee_code_units;
  size_t m_never_inline_min_callee_instructions;
  size_t m_never_inline_min_hot_callsites;
  uint32_t m_never_inline_min_hot_callsites_min_code_units;
  bool m_include_strings_lookup_class;
  std::optional<ReserveRefsInfoHandle> m_reserved_refs_handle;
  std::optional<bool> m_override_strip_classes;
  uint32_t m_huge_method_max;
  size_t m_topoff_target_entries;
};
