/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <map>
#include <string>

#include "ApproximateShapeMerging.h"
#include "DexClass.h"
#include "PositionJoin.h"
#include "RelaxedInits.h"

class PassManager;

namespace class_merging {

struct ModelStats {
  // Model level stats
  uint32_t m_all_types = 0;
  uint32_t m_non_mergeables = 0;
  uint32_t m_excluded = 0;
  uint32_t m_dropped = 0;
  // InterDex grouping stats
  std::map<InterdexSubgroupIdx, size_t> m_interdex_groups;
  // Hot/cold grouping stats
  uint32_t m_hot_cold_split_groups = 0;
  uint32_t m_hot_mergeables = 0;
  uint32_t m_cold_mergeables = 0;
  uint32_t m_hot_cold_dropped = 0;
  // Groups split before dex 037 because their mergeables override different
  // interface default methods, and mergeables dropped by those splits.
  uint32_t m_default_method_split_groups = 0;
  uint32_t m_default_method_dropped = 0;
  // MergingStrategy grouping stats
  std::map<size_t, size_t> m_merging_size_counts;
  // Stats for approximate shape merging
  ApproximateStats m_approx_stats{};
  // Merging related stats
  uint32_t m_num_classes_merged = 0;
  uint32_t m_num_merged_volatile_fields = 0;
  uint32_t m_num_merged_final_fields = 0;
  uint32_t m_num_typed_merger_fields = 0;
  uint32_t m_num_generated_classes = 0;
  uint32_t m_num_ctor_dedupped = 0;
  uint32_t m_num_static_non_virt_dedupped = 0;
  positions::JoinStats m_position_join_stats;
  uint32_t m_num_vmethods_dedupped = 0;
  uint32_t m_num_const_lifted_methods = 0;
  uint32_t m_updated_profile_method = 0;
  // Relaxed init stats
  RelaxedInitExclusions m_relaxed_init_exclusions;
  uint32_t m_relaxed_init_ctors_created = 0;
  uint32_t m_relaxed_init_ctors_reused = 0;
  uint32_t m_relaxed_init_sites_rewritten = 0;

  ModelStats& operator+=(const ModelStats& stats);

  void update_redex_stats(const std::string& prefix, PassManager& mgr) const;
};

} // namespace class_merging
