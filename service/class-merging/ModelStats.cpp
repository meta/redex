/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ModelStats.h"

#include <string>

#include "PassManager.h"
#include "Trace.h"

namespace class_merging {

ModelStats& ModelStats::operator+=(const ModelStats& stats) {
  m_all_types += stats.m_all_types;
  m_non_mergeables += stats.m_non_mergeables;
  m_excluded += stats.m_excluded;
  m_dropped += stats.m_dropped;

  for (const auto& pair : stats.m_interdex_groups) {
    m_interdex_groups[pair.first] += pair.second;
  }

  m_hot_cold_split_groups += stats.m_hot_cold_split_groups;
  m_hot_mergeables += stats.m_hot_mergeables;
  m_cold_mergeables += stats.m_cold_mergeables;
  m_hot_cold_dropped += stats.m_hot_cold_dropped;
  m_default_method_split_groups += stats.m_default_method_split_groups;
  m_default_method_dropped += stats.m_default_method_dropped;

  for (const auto& pair : stats.m_merging_size_counts) {
    m_merging_size_counts[pair.first] += pair.second;
  }

  m_approx_stats += stats.m_approx_stats;

  m_num_classes_merged += stats.m_num_classes_merged;
  m_num_merged_volatile_fields += stats.m_num_merged_volatile_fields;
  m_num_merged_final_fields += stats.m_num_merged_final_fields;
  m_num_typed_merger_fields += stats.m_num_typed_merger_fields;
  m_num_generated_classes += stats.m_num_generated_classes;
  m_num_ctor_dedupped += stats.m_num_ctor_dedupped;
  m_num_static_non_virt_dedupped += stats.m_num_static_non_virt_dedupped;
  m_position_join_stats += stats.m_position_join_stats;
  m_num_vmethods_dedupped += stats.m_num_vmethods_dedupped;
  m_num_const_lifted_methods += stats.m_num_const_lifted_methods;
  m_relaxed_init_exclusions += stats.m_relaxed_init_exclusions;
  m_relaxed_init_ctors_created += stats.m_relaxed_init_ctors_created;
  m_relaxed_init_ctors_reused += stats.m_relaxed_init_ctors_reused;
  m_relaxed_init_sites_rewritten += stats.m_relaxed_init_sites_rewritten;
  m_updated_profile_method += stats.m_updated_profile_method;
  return *this;
}

void ModelStats::update_redex_stats(const std::string& prefix,
                                    PassManager& mgr) const {
  mgr.incr_metric(prefix + "_all_types", m_all_types);
  mgr.incr_metric(prefix + "_non_mergeables", m_non_mergeables);
  mgr.incr_metric(prefix + "_excluded_types", m_excluded);
  mgr.incr_metric(prefix + "_dropped_types", m_dropped);

  for (const auto& pair : m_interdex_groups) {
    auto group_id = pair.first;
    auto group_size = pair.second;
    mgr.incr_metric(prefix + "_interdex_group_" + std::to_string(group_id),
                    group_size);
    TRACE(CLMG, 3, "InterDex Group %s_%u %zu", prefix.c_str(), group_id,
          group_size);
  }

  // Only emitted when hot/cold grouping ran, so disabled models add no keys.
  if (m_hot_mergeables + m_cold_mergeables > 0) {
    mgr.incr_metric(prefix + "_hot_cold_split_groups", m_hot_cold_split_groups);
    mgr.incr_metric(prefix + "_hot_mergeables", m_hot_mergeables);
    mgr.incr_metric(prefix + "_cold_mergeables", m_cold_mergeables);
    mgr.incr_metric(prefix + "_hot_cold_dropped", m_hot_cold_dropped);
  }

  // Only emitted when a split happened, so other models add no keys.
  if (m_default_method_split_groups > 0) {
    mgr.incr_metric(prefix + "_default_method_split_groups",
                    m_default_method_split_groups);
    mgr.incr_metric(prefix + "_default_method_dropped",
                    m_default_method_dropped);
  }

  for (const auto& pair : m_merging_size_counts) {
    auto merging_size = pair.first;
    auto count = pair.second;
    mgr.incr_metric(prefix + "_merging_size_" + std::to_string(merging_size),
                    count);
    TRACE(CLMG, 3, "Merging size %s_%zu %zu", prefix.c_str(), merging_size,
          count);
  }

  m_approx_stats.update_redex_stats(prefix, mgr);

  mgr.incr_metric(prefix + "_merger_class_generated", m_num_generated_classes);
  mgr.incr_metric(prefix + "_class_merged", m_num_classes_merged);
  mgr.incr_metric(prefix + "_typed_merger_fields", m_num_typed_merger_fields);
  mgr.incr_metric(prefix + "_ctor_dedupped", m_num_ctor_dedupped);
  mgr.incr_metric(prefix + "_static_non_virt_dedupped",
                  m_num_static_non_virt_dedupped);
  mgr.incr_metric(prefix + "_" + positions::metrics::kMarkedUnreliable,
                  m_position_join_stats.marked_unreliable);
  mgr.incr_metric(prefix + "_" + positions::metrics::kNotRecorded,
                  m_position_join_stats.not_recorded);
  mgr.incr_metric(
      prefix + "_" + positions::metrics::kMergedWithoutCorrespondence,
      m_position_join_stats.merged_without_correspondence);
  mgr.incr_metric(prefix + "_vmethods_dedupped", m_num_vmethods_dedupped);
  mgr.incr_metric(prefix + "_updated_profile_method", m_updated_profile_method);
  mgr.set_metric(prefix + "_const_lifted_methods", m_num_const_lifted_methods);
  mgr.incr_metric(prefix + "_relaxed_init_excluded_type_tag_not_generated",
                  m_relaxed_init_exclusions.type_tag_not_generated);
  mgr.incr_metric(prefix + "_relaxed_init_excluded_unsupported",
                  m_relaxed_init_exclusions.unsupported);
  mgr.incr_metric(prefix + "_relaxed_init_excluded_inaccessible",
                  m_relaxed_init_exclusions.inaccessible);
  mgr.incr_metric(prefix + "_relaxed_init_excluded_unsafe_refs",
                  m_relaxed_init_exclusions.unsafe_refs);
  mgr.incr_metric(prefix + "_relaxed_init_excluded_ctor_conflict",
                  m_relaxed_init_exclusions.ctor_conflict);
  mgr.incr_metric(prefix + "_relaxed_init_ctors_created",
                  m_relaxed_init_ctors_created);
  mgr.incr_metric(prefix + "_relaxed_init_ctors_reused",
                  m_relaxed_init_ctors_reused);
  mgr.incr_metric(prefix + "_relaxed_init_sites_rewritten",
                  m_relaxed_init_sites_rewritten);
}

} // namespace class_merging
