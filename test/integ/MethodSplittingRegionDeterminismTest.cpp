/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Determinism test through a `PassManager`: it builds two isomorphic copies of
// the same multi-method fixture under different class-name prefixes and runs
// `MethodSplittingPass` ONCE over both. Each method has two cold regions with
// the same net saving, so the emission tie-break (descending block id) and
// the per-method name counter decide which split gets which name. The test
// checks that the two copies get the same splits, named the same way.
//
// The Java fixture (RegionDeterminism.java) exists only because the test
// framework requires one. The multi-method class under test is synthesized
// in-process, with interleaved (NOT alphabetized) method names.

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include <json/value.h>

#include "ConfigFiles.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "MethodProfiles.h"
#include "MethodSplittingDeterminismTestUtil.h"
#include "MethodSplittingPass.h"
#include "MethodSplittingStats.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "Walkers.h"

namespace mdt = method_splitting_determinism_test;

namespace {

// Region splitting on, with the size thresholds of the unit tests'
// `regionTestConfig()`, so test-sized methods are not gated.
Json::Value small_region_test_config() {
  Json::Value pass;
  pass["enable_region_splitting"] = true;
  pass["min_original_size"] = 1;
  pass["min_original_size_hot_method"] = 1;
  pass["min_original_size_too_large_for_inlining"] = 1;
  pass["min_hot_cold_split_size"] = 4;
  pass["min_region_evicted_code_units"] = 3;
  pass["min_region_remaining_code_units"] = 3;
  pass["min_hot_split_size"] = 4;
  pass["min_cold_split_size"] = 4;
  pass["min_suffix_sub_floor_split_size"] = 4;
  pass["split_block_size"] = 100000;
  pass["max_overhead_ratio"] = 0.5;
  pass["max_hot_overhead_ratio"] = 0.5;
  pass["max_huge_overhead_ratio"] = 0.5;
  pass["max_iteration"] = 1;
  pass["cost_split_method"] = 1;
  Json::Value root;
  root["MethodSplittingPass"] = pass;
  return root;
}

// Every candidate has exactly one recorded outcome, in the metrics of every
// MethodSplittingPass run `mgr` made: per kind, the candidate count equals the
// sum of the outcome counts.
void expect_every_candidate_has_one_fate(const PassManager& mgr) {
  using method_splitting_impl::SplitKind;
  size_t runs = 0;
  for (const auto& info : mgr.get_pass_info()) {
    if (info.pass->name() != "MethodSplittingPass") {
      continue;
    }
    ++runs;
    for (auto kind : {SplitKind::Region, SplitKind::Suffix}) {
      const std::string prefix =
          kind == SplitKind::Region ? "region_" : "suffix_";
      int64_t fates = 0;
      for (const auto& [fate, name] :
           method_splitting_impl::kCandidateFateNames) {
        if (method_splitting_impl::can_reach(kind, fate)) {
          fates += info.metrics.at(prefix + std::string(name));
        }
      }
      EXPECT_EQ(fates, info.metrics.at(prefix + "candidates")) << prefix;
    }
  }
  EXPECT_GT(runs, 0u);
}

} // namespace

class MethodSplittingRegionDeterminismTest : public RedexIntegrationTest {
 protected:
  // The region splits of the class whose name starts with `class_prefix`.
  // `$region` is the discriminator `get_split_method_name` gives region
  // splits; matching on the kind alone would also collect suffix splits.
  std::vector<DexMethod*> region_splits_of(std::string_view class_prefix) {
    std::vector<DexMethod*> out;
    auto scope = build_class_scope(stores);
    walk::methods(scope, [&](DexMethod* m) {
      if (m->get_class()->str().starts_with(class_prefix) &&
          m->str().find("$region") != std::string::npos) {
        out.push_back(m);
      }
    });
    return out;
  }
};

TEST_F(MethodSplittingRegionDeterminismTest,
       RegionSplitSuffixesAreDeterministic) {
  auto* first = mdt::build_multi_method_class("LDetIntegFirst");
  auto* second = mdt::build_multi_method_class("LDetIntegSecond");
  stores.front().get_dexen().back().push_back(first);
  stores.front().get_dexen().back().push_back(second);

  std::vector<Pass*> passes = {new MethodSplittingPass()};
  run_passes(
      passes, /* pg_config */ nullptr,
      /* json_conf */ small_region_test_config(),
      /* conf_fn */
      [&](ConfigFiles& conf) {
        // Mark every synthetic host method baseline-profile-compiled, through
        // the threshold-free "manual_hot" interaction, so the net cost model
        // credits the compiled code a split saves. A region on an uncompiled
        // host is refused at scoring (`scoring_host_uncompiled`) and never
        // splits.
        UnorderedMap<const DexMethodRef*, method_profiles::Stats> hot;
        for (auto* cls : {first, second}) {
          for (auto* m : cls->get_dmethods()) {
            hot.emplace(m, method_profiles::Stats{});
          }
        }
        conf.get_method_profiles() =
            method_profiles::MethodProfiles::initialize("manual_hot",
                                                        std::move(hot));
      },
      /* mgr_fn */ [](PassManager&) {});
  expect_every_candidate_has_one_fate(*pass_manager);

  const auto fs = region_splits_of("LDetIntegFirst");
  const auto ss = region_splits_of("LDetIntegSecond");
  // Three hosts split both arms; the arms of the fourth do not pay.
  ASSERT_EQ(fs.size(), 6u);
  std::string why;
  EXPECT_TRUE(mdt::arms_named_by_descending_id(fs, &why)) << why;
  EXPECT_TRUE(mdt::arms_named_by_descending_id(ss, &why)) << why;
  EXPECT_EQ(mdt::split_signatures(fs), mdt::split_signatures(ss));
}
