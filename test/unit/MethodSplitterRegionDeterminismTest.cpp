/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Determinism test for region splitting. Each method of the fixture has two
// cold regions with the same net saving, so two safeguards decide the result:
//
//   1. A dex's emission order breaks ties between equal ranks by descending
//      block id, never by pointer or hash order.
//   2. The number that ends a split's name comes from a counter kept per host
//      class and method name, which the splits of other methods do not
//      advance.
//
// The fixture's method names are deliberately out of alphabetical order; they
// live in MethodSplittingDeterminismTestUtil.h. DO NOT alphabetize them.
//
// It compares the split structure of two runs in one process; it does not
// check byte identity across processes.

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "DexClass.h"
#include "DexStore.h"
#include "MethodSplitter.h"
#include "MethodSplitterTestFixture.h"
#include "MethodSplittingDeterminismTestUtil.h"
#include "MethodSplittingTestUtil.h"
#include "RedexTest.h"

namespace mt = method_splitting_test;
namespace mdt = method_splitting_determinism_test;

class MethodSplitterRegionDeterminismTest : public RedexTest {};

namespace {

mt::SplitResult run_with_class(std::string_view class_prefix) {
  auto* cls = mdt::build_multi_method_class(class_prefix);
  DexStoresVector stores;
  stores.emplace_back("test_store");
  stores.front().get_dexen().push_back({cls});
  // Mark every host method as baseline-profile-compiled, so the net cost model
  // credits the compiled code a split saves. On an uncompiled host every
  // region is refused as `Scoring_HostUncompiled` before evaluation.
  InsertOnlyConcurrentSet<const DexMethod*> hot_methods;
  for (auto* m : cls->get_dmethods()) {
    hot_methods.insert(m);
  }
  method_splitting_impl::Stats stats;
  method_splitting_impl::EvaluationLog evaluations;
  stats.evaluations = &evaluations;
  auto env = mt::split_environment(stores, /* normal_primary_dex */ false);
  method_splitting_impl::split_methods_in_stores(
      stores, env, mt::regionTestConfig(), &stats, /* name_infix */ "",
      &hot_methods);
  mt::SplitResult res;
  for (const auto& [out, kind] : stats.added_methods) {
    if (kind == method_splitting_impl::SplitKind::Region) {
      res.region_splits.push_back(out);
    } else {
      res.suffix_splits.push_back(out);
    }
  }
  res.stats = stats.snapshot();
  mt::expectEveryCandidateHasOneFate(stats.snapshot(), evaluations.records(),
                                     /* one_host */ false);
  return res;
}

} // namespace

TEST_F(MethodSplitterRegionDeterminismTest,
       RegionSplitStructureIsDeterministic) {
  auto first = run_with_class("LDetFirst");
  auto second = run_with_class("LDetSecond");
  // Three hosts split both arms; the arms of the fourth do not pay.
  ASSERT_EQ(first.region_splits.size(), 6u) << mt::splitSignature(first);
  std::string why;
  EXPECT_TRUE(mdt::arms_named_by_descending_id(first.region_splits, &why))
      << why;
  // The full structure, not just the names: two runs that split the same
  // shapes in different PLACES differ here even when their split names match.
  EXPECT_EQ(mdt::split_signatures(first.region_splits),
            mdt::split_signatures(second.region_splits));
}
