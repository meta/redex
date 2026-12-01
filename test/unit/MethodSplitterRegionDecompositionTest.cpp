/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold regions around blocks no region may take: what comes out, and what stays
// in the host.
//
// Each test states the shape and what must come out. A failing test shows a
// missing feature only if the fixture is above every size floor and the cost
// model cannot be what refused it; the calibration test in
// `MethodSplitterRegionHelpersTest` establishes both.
//
// Every fixture ends in a long hot continuation, which stays in the host.
// Without it, a suffix split from the cold head would also take the refused
// block's cold code while copying only a short continuation, and would outrank
// the region these tests check. The continuation, twelve times the oversize
// scale, is larger than the cold code the region leaves behind.

#include <gtest/gtest.h>
#include <sstream>
#include <string>
#include <vector>

#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionDecompositionTest : public RedexTest {};

// A linear cold chain whose second block no region may take. The head must
// still come out.
//
// The simplest case: no branching, and one refused block, which comes last. It
// holds the monitor ops of a `synchronized` block, which no region takes.
TEST_F(MethodSplitterRegionDecompositionTest, AdmissiblePrefixIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "prefix")
      // Both edges reach the refused block; the `if` only ends the block.
      << "  (if-eqz v0 :offender)\n"
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  auto prefix = mt::dispositionOfSeedWith(res, "prefix");
  ASSERT_TRUE(prefix.has_value())
      << "the admissible prefix was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(prefix->admitted())
      << "the admissible prefix of a cold chain was not extracted"
      << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  const size_t prefix_in_split =
      mt::countFieldRefsIn(res, "prefix", mt::Where::RegionSplits);
  const size_t offender_in_split =
      mt::countFieldRefsIn(res, "offender", mt::Where::RegionSplits);
  EXPECT_GT(prefix_in_split, 0u)
      << "the split does not contain the prefix" << mt::describeSeeds(res);
  EXPECT_EQ(offender_in_split, 0u)
      << "the inadmissible block was pulled into the split"
      << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "prefix"), 0u)
      << "the prefix is still in the host as well as the split"
      << mt::describeSeeds(res);
}

// Several separate refused blocks, on separate arms of a three-way branch, with
// a clean arm between them. The clean arm must still come out.
TEST_F(MethodSplitterRegionDecompositionTest, SeveralDisjointOffenders) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head")
      << "  (if-eqz v0 :bad1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "mid")
      << "  (if-eqz v0 :clean)\n"
      << "  (goto :bad2)\n"
      << "  (:bad1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "badone")
      << "  (goto :rejoin)\n"
      << "  (:clean)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean") << "  (goto :rejoin)\n"
      << "  (:bad2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << "  (const v2 0)\n"
      << "  (monitor-enter v2)\n"
      << "  (monitor-exit v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "badtwo")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  const size_t clean_in_split =
      mt::countFieldRefsIn(res, "clean", mt::Where::RegionSplits);
  const size_t bad_in_split =
      mt::countFieldRefsIn(res, "badone", mt::Where::RegionSplits) +
      mt::countFieldRefsIn(res, "badtwo", mt::Where::RegionSplits);
  EXPECT_GT(clean_in_split, 0u)
      << "two offenders on separate arms cost the clean arm as well"
      << mt::describeSeeds(res)
      << mt::describePlacement(res,
                               {"head", "mid", "badone", "clean", "badtwo"});
  EXPECT_EQ(bad_in_split, 0u)
      << "an inadmissible arm was pulled into a region split"
      << mt::describeSeeds(res)
      << mt::describePlacement(res,
                               {"head", "mid", "badone", "clean", "badtwo"});
}

// A hot block jumps into a cold chain behind the region's head. The chain is a
// second way into that region, so the region is its head alone.
TEST_F(MethodSplitterRegionDecompositionTest,
       SeedRegionStopsWhereHotCodeEnters) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (if-eqz v0 :seed)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hottwo") << "  (goto :one)\n"
      << "  (:seed)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "seed") << "  (goto :one)\n"
      << "  (:one)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "stepone") << "  (goto :two)\n"
      << "  (:two)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "steptwo")
      << "  (goto :three)\n"
      << "  (:three)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "stepthree")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  // No suffix may take the cold chain.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  const std::vector<std::string> markers{"seed", "stepone", "steptwo",
                                         "stepthree"};
  // The region is its head alone.
  bool saw_seed = false;
  for (auto* split : res.region_splits) {
    if (mt::countFieldRefs(split, "seed") == 0) {
      continue;
    }
    saw_seed = true;
    EXPECT_EQ(mt::countFieldRefs(split, "stepone") +
                  mt::countFieldRefs(split, "steptwo") +
                  mt::countFieldRefs(split, "stepthree"),
              0u)
        << "the seed's region took a block the hot code still enters, or one "
           "behind it"
        << mt::describePlacement(res, markers);
  }
  EXPECT_TRUE(saw_seed) << mt::describeSeeds(res) << mt::describeSelection(res)
                        << mt::describePlacement(res, markers);
}
