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

// The refused block is on one arm of a cold diamond. The head and the other arm
// must still come out.
//
// The refused arm also enters the join, a second way in, so the join stays in
// the host with the refused arm; the head and the clean arm move out.
TEST_F(MethodSplitterRegionDecompositionTest,
       OffenderOnOneArmLosesThatArmAndTheJoin) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      // Cold head: branches to the two arms, so the post-dominator of the head
      // is the join, which lies past the refused arm.
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head")
      << "  (if-eqz v0 :offender)\n"
      // Clean arm.
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean")
      << "  (goto :join)\n"
      // Refused arm: monitor ops, which no region takes.
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender")
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto head = mt::dispositionOfSeedWith(res, "head");
  ASSERT_TRUE(head.has_value())
      << "the cold head was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(head->admitted())
      << "a cold diamond with one bad arm was refused whole instead of "
         "shrinking to its head and clean arm"
      << mt::describeSeeds(res);

  // One split, so the counts below are all about the same split.
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  const size_t offender_in_split =
      mt::countFieldRefsIn(res, "offender", mt::Where::RegionSplits);
  EXPECT_GT(mt::countFieldRefsIn(res, "head", mt::Where::RegionSplits), 0u)
      << "the head is not in a region split" << mt::describeSeeds(res);
  EXPECT_GT(mt::countFieldRefsIn(res, "clean", mt::Where::RegionSplits), 0u)
      << "the clean arm was lost with the offending one"
      << mt::describeSeeds(res);
  // The join is entered from the refused arm, so the shrink drops it.
  EXPECT_EQ(mt::countFieldRefsIn(res, "tail", mt::Where::RegionSplits), 0u)
      << "the join, a second way in through the offender, was split"
      << mt::describeSeeds(res);
  EXPECT_EQ(offender_in_split, 0u)
      << "the inadmissible arm was pulled into the split"
      << mt::describeSeeds(res);
  const std::vector<std::string> markers{"head", "clean", "offender", "tail"};
  for (const char* moved : {"head", "clean"}) {
    EXPECT_EQ(mt::countFieldRefs(res.main_method, moved), 0u)
        << moved << " stayed in the host"
        << mt::describePlacement(res, markers);
  }
  for (const char* kept : {"offender", "tail"}) {
    EXPECT_GT(mt::countFieldRefs(res.main_method, kept), 0u)
        << kept << " left the host" << mt::describePlacement(res, markers);
  }

  // Without `region_multiple_exits`, only the search for a region that
  // continues at one place runs, and it refuses the head whole.
  auto single_only = mt::runSplitter(
      "(I)V", oss.str(), mt::without({"region_multiple_exits"}));
  EXPECT_EQ(single_only.region_splits.size(), 0u)
      << mt::describeSeeds(single_only);
}

// Dropping a block from a region also drops the blocks only it reached.
//
// `mid` has two predecessors, the cold head and the refused block, so the
// shrink drops `mid` for having a way in from outside the region. `tail`'s only
// predecessor was `mid`, so nothing reaches it any more and it must leave too.
// No separate reachability rule does that: once `mid` is gone, `tail`'s
// predecessor is outside the region, so the shrink drops `tail` for the same
// reason. This test checks that outcome: stranded blocks leave.
//
// `tail` comes first in the method, so it is checked before `mid` leaves and
// passes; only the recheck after `mid`'s eviction drops it. With at most two
// exits, the region left over, the head alone, must leave to `mid` and to the
// refused block only: an exit kept from before the shrink (`rejoin`, reached
// only through `tail`) would make three.
TEST_F(MethodSplitterRegionDecompositionTest,
       EvictionTakesTheBlocksStrandedBehindIt) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (if-nez v0 :head)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits)
      << "  (return-void)\n"
      // `tail`: reachable only through `mid`.
      << "  (:tail)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail")
      << "  (goto :rejoin)\n"
      // Cold head: the region's first block and its entry.
      << "  (:head)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head")
      << "  (if-eqz v0 :offender)\n"
      // `mid`: reached from the head by fallthrough and from the refused block.
      << "  (:mid)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "mid")
      << "  (goto :tail)\n"
      // Refused: monitor ops, which no region takes.
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender") << "  (goto :mid)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  cfg.max_region_exits = 2;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  const std::vector<std::string> markers{"head", "mid", "tail", "offender"};
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_GT(mt::countFieldRefsIn(res, "head", mt::Where::RegionSplits), 0u)
      << mt::describePlacement(res, markers);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "head"), 0u)
      << mt::describePlacement(res, markers);
  for (const char* kept : {"mid", "tail", "offender"}) {
    EXPECT_EQ(mt::countFieldRefsIn(res, kept, mt::Where::RegionSplits), 0u)
        << kept << " was split" << mt::describePlacement(res, markers);
    EXPECT_GT(mt::countFieldRefs(res.main_method, kept), 0u)
        << kept << " left the host" << mt::describePlacement(res, markers);
  }
}

// A cold loop that the refused block also enters leaves the region whole: a
// loop is never cut in half, and the head and the clean arm still move out.
// Without that second way in, the same loop moves out with them.
TEST_F(MethodSplitterRegionDecompositionTest, EvictionDropsALoopWhole) {
  auto build = [](bool offender_enters_loop) {
    std::ostringstream oss;
    oss << "(\n"
        << "  (load-param v0)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
        << "  (const v2 1)\n"
        << "  (if-eqz v0 :rejoin)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "head")
        << "  (if-eqz v0 :offender)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "clean")
        << "  (goto :loophead)\n"
        // Refused: monitor ops, which no region takes.
        << "  (:offender)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
        << "  (const v3 0)\n"
        << "  (monitor-enter v3)\n"
        << "  (monitor-exit v3)\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "offender") << "  (goto "
        << (offender_enters_loop ? ":loophead" : ":rejoin")
        << ")\n"
        // A two-block cold loop, entered only at `loophead`.
        << "  (:loophead)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "loophead")
        << "  (:loopbody)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "loopbody")
        << "  (sub-int v1 v1 v2)\n"
        << "  (if-nez v1 :loophead)\n"
        << "  (:rejoin)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
        << "  " << mt::nonMergeableRejoin() << "\n"
        << mt::hotContinuation(12 * mt::kOversizeCodeUnits)
        << "  (return-void)\n"
        << ")\n";
    return oss.str();
  };
  const std::vector<std::string> markers{"head", "clean", "offender",
                                         "loophead", "loopbody"};
  auto whole = mt::runSplitter("(I)V", build(false), mt::regionTestConfig());
  ASSERT_EQ(whole.region_splits.size(), 1u)
      << mt::describeSeeds(whole) << mt::describeSelection(whole);
  EXPECT_GT(mt::countFieldRefsIn(whole, "loophead", mt::Where::RegionSplits),
            0u)
      << mt::describePlacement(whole, markers);
  EXPECT_GT(mt::countFieldRefsIn(whole, "loopbody", mt::Where::RegionSplits),
            0u)
      << mt::describePlacement(whole, markers);

  auto res = mt::runSplitter("(I)V", build(true), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  for (const char* moved : {"head", "clean"}) {
    EXPECT_GT(mt::countFieldRefsIn(res, moved, mt::Where::RegionSplits), 0u)
        << moved << " was not split" << mt::describePlacement(res, markers);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, moved), 0u)
        << moved << " stayed in the host"
        << mt::describePlacement(res, markers);
  }
  for (const char* kept : {"offender", "loophead", "loopbody"}) {
    EXPECT_EQ(mt::countFieldRefsIn(res, kept, mt::Where::RegionSplits), 0u)
        << kept << " was split" << mt::describePlacement(res, markers);
    EXPECT_GT(mt::countFieldRefs(res.main_method, kept), 0u)
        << kept << " left the host" << mt::describePlacement(res, markers);
  }
}

// The shrink can turn a block the region would have held into one it leaves
// to. A value the region defines and that block reads is then live at an exit,
// and a region with several exits returns only which exit it took, so the
// region is still refused.
//
// `clean` writes `v2`, which the join reads. The refused arm writes `v2` too,
// and nothing after the join reads it, so before the shrink `v2` was live at
// no exit; after it, the join is an exit and `v2` is live there.
TEST_F(MethodSplitterRegionDecompositionTest,
       ShrunkRegionRefusesAValueLiveAtTheDroppedJoin) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head")
      << "  (if-eqz v0 :offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean")
      << "  (add-int v2 v0 v0)\n"
      << "  (goto :join)\n"
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << "  (const v2 9)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender")
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << "  (sput v2 \"LFoo;.read_at_join:I\")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(res.stats.region_multi_exit_refused_live_out, 1u)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.region_splits.size(), 0u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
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
