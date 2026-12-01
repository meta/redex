/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold loops.
//
// The reduced CFG collapses each loop (strongly connected component) into one
// node, so a cold loop is one node holding several cfg blocks. Without
// `region_cyclic` a region may take only single-block nodes, so every cold loop
// of two or more blocks is refused. These tests are for `region_cyclic`, which
// lets a region take a cold loop whole.
//
// Each case states the shape and what must come out. A failing case shows a
// missing feature only if the fixture is above every size floor and the cost
// model cannot be what refused it; the calibration test in
// `MethodSplitterRegionHelpersTest` establishes both.

#include <gtest/gtest.h>

#include <algorithm>
#include <limits>
#include <sstream>
#include <string>
#include <string_view>
#include <tuple>

#include "IRTypeChecker.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "RegionGrowth.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionLoopTest : public RedexTest {};

// A cold self-loop: one block that branches back to itself.
//
// The simplest cyclic shape: a single cold block whose successor is itself,
// entered from hot code and leaving to hot code. Everything else about it is a
// shape the splitter already handles; the only new thing is the back edge.
//
// A self-loop is an SCC of one cfg block, so its reduced node holds one block
// and it splits even without `region_cyclic`. The two-block case
// (`TwoBlockColdLoopIsSplit`) is the first one that needs it.
TEST_F(MethodSplitterRegionLoopTest, ColdSelfLoopIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      // The trip counter is defined on the hot side, so the loop body reads an
      // argument rather than a register it defines itself.
      << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "cold", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  auto cold = mt::dispositionOfSeedWith(res, "cold");
  ASSERT_TRUE(cold.has_value())
      << "the cold loop was never even considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(cold->admitted())
      << "a cold self-loop is not extracted. A self-loop is an SCC of one cfg "
         "block, so it is a node of one block, and nothing about loops of "
         "several blocks can be what turned it down."
      << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  const size_t cold_in_split =
      mt::countFieldRefsIn(res, "cold", mt::Where::RegionSplits);
  EXPECT_GT(cold_in_split, 0u)
      << "a region was split out, but it does not contain the loop body"
      << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "cold"), 0u)
      << "the loop body is still in the host as well as the split";
}

// A two-block cold loop: the smallest loop the reduced graph collapses into
// one node.
//
// Identical to `ColdSelfLoopIsSplit` in every respect that matters to the cost
// model, and one block bigger. Two blocks in a cycle form an SCC that the
// reduced graph collapses into a single node containing both, and without
// `region_cyclic` admission requires a node holding exactly one cfg block.
namespace {

std::string twoBlockColdLoopCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (if-eqz v0 :second)\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionLoopTest, TwoBlockColdLoopIsSplit) {
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", twoBlockColdLoopCfg(), cfg);

  auto cold = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(cold.has_value())
      << "the cold loop head was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(cold->admitted())
      << "a two-block cold loop was not extracted although every block in it "
         "may move."
      << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  const size_t in_split =
      mt::countFieldRefsIn(res, "colda", mt::Where::RegionSplits) +
      mt::countFieldRefsIn(res, "coldb", mt::Where::RegionSplits);
  EXPECT_GT(in_split, 0u) << "the split does not contain the loop body"
                          << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "coldb"), 0u)
      << "the whole loop must leave the host, not just its head"
      << mt::describeSeeds(res);
}

// Without `region_cyclic` the same loop is refused as a cycle, recorded at its
// lowest block, as before loops could be regions.
TEST_F(MethodSplitterRegionLoopTest, TwoBlockColdLoopIsRefusedWithoutCyclic) {
  auto res = mt::runSplitter("(I)V", twoBlockColdLoopCfg(),
                             mt::without({"region_cyclic"}));
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSeeds(res);
  auto cold = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(cold.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(cold->refused, msi::CandidateFate::Discovery_Cycle)
      << mt::describeSeeds(res);
  EXPECT_EQ(cold->reason, msi::BlockRefusal::Cycle) << mt::describeSeeds(res);
}

namespace {

// `twoBlockColdLoopCfg` with a second block that no region may take: it holds
// the monitor ops of a `synchronized` block. With `cold_entry`, a cold block
// runs first and enters the loop, so growth reaches the loop instead of the
// loop being the head.
std::string coldLoopWithRefusedBlockCfg(bool cold_entry) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n";
  if (cold_entry) {
    oss << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "pre", "v0")
        << "  (goto :loop)\n";
  }
  oss << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (if-eqz v0 :second)\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v4 0)\n"
      << "  (monitor-enter v4)\n"
      << "  (monitor-exit v4)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

} // namespace

// A loop moves only if every block in it may move. Its first block may, so a
// check of the first block alone would admit the loop.
TEST_F(MethodSplitterRegionLoopTest, LoopWithARefusedBlockIsRefusedAsASeed) {
  // With `region_hot_loop_interior`, a loop with a block no region may take is
  // not taken whole, and each of its other blocks can be a head. The rule under
  // test is the one for a loop taken whole.
  auto res = mt::runSplitter("(I)V", coldLoopWithRefusedBlockCfg(false),
                             mt::without({"region_hot_loop_interior"}));
  auto cold = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(cold.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(cold->refused, msi::CandidateFate::Discovery_Monitor)
      << mt::describeSeeds(res);
  EXPECT_EQ(cold->reason, msi::BlockRefusal::Monitor) << mt::describeSeeds(res);
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSeeds(res);
}

// The same loop reached by growth from a cold block before it. The region takes
// the cold block and ends at the loop, which stays in the host.
TEST_F(MethodSplitterRegionLoopTest, LoopWithARefusedBlockStopsGrowth) {
  // Raise the split size floors so that no suffix can take the cold block with
  // everything after it; such a suffix would outrank the region.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", coldLoopWithRefusedBlockCfg(true), cfg);
  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  EXPECT_GT(mt::countFieldRefsIn(res, "pre", mt::Where::RegionSplits), 0u)
      << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "pre"), 0u)
      << mt::describeSeeds(res);
  for (const char* marker : {"colda", "coldb"}) {
    EXPECT_EQ(mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits), 0u)
        << marker << " moved with a block no region may take"
        << mt::describeSeeds(res);
  }
}

// A cold loop that the hot entry enters at both of its blocks has no single
// block a call block could replace, so a region with that loop as its head is
// refused as irreducible.
TEST_F(MethodSplitterRegionLoopTest, IrreducibleColdSeedIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :second)\n"
      << "  (:first)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-eqz v1 :rejoin)\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :first)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSeeds(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_IrreducibleCycle],
      1u)
      << mt::describeSeeds(res);
  // Without `region_cyclic` it is refused as any loop is: as a cycle.
  auto off = mt::runSplitter("(I)V", oss.str(), mt::without({"region_cyclic"}));
  EXPECT_EQ(off.region_splits.size(), 0u) << mt::describeSeeds(off);
  EXPECT_EQ(off.stats.region_fates[msi::CandidateFate::Discovery_Cycle], 1u)
      << mt::describeSeeds(off);
  EXPECT_EQ(
      off.stats.region_fates[msi::CandidateFate::Discovery_IrreducibleCycle],
      0u)
      << mt::describeSeeds(off);
}

// Nested cold loops. The whole nest must come out.
//
// An inner loop and its outer loop are mutually reachable, so the SCC
// computation puts every block of the nest in one reduced node. Since a region
// takes a node whole, a nest is no harder than a single loop: it is one node,
// only larger. This case checks that.
TEST_F(MethodSplitterRegionLoopTest, NestedColdLoopsAreSplitWhole) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 2)\n"
      << "  (const v2 1)\n"
      << "  (const v3 2)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:outer)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "outerhead", "v0")
      << "  (if-eqz v0 :inner)\n"
      << "  (:inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innerbody", "v0")
      << "  (sub-int v3 v3 v2)\n"
      << "  (if-nez v3 :inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "outertail", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :outer)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto head = mt::dispositionOfSeedWith(res, "outerhead");
  ASSERT_TRUE(head.has_value())
      << "the loop nest was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(head->admitted())
      << "a nested cold loop is not extracted" << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  for (const char* marker : {"outerhead", "innerbody", "outertail"}) {
    const size_t in_split =
        mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
    EXPECT_GT(in_split, 0u)
        << "the split is missing '" << marker << "' -- a nest must travel whole"
        << mt::describeSeeds(res);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u)
        << "'" << marker << "' is still in the host" << mt::describeSeeds(res);
  }
}

namespace {

size_t countInRegionSplits(const mt::SplitResult& res,
                           std::string_view marker) {
  return mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
}

size_t countAcrossAllMethods(const mt::SplitResult& res,
                             std::string_view marker) {
  size_t count = mt::countFieldRefs(res.main_method, marker);
  for (auto* split : res.region_splits) {
    count += mt::countFieldRefs(split, marker);
  }
  for (auto* split : res.suffix_splits) {
    count += mt::countFieldRefs(split, marker);
  }
  return count;
}

std::string oneRealExitLoopCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop_head)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, "one_head") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, "one_latch") << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop_head)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sputChain(4, "one_exit") << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

std::string twoRealExitLoopCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      // Hot paths that bypass the loop into each exit, which the rest of the
      // method follows.
      << "  (if-ltz v0 :exit_a)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  (if-gtz v0 :exit_b)\n"
      << "  (goto :loop_head)\n"
      << "  (:loop_head)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, "two_head") << "  (if-eqz v0 :exit_a)\n"
      << "  (:loop_latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, "two_latch") << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop_head)\n"
      << "  (:exit_b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sputChain(4, "two_exit_b")
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n"
      << "  (:exit_a)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sputChain(4, "two_exit_a")
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

std::string boundaryCrossesLoopCfg(bool two_live_outs) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v3 3)\n"
      << "  (const v4 1)\n";
  if (two_live_outs) {
    oss << "  (const v5 0)\n"
        << "  (const v6 0)\n";
  }
  oss << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, two_live_outs ? "fit_seed" : "cross_seed")
      << "  (goto :loop_head)\n"
      << "  (:loop_head)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, two_live_outs ? "fit_head" : "cross_head");
  if (two_live_outs) {
    oss << "  (add-int v5 v0 v0)\n";
  }
  oss << "  (goto :loop_latch)\n"
      << "  (:loop_latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(24, two_live_outs ? "fit_latch" : "cross_latch");
  if (two_live_outs) {
    oss << "  (add-int v6 v0 v0)\n";
  }
  oss << "  (sub-int v3 v3 v4)\n"
      << "  (if-nez v3 :loop_head)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n";
  if (two_live_outs) {
    oss << "  (add-int v0 v5 v6)\n";
  }
  // The rest of the method. It costs as much as the loop's cold code at the OAT
  // weight; a suffix from the region's head copies it, and a region that stops
  // before the loop does not.
  oss << mt::sputChain(4, two_live_outs ? "fit_exit" : "cross_exit")
      << mt::hotContinuation(2 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

} // namespace

// A cold loop whose head and latch both leave to the same hot block. With one
// place to continue, the region is emitted as a split that returns nothing.
TEST_F(MethodSplitterRegionLoopTest,
       CyclicAndMultiExit_OneRealExitFallsThroughToSingleExit) {
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oneRealExitLoopCfg(), cfg, "LOneRealExit");
  auto repeat =
      mt::runSplitter("(I)V", oneRealExitLoopCfg(), cfg, "LOneRealExitRepeat");

  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::splitSignature(res), mt::splitSignature(repeat));
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_void())
      << "one real exit must fall through to single-exit emission";
  EXPECT_EQ(countInRegionSplits(res, "one_head"), 24u);
  EXPECT_EQ(countInRegionSplits(res, "one_latch"), 24u)
      << "the SCC latch must travel with its head into the single-exit region";
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "one_head"), 0u);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "one_latch"), 0u);
  EXPECT_EQ(countInRegionSplits(res, "one_exit"), 0u);
  EXPECT_EQ(countAcrossAllMethods(res, "one_exit"), 4u)
      << "the one real continuation must stay outside the region split";
}

// A cold loop whose head leaves to one hot block and whose latch leaves to
// another. The split takes the whole loop and returns where the host
// continues.
TEST_F(MethodSplitterRegionLoopTest,
       CyclicAndMultiExit_TwoRealExitsContainWholeScc) {
  auto cfg = mt::regionTestConfig();
  auto first =
      mt::runSplitter("(I)V", twoRealExitLoopCfg(), cfg, "LTwoRealExitA");
  auto second =
      mt::runSplitter("(I)V", twoRealExitLoopCfg(), cfg, "LTwoRealExitB");

  ASSERT_EQ(first.region_splits.size(), 1u) << mt::describeSeeds(first);
  EXPECT_EQ(first.region_splits.front()->get_proto()->get_rtype(), type::_int())
      << "two real exits must use selector-return emission";
  EXPECT_EQ(mt::splitSignature(first), mt::splitSignature(second));
  EXPECT_EQ(countInRegionSplits(first, "two_head"), 24u);
  EXPECT_EQ(countInRegionSplits(first, "two_latch"), 24u)
      << "the SCC must be all-in, never an internal exit";
  EXPECT_EQ(mt::countFieldRefs(first.main_method, "two_head"), 0u);
  EXPECT_EQ(mt::countFieldRefs(first.main_method, "two_latch"), 0u);
  for (const char* exit : {"two_exit_a", "two_exit_b"}) {
    EXPECT_EQ(countInRegionSplits(first, exit), 0u)
        << exit << " must be an external exit";
    EXPECT_EQ(countAcrossAllMethods(first, exit), 4u);
  }
}

// A cold block followed by a cold loop. The region's end moves past the loop,
// which the region takes whole.
TEST_F(MethodSplitterRegionLoopTest,
       CyclicAndFarthestBoundary_CrossesWholeScc) {
  auto cfg = mt::regionTestConfig();
  auto first = mt::runSplitter("(I)V", boundaryCrossesLoopCfg(false), cfg,
                               "LCrossWholeA");
  auto second = mt::runSplitter("(I)V", boundaryCrossesLoopCfg(false), cfg,
                                "LCrossWholeB");

  ASSERT_EQ(first.region_splits.size(), 1u) << mt::describeSeeds(first);
  EXPECT_EQ(mt::splitSignature(first), mt::splitSignature(second));
  for (const char* marker : {"cross_seed", "cross_head", "cross_latch"}) {
    EXPECT_EQ(countInRegionSplits(first, marker), 24u)
        << marker << " was not absorbed with the whole SCC";
    EXPECT_EQ(mt::countFieldRefs(first.main_method, marker), 0u);
  }
  EXPECT_EQ(countInRegionSplits(first, "cross_exit"), 0u);
  EXPECT_EQ(countAcrossAllMethods(first, "cross_exit"), 4u);
}

// The same shape, but past the loop two values it writes are live, more than
// this configuration lets a split return. The region ends before the loop.
TEST_F(MethodSplitterRegionLoopTest,
       CyclicAndFarthestFitting_NeverChoosesInsideScc) {
  auto cfg = mt::without(mt::kMultiOutputTiers);
  auto first = mt::runSplitter("(I)V", boundaryCrossesLoopCfg(true), cfg,
                               "LFarthestFittingWholeA");
  auto second = mt::runSplitter("(I)V", boundaryCrossesLoopCfg(true), cfg,
                                "LFarthestFittingWholeB");

  ASSERT_EQ(first.region_splits.size(), 1u) << mt::describeSeeds(first);
  EXPECT_EQ(mt::splitSignature(first), mt::splitSignature(second));
  // Past the loop both loop values are live, so the region's end moves back to
  // the end before it: the immediate post-dominator of the region's first
  // block.
  EXPECT_EQ(countInRegionSplits(first, "fit_head"), 0u)
      << "the boundary did not retreat to the one before the SCC";
  EXPECT_EQ(countInRegionSplits(first, "fit_seed"), 24u);
  EXPECT_EQ(mt::countFieldRefs(first.main_method, "fit_seed"), 0u);
  const auto head_in = countInRegionSplits(first, "fit_head");
  const auto latch_in = countInRegionSplits(first, "fit_latch");
  EXPECT_EQ(head_in, latch_in) << "the farthest-fitting boundary must include "
                                  "either all or none of the SCC";
  EXPECT_EQ(countAcrossAllMethods(first, "fit_head"), 24u);
  EXPECT_EQ(countAcrossAllMethods(first, "fit_latch"), 24u);
  EXPECT_EQ(countInRegionSplits(first, "fit_exit"), 0u);
}

// A cold loop with one block no region may take. The cold code before it must
// still come out.
//
// No region takes the loop: taking it whole would take the offending block, and
// taking the rest alone would leave the back edge as a second way in. This case
// asks what happens to the cold code leading into the loop, which has nothing
// to do with the offending block.
TEST_F(MethodSplitterRegionLoopTest, ColdPrefixSurvivesAnInadmissibleLoop) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      // Cold prefix ahead of the loop, which a region may take.
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "prefix", "v0")
      << "  (goto :loop)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (monitor-enter v3)\n"
      << "  (monitor-exit v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "loopa", "v0")
      // Both edges of this `if` target `:loopb`; it is here only to end the
      // block, so the loop body is two blocks rather than one. It is not a
      // two-way branch inside the loop, and the case does not need one: what
      // matters is that the loop holds the monitor ops.
      << "  (if-eqz v0 :loopb)\n"
      << "  (:loopb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "loopb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin()
      << "\n"
      // The rest of the method: without it a suffix from the prefix takes the
      // loop's cold code too and outranks the region.
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto prefix = mt::dispositionOfSeedWith(res, "prefix");
  ASSERT_TRUE(prefix.has_value())
      << "the cold prefix was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(prefix->admitted())
      << "an unsplittable block inside the loop cost the admissible cold code "
         "leading up to it. The loop is correctly refused -- the cycle cannot "
         "be cut -- but the prefix is a separate question."
      << mt::describeSeeds(res)
      << mt::describePlacement(res, {"prefix", "loopa", "loopb"});

  const size_t prefix_in_split =
      mt::countFieldRefsIn(res, "prefix", mt::Where::RegionSplits);
  const size_t loop_in_split =
      mt::countFieldRefsIn(res, "loopa", mt::Where::RegionSplits);
  EXPECT_GT(prefix_in_split, 0u)
      << "the prefix is not in any region split"
      << mt::describePlacement(res, {"prefix", "loopa", "loopb"});
  EXPECT_EQ(loop_in_split, 0u)
      << "the inadmissible loop was pulled into a region split. Its member "
         "holds monitor ops; the cycle must stay behind."
      << mt::describePlacement(res, {"prefix", "loopa", "loopb"});
}

// A cold body inside a hot loop.
//
// The loop runs often, so it is hot; one branch inside it, such as error
// handling on a hot path, is cold and almost never taken. The cold body is a
// region like any other, but it sits inside a loop, and the reduced graph ORs
// hotness over a loop's blocks. The whole loop, cold branch included, is one
// hot node, so without `region_hot_loop_interior` nothing inside it looks cold.
// With it, each block of a hot node is looked at on its own, and the cold arm
// can be a head.
TEST_F(MethodSplitterRegionLoopTest, ColdBodyInsideHotLoopIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotbody")
      << "  (if-eqz v0 :latch)\n"
      // The cold branch inside the hot loop.
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldarm", "v0")
      << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotlatch")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  // The hot suffix floor is raised to keep this case about one feature, not to
  // make it pass. A loop is a tail, so the whole loop, hot blocks included, is
  // a suffix candidate, and in selection it outranks the region for the cold
  // arm. That is a real interaction and worth its own case; here it would keep
  // the assertion from ever reaching the option under test. Only the hot floor
  // is raised, because the winning candidate was a `$hot` suffix.
  cfg.min_hot_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto arm = mt::dispositionOfSeedWith(res, "coldarm");
  ASSERT_TRUE(arm.has_value())
      << "the cold arm inside the hot loop was never even considered as a "
         "seed. Hotness is OR-ed over an SCC's members, so the whole loop is "
         "one hot node and nothing inside it is visible as cold."
      << mt::describeSeeds(res);
  EXPECT_TRUE(arm->admitted())
      << mt::describeSeeds(res)
      << mt::describePlacement(res, {"coldarm", "hotbody", "hotlatch"});

  const size_t cold_in_split =
      mt::countFieldRefsIn(res, "coldarm", mt::Where::RegionSplits);
  const size_t hot_in_split =
      mt::countFieldRefsIn(res, "hotbody", mt::Where::RegionSplits) +
      mt::countFieldRefsIn(res, "hotlatch", mt::Where::RegionSplits);
  EXPECT_GT(cold_in_split, 0u)
      << "the cold arm is not in any region split" << mt::describeSelection(res)
      << mt::describePlacement(res, {"coldarm", "hotbody", "hotlatch"});
  EXPECT_EQ(hot_in_split, 0u)
      << "hot loop code was pulled into the split along with the cold arm"
      << mt::describePlacement(res, {"coldarm", "hotbody", "hotlatch"});
}

// A retry loop whose only way out is the fall-through of a call inside a `try`.
// The handler loops back to the call, so every path from the loop head leaves
// through the block holding the call's `move-result`, and that block is the
// loop's immediate post-dominator. It cannot be the continuation: moving the
// loop moves the call into the split, so the call block would jump to a
// `move-result` that no longer follows its call. The region is refused instead,
// and the host still type-checks.
TEST_F(MethodSplitterRegionLoopTest, RetryLoopDoesNotRejoinAtMoveResult) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :retry)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kHotWeights << ")\n"
      << "  (return v0)\n"
      << "  (:retry)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "retry", "v0")
      << "  (.try_start t)\n"
      << "  (invoke-static (v0) \"LFoo;.callee:(I)I\")\n"
      << "  (.try_end t)\n"
      << "  (move-result v3)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.res:I\")\n"
      << "  (return v3)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
      << "  (goto :retry)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)I", oss.str(), cfg);

  auto retry = mt::dispositionOfSeedWith(res, "retry");
  ASSERT_TRUE(retry.has_value())
      << "the retry loop was never considered as a seed"
      << mt::describeSeeds(res);
  // Checked before the host is type-checked: a host whose `move-result` has
  // lost its call trips an assertion inside `IRTypeChecker`.
  ASSERT_EQ(retry->refused, msi::CandidateFate::Discovery_NoRejoin)
      << mt::describeSeeds(res);
  ASSERT_EQ(res.region_splits.size(), 0u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// A cold prelude in front of a retry loop around a call in a `try`. The prelude
// continues at the loop head. The farthest end would cross the whole loop to
// the next post-dominator, the block holding the call's `move-result`, but it
// must stop before that block: a region ending there would take the call into
// the split. So the prelude splits on its own, continuing at the loop head, and
// nothing of the loop leaves the host.
TEST_F(MethodSplitterRegionLoopTest, FarthestBoundaryStopsBeforeMoveResult) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :prelude)\n"
      // A hot path into the retry loop, so a suffix from the prelude copies
      // the loop rather than taking it.
      << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kHotWeights << ")\n"
      << "  (if-ltz v0 :retry)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 6 " << mt::kHotWeights << ")\n"
      << "  (return v0)\n"
      << "  (:prelude)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "prelude", "v0")
      << "  (:retry)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "retry", "v0")
      << "  (.try_start t)\n"
      << "  (invoke-static (v0) \"LFoo;.callee:(I)I\")\n"
      << "  (.try_end t)\n"
      << "  (move-result v3)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.res:I\")\n"
      << "  (return v3)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 5 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
      << "  (goto :retry)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)I", oss.str(), cfg);

  auto prelude = mt::dispositionOfSeedWith(res, "prelude");
  ASSERT_TRUE(prelude.has_value()) << mt::describeSeeds(res);
  ASSERT_TRUE(prelude->admitted()) << mt::describeSeeds(res);
  const size_t prelude_in_splits =
      mt::countFieldRefsIn(res, "prelude", mt::Where::RegionSplits);
  const size_t loop_in_splits =
      mt::countFieldRefsIn(res, "retry", mt::Where::RegionSplits) +
      mt::countFieldRefsIn(res, "handler", mt::Where::RegionSplits);
  EXPECT_GT(prelude_in_splits, 0u) << mt::describeSeeds(res);
  EXPECT_EQ(loop_in_splits, 0u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The same retry loop entered only from the cold prelude. Then no second way
// into the loop refuses the farther region first, so only the boundary check
// keeps it from ending at the `move-result` block. Suffixes are disabled so
// that none competes with the prelude's region.
TEST_F(MethodSplitterRegionLoopTest,
       FarthestBoundaryStopsBeforeMoveResultOfALoopOnlyThePreludeEnters) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :prelude)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kHotWeights << ")\n"
      << "  (return v0)\n"
      << "  (:prelude)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "prelude", "v0")
      << "  (:retry)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "retry", "v0")
      << "  (.try_start t)\n"
      << "  (invoke-static (v0) \"LFoo;.callee:(I)I\")\n"
      << "  (.try_end t)\n"
      << "  (move-result v3)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.res:I\")\n"
      << "  (return v3)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 5 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
      << "  (goto :retry)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)I", oss.str(), cfg);

  const size_t prelude_in_splits =
      mt::countFieldRefsIn(res, "prelude", mt::Where::RegionSplits);
  const size_t loop_in_splits =
      mt::countFieldRefsIn(res, "retry", mt::Where::RegionSplits) +
      mt::countFieldRefsIn(res, "handler", mt::Where::RegionSplits);
  EXPECT_GT(prelude_in_splits, 0u) << mt::describeSeeds(res);
  EXPECT_EQ(loop_in_splits, 0u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// Without `region_cyclic`, no region holds a cycle of two or more blocks,
// however growth proceeds. A cold loop is one node taken whole, and a node of
// several blocks taken whole is refused, so the loop stays in the host even
// when `region_hot_loop_interior` would otherwise grow block by block.
TEST_F(MethodSplitterRegionLoopTest, PlainColdLoopStaysInTheHostWithoutCyclic) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (if-eqz v1 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::without({"region_cyclic"}));
  EXPECT_EQ(
      countInRegionSplits(res, "colda") + countInRegionSplits(res, "coldb"), 0u)
      << "a cold loop came out with region_cyclic off" << mt::describeSeeds(res)
      << mt::describePlacement(res, {"colda", "coldb"});
}

// The same with a `try` in the loop whose handler is inside the loop too: the
// handler makes the node no less cyclic.
TEST_F(MethodSplitterRegionLoopTest,
       ColdLoopWithATryStaysInTheHostWithoutCyclic) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (if-eqz v1 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (.try_start t)\n"
      << "  (invoke-static (v0) \"LFoo;.callee:(I)V\")\n"
      << "  (.try_end t)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << "  (move-exception v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
      << "  (goto :latch)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::without({"region_cyclic"}));
  EXPECT_EQ(countInRegionSplits(res, "colda") +
                countInRegionSplits(res, "coldb") +
                countInRegionSplits(res, "handler"),
            0u)
      << "a cold loop with a try came out with region_cyclic off"
      << mt::describeSeeds(res)
      << mt::describePlacement(res, {"colda", "coldb", "handler"});
}

// A cold loop nested in a hot loop. The hot loop is one reduced node that is
// not taken whole, so `region_hot_loop_interior` grows it block by block, and
// the inner loop is then made of blocks taken one at a time. Without
// `region_cyclic` the region's own subgraph must still be acyclic.
TEST_F(MethodSplitterRegionLoopTest,
       InnerColdLoopInAHotLoopStaysInTheHostWithoutCyclic) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotbody")
      // Each outer iteration restarts the inner counter.
      << "  (const v3 2)\n"
      << "  (if-eqz v0 :latch)\n"
      << "  (:inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innera", "v0")
      << "  (if-eqz v3 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innerb", "v0")
      << "  (sub-int v3 v3 v2)\n"
      << "  (if-nez v3 :inner)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotlatch")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  // The hot suffix floor keeps the loop tail from taking the cold code first,
  // as in `ColdBodyInsideHotLoopIsSplit`.
  auto cyclic = mt::regionTestConfig();
  cyclic.min_hot_split_size = 1000000;
  auto acyclic = mt::without({"region_cyclic"});
  acyclic.min_hot_split_size = 1000000;
  const std::vector<std::string> markers{"innera", "innerb"};

  // Positive control: with cyclic regions the loop comes out.
  auto control = mt::runSplitter("(I)V", oss.str(), cyclic, "LInnerCyclic");
  EXPECT_GT(countInRegionSplits(control, "innera") +
                countInRegionSplits(control, "innerb"),
            0u)
      << mt::describeSeeds(control) << mt::describePlacement(control, markers);

  auto res = mt::runSplitter("(I)V", oss.str(), acyclic, "LInnerAcyclic");
  EXPECT_EQ(
      countInRegionSplits(res, "innera") + countInRegionSplits(res, "innerb"),
      0u)
      << "a cycle of single-block units came out with region_cyclic off"
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
}

// An irreducible cold cycle after a cold block that branches into both of its
// blocks. Entered at two blocks, it is one node, which growth takes whole: the
// region is entered only at its head, so the cycle's two entries are both
// inside it. The region ends at the hot exit after the cycle.
TEST_F(MethodSplitterRegionLoopTest,
       FarthestBoundaryTakesAnIrreducibleCycleWhole) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3")
      << "  (if-eqz v0 :exit)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "seed", "v3")
      << "  (goto :pre)\n"
      << "  (:pre)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "pre", "v3")
      << "  (if-eqz v3 :etwo)\n"
      << "  (:eone)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "eone", "v3")
      << "  (if-nez v0 :exit)\n"
      << "  (:etwo)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "etwo", "v3")
      << "  (goto :eone)\n"
      << "  (:exit)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  // Raise the split size floors so that no suffix can take the whole tail; such
  // a suffix would outrank the region for the cold code.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  const std::vector<std::string> markers{"seed", "pre", "eone", "etwo"};
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
  auto* split = res.region_splits.front();
  for (const auto& marker : markers) {
    EXPECT_GT(mt::countFieldRefs(split, marker), 0u)
        << marker << mt::describePlacement(res, markers);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u)
        << marker << mt::describePlacement(res, markers);
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

// A cold loop of more than 4000 blocks is split whole. The size is arbitrary:
// far beyond any hand-written row, so admitting, growing and emitting a loop
// must work at thousands of blocks.
TEST_F(MethodSplitterRegionLoopTest, LoopOfMoreThan4000BlocksIsSplitWhole) {
  std::ostringstream oss;
  int id = 0;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << id++ << " " << mt::kHotWeights
      << ")\n"
      << "  (if-eqz v0 :out)\n"
      << "  (:s0)\n";
  // Each step emits two blocks.
  const size_t steps = 2001;
  for (size_t i = 0; i < steps; ++i) {
    const int head = id++;
    const int body = id++;
    oss << "  (.src_block \"LFoo;.bar:(I)V\" " << head << " "
        << mt::kColdWeights << ")\n"
        << "  (if-eqz v0 :s" << (i + 1) << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << body << " "
        << mt::kColdWeights << ")\n"
        << "  (sput v0 \"LFoo;.loop_" << i << ":I\")\n"
        << "  (:s" << (i + 1) << ")\n";
  }
  const int last = id++;
  const int out = id++;
  oss << "  (.src_block \"LFoo;.bar:(I)V\" " << last << " " << mt::kColdWeights
      << ")\n"
      << "  (sput v0 \"LFoo;.last_0:I\")\n"
      << "  (if-nez v0 :s0)\n"
      << "  (:out)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << out << " " << mt::kHotWeights
      << ")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.region_splits.front(), "loop"), steps);
  EXPECT_EQ(mt::countFieldRefs(res.region_splits.front(), "last"), 1u);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "loop"), 0u);
}

// Every cut of this region would end inside a node it holds. The post-dominator
// chain of the region's head `e` starts at `a`, a block of the cold loop
// `a <-> b`, so the region grown from `e` could only have a continuation inside
// a loop that the cut must take whole.
TEST_F(MethodSplitterRegionLoopTest, RejoinInsideACycleTheCutTakesIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (if-eqz v0 :out)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (const v3 9)\n"
      << mt::sizedChain(40, "e", "v0") << "  (if-eqz v1 :b)\n"
      << "  (:a)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "a", "v0") << "  (if-eqz v0 :r1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "a2", "v0") << "  (if-nez v1 :r2)\n"
      << "  (:b)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "bb", "v0") << "  (goto :a)\n"
      << "  (:r1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 5 " << mt::kHotWeights << ")\n"
      << "  (const v2 0)\n"
      << "  (throw v2)\n"
      << "  (:r2)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.r2_0:I\")\n"
      << "  (return-void)\n"
      << "  (:out)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.out_0:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(II)V", oss.str(), mt::regionTestConfig());
  const auto seed = mt::dispositionOfSeedWith(res, "e");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_RejoinInsideUnit)
      << mt::describeSeeds(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_RejoinInsideUnit],
      1u)
      << mt::describeSeeds(res);
}

// A cold self-loop that carries a parameter of the method around its own back
// edge, and the code after the loop reads the value it leaves. The register is
// both a typed parameter of the split and its result, but the result never
// reaches that parameter: the call block passes the method's parameter, and the
// loop's own writes reach the region's entry only through the back edge inside
// the region.
TEST_F(MethodSplitterRegionLoopTest, LoopCarriedParameterOfAColdLoopIsSplit) {
  for (auto [sig, step, sink] :
       {std::tuple<std::string_view, std::string_view, std::string_view>{
            "(II)V", "  (sub-int v1 v1 v2)\n", "  (sput v1 \"LFoo;.i:I\")\n"},
        {"(ILjava/lang/Object;)V",
         "  (invoke-static (v1) "
         "\"LFoo;.next:(Ljava/lang/Object;)Ljava/lang/Object;\")\n"
         "  (move-result-object v1)\n",
         "  (sput-object v1 \"LFoo;.o:Ljava/lang/Object;\")\n"}}) {
    SCOPED_TRACE(std::string(sig));
    const std::string block = "LFoo;.bar:" + std::string(sig);
    std::ostringstream oss;
    oss << "(\n"
        << "  (load-param v0)\n"
        << "  (load-param" << (sig == "(II)V" ? "" : "-object") << " v1)\n"
        << "  (.src_block \"" << block << "\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v2 1)\n"
        << "  (if-eqz v0 :rejoin)\n"
        << "  (:loop)\n"
        << "  (.src_block \"" << block << "\" 1 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "cold", "v0") << step
        << "  (if-nez v1 :loop)\n"
        << "  (:rejoin)\n"
        << "  (.src_block \"" << block << "\" 2 " << mt::kHotWeights << ")\n"
        << sink << "  " << mt::nonMergeableRejoin() << "\n"
        << "  (return-void)\n"
        << ")\n";
    auto res = mt::runSplitter(sig, oss.str(), mt::regionTestConfig());
    ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
    EXPECT_EQ(res.stats.region_fates
                  [msi::CandidateFate::Evaluation_LiveOutReachesOwnParameter],
              0u)
        << mt::describeSeeds(res);
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
    EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
  }
}
