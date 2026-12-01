/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold regions of several blocks that return no value: regions grown over
// several cold blocks up to a single exit, the cost of each exit edge, a region
// of thousands of blocks, and object arguments whose uses in two arms each
// require a type.

#include <gtest/gtest.h>

#include <algorithm>
#include <sstream>

#include "ControlFlow.h"
#include "MethodSplitterTestFixture.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitNetSaving.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionMultiBlockNoLiveOutTest : public RedexTest {};

// hot -> cold_a -> branch -> (cold_b | cold_c) -> continuation: one split takes
// all three cold blocks and leaves none of their code in the host.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SplitTakesAllThreeBlocksOfABranchedRegion) {
  auto code = mt::multiBlockHammockCfg(mt::sputChain(10, "colda"),
                                       mt::sputChain(10, "coldb"),
                                       mt::sputChain(10, "coldc"));
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  for (const auto* marker : {"colda", "coldb", "coldc"}) {
    SCOPED_TRACE(marker);
    EXPECT_EQ(mt::countFieldRefs(res.region_splits.front(), marker), 10u);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u);
  }
}

// The host keeps every block outside the region, its continuation included,
// although here only the region reaches that continuation. A remaining floor
// of exactly that amount admits the three-block region; a floor one higher
// refuses it at that floor.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       HostKeepsEverythingOutsideABranchedRegion) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "prologue") << "  (if-eqz v0 :hotb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "hota") << "  (goto :colda)\n"
      << "  (:hotb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "hotb") << "  (goto :colda)\n"
      << "  (:colda)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(10, "colda") << "  (if-eqz v0 :coldc)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(10, "coldb") << "  (goto :epi)\n"
      << "  (:coldc)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sputChain(10, "coldc") << "  (goto :epi)\n"
      << "  (:epi)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "epilogue") << "  " << mt::nonMergeableRejoin()
      << "\n"
      << "  (return-void)\n"
      << ")\n";
  constexpr size_t kKept = size_t{4} * 30 * mt::kSputCodeUnits +
                           2 /* if-eqz */ + 2 /* add-int */ +
                           1 /* return-void */;
  // Suffix floors out of reach, so no suffix takes the cold code.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  cfg.min_region_remaining_code_units = kKept;
  auto at = mt::runSplitter("(I)V", oss.str(), cfg);
  for (const auto* marker : {"colda", "coldb", "coldc"}) {
    SCOPED_TRACE(marker);
    EXPECT_EQ(mt::countFieldRefsIn(at, marker, mt::Where::RegionSplits), 10u)
        << mt::describeSelection(at);
    EXPECT_EQ(mt::countFieldRefs(at.main_method, marker), 0u);
  }
  cfg.min_region_remaining_code_units = kKept + 1;
  auto above = mt::runSplitter("(I)V", oss.str(), cfg);
  const auto refused =
      mt::evaluationsOf(above, msi::SplitKind::Region,
                        msi::CandidateFate::Scoring_BelowRemainingFloor);
  EXPECT_TRUE(std::any_of(
      refused.begin(), refused.end(),
      [](const msi::CandidateEvaluation& e) { return e.region_blocks == 3; }))
      << mt::describeSelection(above);
  EXPECT_EQ(mt::countFieldRefs(above.main_method, "colda"), 10u)
      << mt::describeSelection(above);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SplitMethodPassesTypeChecker) {
  // The split of a branched region is built by deep_copy + trim: the `if` in
  // the region (cold_a) is kept verbatim, while the exiting edges of
  // cold_b/cold_c are redirected to fresh return blocks. Check that the emitted
  // split method is valid IR (this catches broken branch redirection or
  // dangling edges that a split-count assertion would miss).
  auto code = mt::multiBlockHammockCfg(
      mt::sputChain(10, ""), mt::sputChain(10, ""), mt::sputChain(10, ""));
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest, DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    auto res = mt::runSplitter("(I)V",
                               mt::multiBlockHammockCfg(mt::sputChain(10, ""),
                                                        mt::sputChain(10, ""),
                                                        mt::sputChain(10, "")),
                               mt::regionTestConfig(), prefix);
    // Two runs that split nothing compare equal, so the comparison only says
    // something about determinism when each run actually splits.
    EXPECT_FALSE(res.region_splits.empty())
        << "fixture must produce at least one region split";
    return res;
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ArmsReturningSeparatelyHaveNoRejoin) {
  // Cold block A branches to cold B, which goes to a hot block, or to another
  // hot block. Both hot blocks return, so the only post-dominator of A is the
  // CFG's synthetic exit block.
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(10, "colda") +
                     R"(
      (if-eqz v0 :leak)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      )" + mt::sputChain(10, "coldb") +
                     R"(
      (goto :rejoin)
      (:leak)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  // This case checks the single-exit refusal described below, so it switches
  // off `region_multiple_exits`. That flag is on by default, and with it these
  // exits are TAKEN as a region with two exits instead.
  auto c = mt::without({"region_multiple_exits"});
  auto res = mt::runSplitter("(I)V", code, c);
  // On the single-exit path, there is no real continuation to jump back to,
  // and the candidate is refused.
  auto rec = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(rec.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(rec->refused, msi::CandidateFate::Discovery_NoRejoin)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_NoRejoin], 1u)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ArmThroughHotCodeLeavesBeforeTheRejoin) {
  // Cold block A branches to cold B or to a hot block. Both go on to the hot
  // block that post-dominates A, so control leaves the region at the other hot
  // block first.
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(10, "colda") +
                     R"(
      (if-eqz v0 :leak)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      )" + mt::sputChain(10, "coldb") +
                     R"(
      (goto :rejoin)
      (:leak)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (add-int v0 v0 v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  // This case checks the single-exit refusal, so it switches off
  // `region_multiple_exits`. With that flag on, the region leaving at both hot
  // blocks is a region with two exits instead.
  auto c = mt::without({"region_multiple_exits"});
  auto res = mt::runSplitter("(I)V", code, c);
  auto rec = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(rec.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(rec->refused, msi::CandidateFate::Discovery_LeavesBeforeRejoin)
      << mt::describeSeeds(res);
  EXPECT_EQ(rec->reason, msi::BlockRefusal::Hot) << mt::describeSeeds(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_LeavesBeforeRejoin],
      1u)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ChargesTheReturnsTheSplitEmits) {
  // The emitter gives each region block that leaves the region one
  // `return-void` block, which all of that block's exit edges share, and the
  // cost model charges exactly those returns. Later passes may fold returns
  // (DedupBlocks) or copy one into a block that jumps to it (ReduceGotos); the
  // charge does not predict them, so it is never below the returns the dex
  // keeps. Each region below has as much cold code and the same arguments as
  // the one-edge region, so its dex cost differs from the one-edge region's
  // only by the returns its split is emitted with.
  enum class Exits {
    OneGoto,
    BranchAndFallThrough,
    TwoGotos,
    TwoGotosSharingATail,
    InvertedIf,
    SwitchCaseAtTheRejoin
  };
  auto build = [](Exits exits) {
    std::string s = "(\n  (load-param v0)\n";
    s += "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
    s += "  (if-eqz v0 :rejoin)\n";
    s += "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n";
    auto sputs = [&s](int from, int to) {
      for (int i = from; i < to; i++) {
        s += "  (sput v0 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
      }
    };
    std::string tail;
    std::string rejoin_case;
    switch (exits) {
    case Exits::OneGoto:
      sputs(0, 20);
      break;
    case Exits::BranchAndFallThrough:
      // A branch edge from the head, and the tail's fall-through.
      sputs(0, 10);
      s += "  (if-nez v0 :rejoin)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n";
      sputs(10, 20);
      break;
    case Exits::TwoGotos:
      // Both arms of a cold diamond jump to the continuation.
      sputs(0, 10);
      s += "  (if-nez v0 :arm)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n";
      sputs(10, 15);
      s += "  (goto :rejoin)\n";
      s += "  (:arm)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
      sputs(15, 20);
      break;
    case Exits::TwoGotosSharingATail:
      // Both arms end in the same `sput`, which DedupBlocks moves into one
      // block that both jump to, in the host as in the split.
      sputs(0, 10);
      s += "  (if-nez v0 :arm)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n";
      sputs(10, 14);
      s += "  (sput v0 \"LFoo;.shared:I\")\n";
      s += "  (goto :rejoin)\n";
      s += "  (:arm)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
      sputs(15, 19);
      s += "  (sput v0 \"LFoo;.shared:I\")\n";
      break;
    case Exits::InvertedIf:
      // The head's fall-through is the continuation and its branch the only way
      // into the arm, so ReduceGotos inverts the `if` once the continuation's
      // returns are folded.
      sputs(0, 10);
      s += "  (if-nez v0 :arm)\n";
      tail = "  (:arm)\n  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
      for (int i = 10; i < 20; i++) {
        tail += "  (sput v0 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
      }
      tail += "  (goto :rejoin)\n";
      break;
    case Exits::SwitchCaseAtTheRejoin:
      // Case 0 goes straight to the continuation, case 1 to a cold arm that
      // falls through to it, and the default to a cold arm that jumps to it.
      sputs(0, 10);
      s += "  (switch v0 (:case0 :arm))\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n";
      sputs(10, 15);
      s += "  (goto :rejoin)\n";
      s += "  (:arm 1)\n";
      s += "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
      sputs(15, 20);
      rejoin_case = "  (:case0 0)\n";
      break;
    }
    s += "  (:rejoin)\n" + rejoin_case;
    s += "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n";
    s += "  (add-int v0 v0 v0)\n";
    s += "  (return-void)\n" + tail + ")";
    return s;
  };
  // The returns the split holds as emitted, and those left after the later
  // passes.
  struct Returns {
    size_t emitted;
    size_t kept;
  };
  auto returns = [](const std::string& code) {
    auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
    EXPECT_EQ(res.region_splits.size(), 1u) << code;
    if (res.region_splits.size() != 1) {
      return Returns{0, 0};
    }
    auto* split = res.region_splits.front();
    const size_t emitted = mt::countReturns(split);
    return Returns{emitted, mt::countReturnsAfterCleanup(split)};
  };
  const auto one = build(Exits::OneGoto);
  ASSERT_EQ(returns(one).emitted, 1u);
  // `emitted` counts the blocks that leave the region. `kept` is what the
  // later passes leave: branch edges share the folded block with the edge
  // falling through; of two gotos, one falls through and the other keeps a
  // return; a tail both arms share holds the one return; an inverted `if`
  // reaches the folded block by a branch edge; the switch's default arm keeps a
  // return, and its case edge reaches the block the other arm falls through
  // to.
  struct Row {
    Exits exits;
    size_t emitted;
    size_t kept;
  };
  const std::vector<Row> rows{
      {Exits::BranchAndFallThrough, 2, 1},  {Exits::TwoGotos, 2, 2},
      {Exits::TwoGotosSharingATail, 2, 1},  {Exits::InvertedIf, 2, 1},
      {Exits::SwitchCaseAtTheRejoin, 3, 2},
  };
  for (const auto& [exits, emitted, kept] : rows) {
    SCOPED_TRACE(static_cast<int>(exits));
    const auto code = build(exits);
    const auto r = returns(code);
    EXPECT_EQ(r.emitted, emitted);
    EXPECT_EQ(r.kept, kept);
    EXPECT_EQ(mt::dexAddedCost(code, mt::regionTestConfig()) -
                  mt::dexAddedCost(one, mt::regionTestConfig()),
              static_cast<int64_t>((r.emitted - 1) *
                                   msi::opcode_code_units(OPCODE_RETURN_VOID)));
  }
}

// An `if` whose branch and fall-through both lead to the continuation leaves
// the region by two edges from one block. Both get the same return, line and
// SourceBlock, so the split gives them one return block, and the region costs
// what a region leaving by one edge costs.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       IfWhoseEdgesBothExitSharesOneReturn) {
  auto build = [](bool if_exit) {
    std::ostringstream oss;
    oss << "(\n  (load-param v0)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
        << "  (if-eqz v0 :rejoin)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
        << mt::sputChain(20, "cold");
    if (if_exit) {
      oss << "  (if-nez v0 :rejoin)\n";
    }
    oss << "  (:rejoin)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
        << "  " << mt::nonMergeableRejoin() << "\n"
        << "  (return-void)\n)\n";
    return oss.str();
  };
  const auto code = build(true);
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(mt::countReturns(res.region_splits.front()), 1u);
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
  EXPECT_EQ(mt::dexAddedCost(code, mt::regionTestConfig()),
            mt::dexAddedCost(build(false), mt::regionTestConfig()));
}

// A cold region of thousands of blocks before its continuation is split whole.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest, LargeColdTreeIsOneRegion) {
  // The cold blocks form a binary tree of `if`s, not a chain: the depth-first
  // walks over the CFG recurse once per block on a path, and a chain this long
  // overflows a 512 KiB thread stack in a debug build. A path through the tree
  // is logarithmic.
  constexpr size_t kTreeBlocks = 4100;
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n";
  // Node `i` falls through to its child `2i+1` and branches to `2i+2`, or to
  // `2i+1` as well when `2i+2` is past the end; a leaf goes to the join. The
  // root, `n0`, is the region's head.
  auto emit = [&oss](const auto& self, size_t i) -> void {
    oss << "  (:n" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (i + 1) << " "
        << mt::kColdWeights << ")\n"
        << "  (sput v0 \"LFoo;.tree_" << i << ":I\")\n";
    const size_t left = 2 * i + 1;
    const size_t right = left + 1;
    if (left >= kTreeBlocks) {
      oss << "  (goto :join)\n";
      return;
    }
    oss << "  (if-eqz v0 :n" << (right < kTreeBlocks ? right : left) << ")\n";
    self(self, left);
    if (right < kTreeBlocks) {
      self(self, right);
    }
  };
  emit(emit, 0);
  oss << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << (kTreeBlocks + 1) << " "
      << mt::kColdWeights << ")\n"
      << "  (sput v0 \"LFoo;.join_0:I\")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << (kTreeBlocks + 2) << " "
      << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::sizedChain(200, "tail") << "  (return-void)\n"
      << ")\n";
  // Suffix floors out of reach, so no suffix takes the cold code.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(mt::countFieldRefs(res.region_splits.front(), "tree"), kTreeBlocks);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "tree"), 0u);
}

// A hot block jumps into the cold region past its head. Growth takes the target
// `b` with the rest, so the hot block enters the region at `b`: the region has
// a second way in.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SecondWayInPastTheSeedIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (if-eqz v0 :h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (const v3 7)\n"
      << mt::sizedChain(40, "e") << "  (if-nez v0 :b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "a") << "  (goto :c)\n"
      << "  (:h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "h") << "  (goto :b)\n"
      << "  (:b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "bb") << "  (:c)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.use_v3:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  const auto seed = mt::dispositionOfSeedWith(res, "e");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_SecondEntry)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_SecondEntry],
            1u)
      << mt::describeSeeds(res);
}

// An `if` arm that leaves the region by its branch edge gets a return block of
// its own, and layout places that block away from the `if`, where an unrelated
// block's line is in force. So it carries its own copy of the line in force at
// the `if` (300; the other arm's code is at 310), and a SourceBlock modeled on
// the `if`'s block.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       BranchExitReturnsAtTheBranchLine) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (.pos:dbg_0 \"LFoo;.bar:(I)V\" \"Foo.java\" 300)\n"
      << mt::sputChain(10, "head") << "  (if-nez v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (.pos:dbg_1 \"LFoo;.bar:(I)V\" \"Foo.java\" 310)\n"
      << mt::sputChain(10, "arm") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto& scfg = res.region_splits.front()->get_code()->cfg();
  size_t branch_exits = 0;
  for (auto* b : scfg.blocks()) {
    auto last = b->get_last_insn();
    if (last == b->end() || last->insn->opcode() != OPCODE_RETURN_VOID ||
        b->preds().size() != 1 ||
        b->preds().front()->type() != cfg::EDGE_BRANCH) {
      continue;
    }
    branch_exits++;
    DexPosition* own = nullptr;
    for (auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        own = mie.pos.get();
        break;
      }
    }
    ASSERT_NE(own, nullptr) << "return block carries no DexPosition of its own";
    EXPECT_EQ(own->line, 300u);
    EXPECT_NE(source_blocks::get_first_source_block(b), nullptr)
        << "return block carries no SourceBlock";
  }
  EXPECT_EQ(branch_exits, 1u);
}

// `InstructionSequenceOutliner` runs before this pass, so a region block can
// end in an outlined invoke, with its pattern position before it and the
// position that restores the method's own line (305) after it. The return
// block that stands in for the block's exit carries the restored line, not the
// pattern position, which names a call-site pattern rather than a line.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ExitAfterAnOutlinedInvokeReturnsAtTheRestoredLine) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (.pos:dbg_0 \"LFoo;.bar:(I)V\" \"Foo.java\" 300)\n"
      << mt::sputChain(10, "cold")
      << "  (.pos:dbg_1 \"Lredex/$Position;.pattern:()V\" \"UnknownSource\" "
         "0)\n"
      << "  (invoke-static () \"LFoo;.outlined:()V\")\n"
      << "  (.pos:dbg_2 \"LFoo;.bar:(I)V\" \"Foo.java\" 305)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  auto* manager = g_redex->get_position_pattern_switch_manager();
  size_t returns = 0;
  for (auto* b : split->get_code()->cfg().blocks()) {
    auto last = b->get_last_insn();
    if (last == b->end() || last->insn->opcode() != OPCODE_RETURN_VOID) {
      continue;
    }
    returns++;
    DexPosition* own = nullptr;
    for (const auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        own = mie.pos.get();
      }
    }
    ASSERT_NE(own, nullptr) << show(split);
    EXPECT_FALSE(manager->is_pattern_position(own)) << show(split);
    EXPECT_EQ(own->line, 305u) << show(split);
  }
  EXPECT_EQ(returns, 1u) << show(split);
}

namespace {

// A cold region reached from a hot prefix, branching into two cold arms that
// each use the object argument `v0` as an invoke receiver. `demand_a` and
// `demand_b` name the receiver class each arm requires. `via_copy` routes both
// uses through a `move-object` in the region instead of reading `v0` directly,
// so the region's ONLY read of the argument is a copy. Everything else is
// identical, so the pair below is a controlled comparison rather than two
// fixtures that merely disagree.
std::string twoArmReceiverDemandCfg(std::string_view demand_a,
                                    std::string_view demand_b,
                                    bool via_copy = false) {
  const std::string recv = via_copy ? "v4" : "v0";
  const std::string copy = via_copy ? "      (move-object v4 v0)\n" : "";
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(10, "armhead", "v1") +
                     copy +
                     R"(
      (if-eqz v1 :arm_b)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      )" + mt::sputChain(10, "arma", "v1") +
                     "  (invoke-virtual (" + recv + ") \"" +
                     std::string(demand_a) +
                     R"(.hashCode:()I")
      (move-result v2)
      (goto :rejoin)
      (:arm_b)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 3 (0.0 0.0))
      )" + mt::sputChain(10, "armb", "v1") +
                     "  (invoke-virtual (" + recv + ") \"" +
                     std::string(demand_b) +
                     R"(.hashCode:()I")
      (move-result v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 4 (1.0 1.0))
      (const v3 1)
      (return-void)
    ))";
  return code;
}

} // namespace

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ObjectLiveIn_RejectsLiveInWhoseUsesAdmitNoDemandMeet) {
  // A region parameter's type must satisfy every use of the register IN the
  // region, not only describe the value arriving at the entry. Here the object
  // argument `v0` is the receiver of an invoke on one arm and of an invoke on
  // an unrelated class on the other, so no type satisfies both uses. Typing the
  // parameter by the flow type instead (`java.lang.Object`, from
  // `load-param-object`) would emit a split whose `invoke` fails the verifier,
  // so the candidate must be dropped.
  auto res = mt::runSplitter(
      "(Ljava/lang/Object;)V",
      twoArmReceiverDemandCfg("Ljava/lang/Integer;", "Ljava/lang/String;"),
      mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_GT(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      0u)
      << "the irreconcilable-demand reject never fired; this fixture no longer "
         "reaches it, so the assertion below proves nothing";
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ObjectLiveIn_RejectsLiveInWhoseDemandsArriveThroughACopy) {
  // The same refusal as above, reached through a `move`. The region's only read
  // of the argument `v0` is `move-object v4, v0`; it is `v4` that both arms use
  // as a receiver, with unrelated required classes.
  //
  // A `move` requires no type of its own, yet an argument read only by one is
  // still constrained. Collecting the required types FOLLOWS the copy and folds
  // `v4`'s into `v0`'s. As in the direct case, no type satisfies them all.
  // Reading them as "no requirement" would let the parameter fall back to its
  // flow type, `java.lang.Object`, which is wider than either `invoke` accepts.
  auto res = mt::runSplitter("(Ljava/lang/Object;)V",
                             twoArmReceiverDemandCfg("Ljava/lang/Integer;",
                                                     "Ljava/lang/String;",
                                                     /*via_copy=*/true),
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_GT(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      0u)
      << "a live-in whose demands are only reachable through a copy was not "
         "rejected; the demand gather no longer follows the copy";
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ObjectLiveIn_AdmitsLiveInWhoseCopiedUsesShareOneDemand) {
  // Control for the copy case. The same copy shape with both arms requiring the
  // SAME class is satisfiable, so the refusal must not fire. This shows that
  // the conflict causes the refusal, not the copy itself: without this control,
  // the test above would also pass if following copies refused every copied
  // argument.
  auto res = mt::runSplitter("(Ljava/lang/Integer;)V",
                             twoArmReceiverDemandCfg("Ljava/lang/Integer;",
                                                     "Ljava/lang/Integer;",
                                                     /*via_copy=*/true),
                             mt::regionTestConfig());
  // Check that the candidate got past the check on its arguments' required
  // types, not only that the check did not fire. A zero
  // `evaluation_live_in_demand_unmet` count also holds when an earlier check
  // turned the candidate away, and this control would then pass while proving
  // nothing about following copies.
  EXPECT_GT(res.region_splits.size(), 0u)
      << "the copied-live-in candidate never got past the demand guard, so a "
         "zero unmet count says nothing about copy-following";
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      0u);
}

TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ObjectLiveIn_AdmitsLiveInWhoseUsesShareOneDemand) {
  // Control for the refusal above. The same two-arm shape with both arms
  // requiring the SAME receiver class is satisfiable, so the refusal must not
  // fire. This shows that the conflict causes the refusal, not the mere read of
  // an argument. The signature takes the required class, because a split
  // parameter of that type is verifier-legal only if the value the caller
  // passes already has that type.
  auto res = mt::runSplitter(
      "(Ljava/lang/Integer;)V",
      twoArmReceiverDemandCfg("Ljava/lang/Integer;", "Ljava/lang/Integer;"),
      mt::regionTestConfig());
  // The split shows that the candidate reached the check on its arguments'
  // required types and passed it. A zero `evaluation_live_in_demand_unmet`
  // count alone also holds when an earlier check turned the candidate away.
  EXPECT_GT(res.region_splits.size(), 0u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      0u);
}

namespace {

// A hot block branches to a cold block that ends in `switch v0`, or straight to
// the continuation `:rejoin`. `cases` follows the switch: the default case's
// code, then each case. A case either holds code that goes to `:rejoin` or
// names `:rejoin` by a label placed before it.
std::string coldSwitchCfg(std::string_view cases) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (.pos:dbg_0 \"LFoo;.bar:(I)V\" \"Foo.java\" 300)\n"
      << mt::sputChain(10, "seed") << cases << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 9 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// One case of `coldSwitchCfg`: its label line, if any, then 5 `sput`s to
// `marker` fields under a SourceBlock of weight `weights`, then a jump to
// `:rejoin`.
std::string switchCase(std::string_view labels,
                       int sb,
                       std::string_view marker,
                       std::string_view weights = mt::kColdWeights) {
  std::ostringstream oss;
  oss << labels << "  (.src_block \"LFoo;.bar:(I)V\" " << sb << " " << weights
      << ")\n"
      << mt::sputChain(5, marker) << "  (goto :rejoin)\n";
  return oss.str();
}

// Every case of the switch reaches `:rejoin` through a cold block of its own.
std::string coldSwitchWithCaseBlocks() {
  return coldSwitchCfg("  (switch v0 (:case0 :case1 :case2))\n" +
                       switchCase("", 2, "def") +
                       switchCase("  (:case0 0)\n", 3, "ca") +
                       switchCase("  (:case1 1)\n", 4, "cb") +
                       switchCase("  (:case2 2)\n", 5, "cc"));
}

} // namespace

// A cold block that ends in a switch joins the region like one that ends in an
// `if`. Whether the switch's cases reach the continuation through cold blocks,
// jump to it directly, or share one cold block, one split takes the switch with
// all its cases, and the host and the split pass the type checker and ART's
// integral checks.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest, ColdSwitchIsOneRegion) {
  struct Variant {
    std::string name;
    std::string code;
    std::vector<std::string> case_markers;
  };
  const std::vector<Variant> variants{
      {"case blocks", coldSwitchWithCaseBlocks(), {"def", "ca", "cb", "cc"}},
      {"cases at the rejoin",
       coldSwitchCfg("  (switch v0 (:rejoin0 :rejoin1 :case2))\n" +
                     switchCase("", 2, "def") +
                     switchCase("  (:case2 2)\n", 5, "cc") +
                     "  (:rejoin0 0)\n  (:rejoin1 1)\n"),
       {"def", "cc"}},
      {"cases sharing a block",
       coldSwitchCfg("  (switch v0 (:c0 :c1 :c2 :c3 :c4 :c5 :c6 :c7))\n" +
                     switchCase("", 2, "def") +
                     switchCase("  (:c0 0)\n  (:c1 1)\n  (:c2 2)\n  (:c3 3)\n"
                                "  (:c4 4)\n  (:c5 5)\n  (:c6 6)\n  (:c7 7)\n",
                                3, "ca")),
       {"def", "ca"}},
  };
  for (const auto& v : variants) {
    SCOPED_TRACE(v.name);
    auto res = mt::runSplitter("(I)V", v.code, mt::regionTestConfig());
    ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
    auto* split = res.region_splits.front();
    EXPECT_EQ(mt::countFieldRefs(split, "seed"), 10u);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, "seed"), 0u);
    for (const auto& marker : v.case_markers) {
      SCOPED_TRACE(marker);
      EXPECT_EQ(mt::countFieldRefs(split, marker), 5u);
      EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u);
    }
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
    EXPECT_EQ(mt::typeCheckFailure(split), "");
  }
}

// When cases jump straight to the continuation, the switch's edges that leave
// the region share one return block, which keeps the line of the switch and a
// SourceBlock modeled on the switch's block.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SwitchCasesThatLeaveTheRegionReturnAtTheSwitchLine) {
  auto res = mt::runSplitter(
      "(I)V",
      coldSwitchCfg("  (switch v0 (:rejoin0 :rejoin1 :case2))\n" +
                    switchCase("", 2, "def") +
                    switchCase("  (:case2 2)\n", 5, "cc") +
                    "  (:rejoin0 0)\n  (:rejoin1 1)\n"),
      mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto& scfg = res.region_splits.front()->get_code()->cfg();
  size_t switch_exits = 0;
  for (auto* b : scfg.blocks()) {
    auto last = b->get_last_insn();
    if (last == b->end() || last->insn->opcode() != OPCODE_RETURN_VOID ||
        b->preds().front()->src()->branchingness() != opcode::BRANCH_SWITCH) {
      continue;
    }
    switch_exits++;
    // Keys 0 and 1 leave the region; the default and key 2 stay in it.
    EXPECT_EQ(b->preds().size(), 2u);
    DexPosition* own = nullptr;
    for (auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        own = mie.pos.get();
        break;
      }
    }
    ASSERT_NE(own, nullptr) << "return block carries no DexPosition of its own";
    EXPECT_EQ(own->line, 300u);
    EXPECT_NE(source_blocks::get_first_source_block(b), nullptr)
        << "return block carries no SourceBlock";
  }
  EXPECT_EQ(switch_exits, 1u);
}

// A switch with a hot case is no region: growth from the switch's block reaches
// the hot case before the code after the switch, so that region is dropped.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SwitchWithAHotCaseIsNoRegion) {
  auto code = coldSwitchCfg(
      "  (switch v0 (:case0 :case1))\n" + switchCase("", 2, "def") +
      switchCase("  (:case0 0)\n", 3, "hotcase", mt::kHotWeights) +
      switchCase("  (:case1 1)\n", 4, "cb"));
  // With several exits allowed, the hot case would be an exit of a region.
  auto cfg = mt::regionTestConfig();
  cfg.region_multiple_exits = false;
  auto res = mt::runSplitter("(I)V", code, cfg);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_LeavesBeforeRejoin],
      1u)
      << mt::describeSelection(res);
  EXPECT_TRUE(res.region_splits.empty());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The cold blocks hold a switch below the region's head, and the switch's
// cases meet at a cold block of the region before the continuation:
//
//   if (r.failed()) {                       // cold, the head
//     if (r.retryable()) {
//       switch (r.errorCode()) { ... }      // cases meet at:
//       metrics.recordFailure(r);           // in the region
//     } else { ... }
//   }
//   deliver(r);                             // hot, the continuation
//
// One split takes every block, the switch and the block its cases meet at
// included.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SwitchBelowTheSeedWhoseCasesMeetInTheRegionIsOneRegion) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(10, "seed") << "  (if-nez v0 :sw)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "other") << "  (goto :rejoin)\n"
      << "  (:sw)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "sw") << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "def") << "  (goto :meet)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "ca") << "  (goto :meet)\n"
      << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "cb") << "  (goto :meet)\n"
      << "  (:meet)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "meet") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 8 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  // Suffix floors out of reach, so no suffix takes the cold code.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countFieldRefs(split, "seed"), 10u);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "seed"), 0u);
  for (const auto* marker : {"other", "sw", "def", "ca", "cb", "meet"}) {
    SCOPED_TRACE(marker);
    EXPECT_EQ(mt::countFieldRefs(split, marker), 5u);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u);
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

// A suffix split of several cases of a switch redirects only the switch's edges
// into them. Next to a region that holds the switch, it would leave the
// region's exits at two different blocks, so selection never keeps both. Here
// the region ranks first, and the switch split, whose entries are blocks of the
// region, is displaced.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       RegionAndASwitchSplitOfItsSwitchAreNotBothKept) {
  auto res = mt::runSplitter("(I)V", coldSwitchWithCaseBlocks(),
                             mt::regionTestConfig());
  const auto regions = mt::evaluationsOf(res, msi::SplitKind::Region);
  const auto suffixes = mt::evaluationsOf(res, msi::SplitKind::Suffix);
  ASSERT_EQ(regions.size(), 1u) << mt::describeSelection(res);
  const auto group =
      std::find_if(suffixes.begin(), suffixes.end(),
                   [](const auto& e) { return e.heads.size() > 1; });
  ASSERT_NE(group, suffixes.end())
      << "no switch split was a candidate" << mt::describeSelection(res);
  EXPECT_EQ(regions.front().fate, msi::CandidateFate::Emitted);
  EXPECT_EQ(group->fate, msi::CandidateFate::Selection_Displaced);
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(mt::countFieldRefs(res.region_splits.front(), "seed"), 10u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (auto* m : res.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(m), "") << show(m);
  }
  for (auto* m : res.suffix_splits) {
    EXPECT_EQ(mt::typeCheckFailure(m), "") << show(m);
  }
}

// The other order: the switch split ranks first, so it is kept, and the region,
// which holds the switch split's entries, is displaced. The region's head
// passes six registers to `sink`, so the call block needs a `/range` invoke,
// while the switch split passes one. Making each register of a `/range` invoke
// cost 4 code units leaves the region a smaller net saving than the switch
// split.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ASwitchSplitRankedAheadOfTheRegionHoldingItsSwitchDisplacesIt) {
  std::ostringstream oss;
  oss << "(\n";
  for (int i = 0; i < 6; i++) {
    oss << "  (load-param v" << i << ")\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (invoke-static (v0 v1 v2 v3 v4 v5) \"LFoo;.sink:(IIIIII)V\")\n"
      << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "def") << "  (goto :rejoin)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "ca") << "  (goto :rejoin)\n"
      << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(5, "cb") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  // No size-ranked suffix: the switch split is a Cold suffix that only the
  // lowered floors of the cold net-saving check admit, so its net saving ranks
  // it.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.suffix_net_gate_cold = true;
  cfg.net_cu_range_spill_per_reg = 4;
  auto res = mt::runSplitter("(IIIIII)V", oss.str(), cfg);
  const auto regions = mt::evaluationsOf(res, msi::SplitKind::Region);
  const auto suffixes = mt::evaluationsOf(res, msi::SplitKind::Suffix);
  ASSERT_EQ(regions.size(), 1u) << mt::describeSelection(res);
  const auto group =
      std::find_if(suffixes.begin(), suffixes.end(),
                   [](const auto& e) { return e.heads.size() > 1; });
  ASSERT_NE(group, suffixes.end())
      << "no switch split was a candidate" << mt::describeSelection(res);
  ASSERT_TRUE(regions.front().terms.has_value() && group->terms.has_value());
  ASSERT_GT(regions.front().terms->net, 0);
  ASSERT_GT(group->terms->net, regions.front().terms->net)
      << "the switch split does not rank first";
  EXPECT_EQ(group->fate, msi::CandidateFate::Emitted);
  EXPECT_EQ(regions.front().fate, msi::CandidateFate::Selection_Displaced);
  EXPECT_TRUE(res.region_splits.empty());
  ASSERT_EQ(res.suffix_splits.size(), 1u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.suffix_splits.front()), "");
}

namespace {

// The `return*` instructions in the region split of `code`, as emitted, and the
// returns the cost model charges beyond the one a region leaving by a single
// edge needs: the difference between their `dex_added` and that of the same
// cold block leaving by one edge.
struct SwitchReturns {
  size_t emitted;
  int64_t charged_beyond_one;
};

SwitchReturns switchReturns(const std::string& code) {
  // No switch split of the cases displaces the region.
  const auto cfg = mt::withoutSuffixSplits(mt::regionTestConfig());
  auto res = mt::runSplitter("(I)V", code, cfg);
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  if (res.region_splits.size() != 1) {
    return {0, 0};
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
  return {
      mt::countReturns(res.region_splits.front()),
      mt::dexAddedCost(code, cfg) - mt::dexAddedCost(coldSwitchCfg(""), cfg)};
}

} // namespace

// Six keys of a switch go straight to the continuation. Their edges leave the
// same block for the same block, so they share one return block, with the
// switch's line and SourceBlock, and the region is charged for that one return
// beside the returns of the two cold cases.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       SwitchKeysThatLeaveTheRegionShareOneReturn) {
  const auto code = coldSwitchCfg(
      "  (switch v0 (:r0 :r1 :r2 :r3 :r4 :r5 :case6))\n" +
      switchCase("", 2, "def") + switchCase("  (:case6 6)\n", 3, "cc") +
      "  (:r0 0)\n  (:r1 1)\n  (:r2 2)\n  (:r3 3)\n  (:r4 4)\n  (:r5 5)\n");
  const auto r = switchReturns(code);
  EXPECT_EQ(r.emitted, 3u);
  EXPECT_EQ(r.charged_beyond_one, static_cast<int64_t>(r.emitted - 1));
}

// A switch whose many cases each run code of their own before the
// continuation: every case block leaves by its own edge, so each gets a return
// block, and the charge is one return per case block. Counting them is one
// pass over the region's exit edges.
TEST_F(MethodSplitterRegionMultiBlockNoLiveOutTest,
       ManyCasesEndingInDistinctCodeAreChargedOneReturnEach) {
  constexpr int kCases = 128;
  std::string targets;
  std::string cases = switchCase("", 2, "def");
  for (int i = 0; i < kCases; i++) {
    targets += " :c" + std::to_string(i);
    cases += switchCase(
        "  (:c" + std::to_string(i) + " " + std::to_string(i) + ")\n", 10 + i,
        "case" + std::to_string(i));
  }
  const auto r = switchReturns(
      coldSwitchCfg("  (switch v0 (" + targets.substr(1) + "))\n" + cases));
  EXPECT_EQ(r.emitted, static_cast<size_t>(kCases + 1));
  EXPECT_EQ(r.charged_beyond_one, static_cast<int64_t>(r.emitted - 1));
}
