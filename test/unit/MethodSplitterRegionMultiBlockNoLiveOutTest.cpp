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
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  // There is no real continuation to jump back to, and the candidate is
  // refused.
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_NoRejoin], 1u)
      << mt::describeSelection(res);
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
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_LeavesBeforeRejoin],
      1u)
      << mt::describeSelection(res);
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
    InvertedIf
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
    }
    s += "  (:rejoin)\n";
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
  // reaches the folded block by a branch edge.
  struct Row {
    Exits exits;
    size_t emitted;
    size_t kept;
  };
  const std::vector<Row> rows{
      {Exits::BranchAndFallThrough, 2, 1},
      {Exits::TwoGotos, 2, 2},
      {Exits::TwoGotosSharingATail, 2, 1},
      {Exits::InvertedIf, 2, 1},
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
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_SecondEntry],
            1u)
      << mt::describeSelection(res);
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
