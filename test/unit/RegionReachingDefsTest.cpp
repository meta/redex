/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionReachingDefs.h"

#include <deque>
#include <gtest/gtest.h>

#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexTest.h"

using namespace method_splitting_impl;

namespace {

struct RegionReachingDefsTest : public RedexTest {
  std::unique_ptr<IRCode> m_code;

  // Every fixture puts its `load-param`s in the CFG's entry block, which
  // branches to `:rejoin` on `v15` and falls through to `:region`. This mirrors
  // real code: the host writes the parameters outside the region, and the host
  // can bypass the region to reach the continuation. It also matters: a
  // `load-param` inside the region would itself overwrite the value the
  // analysis starts from. The bypass keeps `:rejoin` a block of its own.
  cfg::ControlFlowGraph& build(const std::string& body) {
    m_code = assembler::ircode_from_string("(" + body + R"(
      (:rejoin)
      (return-void)
    ))");
    m_code->build_cfg();
    return m_code->cfg();
  }

  static cfg::Block* rejoin(cfg::ControlFlowGraph& cfg) {
    auto* e = cfg.get_succ_edge_of_type(cfg.entry_block(), cfg::EDGE_BRANCH);
    EXPECT_NE(e, nullptr) << "the parameter block must branch to the rejoin";
    return e->target();
  }

  static cfg::Block* region_entry(cfg::ControlFlowGraph& cfg) {
    auto* e = cfg.get_succ_edge_of_type(cfg.entry_block(), cfg::EDGE_GOTO);
    EXPECT_NE(e, nullptr) << "the parameter block must fall through to the "
                             "region entry";
    return e->target();
  }

  // The region: everything except the parameter block, the continuation
  // `:rejoin` and the CFG's synthetic exit block.
  static std::vector<cfg::Block*> region_blocks(cfg::ControlFlowGraph& cfg) {
    std::vector<cfg::Block*> blocks;
    for (auto* b : cfg.blocks()) {
      if (b != cfg.entry_block() && b != cfg.exit_block() && b != rejoin(cfg)) {
        blocks.push_back(b);
      }
    }
    return blocks;
  }

  // The analysis, asked about the continuation `:rejoin`.
  struct AtRejoin {
    RegionReachingDefs rrd;
    cfg::Block* exit;
    // Kept here, so its sets outlive the expression that reads them.
    const RegionReachingDefs::ExitDefs& defs_at(reg_t reg) {
      return kept.emplace_back(rrd.defs_at(exit, reg));
    }
    std::deque<RegionReachingDefs::ExitDefs> kept;
  };

  static AtRejoin analyze(cfg::ControlFlowGraph& cfg,
                          const UnorderedSet<reg_t>& regs) {
    auto rrd =
        RegionReachingDefs::make(region_blocks(cfg), region_entry(cfg), regs);
    always_assert(rrd.has_value());
    return {std::move(*rrd), rejoin(cfg), {}};
  }
};

} // namespace

// A definition that a later one on the same path overwrites does not reach the
// continuation.
TEST_F(RegionReachingDefsTest, OverwrittenWriterDoesNotReach) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (const v1 1)
      (if-eqz v0 :second)
      (const v1 2)
      (:second)
      (const v1 3)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {1});
  const auto& defs = rrd.defs_at(1);
  ASSERT_EQ(defs.writers.size(), 1u);
  EXPECT_EQ((*unordered_any(defs.writers))->get_literal(), 3);
}

// A copy is a write: the move is the instruction that wrote v1.
TEST_F(RegionReachingDefsTest, CopyThroughMove) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (move-object v1 v0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0, 1});
  ASSERT_EQ(rrd.defs_at(1).writers.size(), 1u);
  EXPECT_EQ((*unordered_any(rrd.defs_at(1).writers))->opcode(),
            OPCODE_MOVE_OBJECT);
}

// A wide write occupies its register pair, so it also overwrites an earlier
// write of its high half.
TEST_F(RegionReachingDefsTest, WideWriteOverwritesItsHighHalf) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (const v2 7)
      (const-wide v1 0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {1, 2});
  const auto& high = rrd.defs_at(2);
  ASSERT_EQ(high.writers.size(), 1u);
  EXPECT_EQ((*unordered_any(high.writers))->opcode(), OPCODE_CONST_WIDE);
}

// A region that control can enter at a block other than its entry cannot be
// answered soundly: the state at that block is not the one the analysis starts
// from at the entry. Silently dropping the edge would UNDER-report, which is
// the direction that miscompiles. So the analysis refuses such a region, and
// the caller drops the candidate.
TEST_F(RegionReachingDefsTest, MultiEntryRegionIsRefused) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v1)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (if-eqz v1 :second)
      (const v2 0)
      (:second)
      (const v3 0)
      (goto :rejoin)
  )");
  // First take the region to be the `:second` block alone. It has two
  // predecessors: the region entry, which branches to it, and the
  // `const v2 0` block, which falls through to it.
  cfg::Block* second = nullptr;
  for (auto* b : region_blocks(cfg)) {
    if (b->preds().size() > 1) {
      second = b;
    }
  }
  ASSERT_NE(second, nullptr) << "fixture no longer has a merge block";
  std::vector<cfg::Block*> region{second};
  // `second` IS the entry of this one-block region, so it is accepted; the
  // refusal is for a NON-entry block with an outside predecessor.
  EXPECT_TRUE(RegionReachingDefs::make(region, second, {0}).has_value());

  auto* entry = region_entry(cfg);
  std::vector<cfg::Block*> two{entry, second};
  ASSERT_EQ(second->preds().size(), 2u)
      << "fixture no longer gives the merge block an edge from outside the "
         "two-block region";
  // Now `second` is a NON-entry region block, and its predecessor, the
  // `const v2 0` block, is not in the region.
  EXPECT_FALSE(RegionReachingDefs::make(two, entry, {0}).has_value());
}

// A region that holds a `load-param` is refused: the analysis would count the
// argument as a write of the region.
TEST_F(RegionReachingDefsTest, RegionHoldingALoadParamIsRefused) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (const v0 1)
      (goto :rejoin)
  )");
  std::vector<cfg::Block*> region{cfg.entry_block(), region_entry(cfg)};
  EXPECT_FALSE(
      RegionReachingDefs::make(region, cfg.entry_block(), {0}).has_value());
}

// One analysis answers every exit, each by the paths that leave for it: a
// register written only on the way to one exit has that writer there and none
// at the other.
TEST_F(RegionReachingDefsTest, EachExitSeesThePathsThatLeaveForIt) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v1)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (if-eqz v1 :other)
      (const v0 7)
      (goto :rejoin)
      (:other)
      (sput v1 "LFoo;.f:I")
      (return-void)
  )");
  auto* entry = region_entry(cfg);
  cfg::Block* other = nullptr;
  std::vector<cfg::Block*> region;
  for (auto* b : region_blocks(cfg)) {
    if (b->branchingness() == opcode::BRANCH_RETURN) {
      other = b;
    } else {
      region.push_back(b);
    }
  }
  ASSERT_NE(other, nullptr) << "fixture lost its second exit";
  auto rrd = RegionReachingDefs::make(region, entry, {0, 1});
  ASSERT_TRUE(rrd.has_value());
  EXPECT_EQ(rrd->defs_at(rejoin(cfg), 0).writers.size(), 1u);
  EXPECT_TRUE(rrd->defs_at(other, 0).writers.empty());
}
