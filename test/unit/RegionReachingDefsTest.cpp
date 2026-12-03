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
    bool entry_may_reach(reg_t from, reg_t to) const {
      return rrd.defs_at(exit, to).handed_in.contains(from);
    }
  };

  static AtRejoin analyze(cfg::ControlFlowGraph& cfg,
                          const UnorderedSet<reg_t>& regs) {
    auto rrd =
        RegionReachingDefs::make(region_blocks(cfg), region_entry(cfg), regs);
    always_assert(rrd.has_value());
    return {std::move(*rrd), rejoin(cfg), {}};
  }

  static bool flows(cfg::ControlFlowGraph& cfg, reg_t from, reg_t to) {
    return analyze(cfg, {from, to}).entry_may_reach(from, to);
  }
};

} // namespace

// A path that never writes the result register leaves the parameter's value in
// it.
TEST_F(RegionReachingDefsTest, PassThroughWhenNotWrittenOnEveryPath) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (if-eqz v0 :rejoin)
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0});
  EXPECT_TRUE(rrd.entry_may_reach(0, 0));
  ASSERT_EQ(rrd.defs_at(0).writers.size(), 1u);
  EXPECT_EQ((*unordered_any(rrd.defs_at(0).writers))->opcode(),
            IOPCODE_MOVE_RESULT_PSEUDO_OBJECT);
  // The value the move-result reads is the `new-instance`'s.
  ASSERT_EQ(rrd.defs_at(0).producers.size(), 1u);
  EXPECT_EQ((*unordered_any(rrd.defs_at(0).producers))->opcode(),
            OPCODE_NEW_INSTANCE);
}

// Every path writes it, so the caller's value cannot come back out.
TEST_F(RegionReachingDefsTest, NoFlowWhenWrittenOnEveryPath) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0});
  EXPECT_FALSE(rrd.entry_may_reach(0, 0));
}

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
  EXPECT_FALSE(rrd.entry_may_reach(1, 1));
  ASSERT_EQ(defs.writers.size(), 1u);
  EXPECT_EQ((*unordered_any(defs.writers))->get_literal(), 3);
  EXPECT_EQ(defs.producers, defs.writers);
}

// A copy passes the value on: v1 holds v0's value at the exit, and the move is
// the instruction that wrote it.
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
  EXPECT_TRUE(rrd.entry_may_reach(0, 1));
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

// A check-cast keeps the object's identity but gives the value a refined static
// type. Only copies that keep the static type carry the argument, so the
// parameter type must stop at the cast.
TEST_F(RegionReachingDefsTest, CheckCastDefinesRefinedValue) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (goto :rejoin)
  )");
  EXPECT_FALSE(flows(cfg, 0, 1));
}

// A `move-result-pseudo` after a value-CREATING producer such as `iget` starts
// a new value, so the entry value does not flow through it.
TEST_F(RegionReachingDefsTest, NoFlowThroughIgetPseudo) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (iget-object v0 "LFoo;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (goto :rejoin)
  )");
  EXPECT_FALSE(flows(cfg, 0, 1));
}

// A register read before it is written is live at the entry, yet every path
// overwrites it, so the argument does not reach the exit.
TEST_F(RegionReachingDefsTest, ReadBeforeWriteIsNotPassThrough) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (add-int v1 v0 v0)
      (int-to-byte v0 v1)
      (goto :rejoin)
  )");
  EXPECT_FALSE(flows(cfg, 0, 0));
}

// An accumulator writes its own register on every path, so the argument must
// not be reported at the exit. Reporting it would refuse every
// read-modify-write.
TEST_F(RegionReachingDefsTest, AccumulatorIsNotPassThrough) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (const v1 1)
      (add-int v0 v0 v1)
      (goto :rejoin)
  )");
  EXPECT_FALSE(flows(cfg, 0, 0));
}

// Through the back edge, both the entry value and the loop's write reach the
// loop header. On the path that leaves before the first write, v0 still holds
// the entry value.
TEST_F(RegionReachingDefsTest, BackEdgeKeepsEntryValueLive) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v1)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (:loop)
      (if-eqz v1 :rejoin)
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (goto :loop)
  )");
  auto rrd = analyze(cfg, {0});
  EXPECT_TRUE(rrd.entry_may_reach(0, 0));
  EXPECT_EQ(rrd.defs_at(0).writers.size(), 1u);
}

// A value-producing may-throw opcode has no dest in Redex IR. Its result is
// written by a move-result-pseudo on the normal successor, so the catch edge
// keeps the argument while the normal edge overwrites it. This tests the IR
// form that a walk over instructions that ignores edges could mishandle.
TEST_F(RegionReachingDefsTest, ThrowEdgeKeepsEntryValueLive) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (.try_start t)
      (iget-object v0 "LFoo;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (.try_end t)
      (goto :rejoin)
      (.catch (t))
      (move-exception v1)
      (goto :rejoin)
  )");
  auto* throwing_block = region_entry(cfg);
  auto throwing_it = throwing_block->get_last_insn();
  ASSERT_NE(throwing_it, throwing_block->end());
  EXPECT_TRUE(opcode::may_throw(throwing_it->insn->opcode()));
  EXPECT_TRUE(throwing_it->insn->has_move_result_pseudo());
  EXPECT_FALSE(throwing_it->insn->has_dest());
  EXPECT_TRUE(flows(cfg, 0, 0));
}

// A wide value occupies a pair; tracking only the low half both misses values
// that flow through and misses overwrites.
TEST_F(RegionReachingDefsTest, WidePairIsTrackedAsAPair) {
  auto& cfg = build(R"(
      (load-param-wide v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (move-wide v2 v0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0, 2, 3});
  EXPECT_TRUE(rrd.entry_may_reach(0, 2));
  EXPECT_TRUE(rrd.entry_may_reach(0, 3));
}

// A path that leaves the region and comes back is not a path through the SPLIT,
// so values must not flow along it. The region is the entry block alone, which
// copies v2 into v1 and leaves. The block outside it copies v0 into v2 and
// jumps back to the entry, so following that path would carry v0's value into
// v1 on the second pass; inside the region v1 only ever receives v2's argument
// value.
TEST_F(RegionReachingDefsTest, FlowDoesNotTravelOutsideTheRegion) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v2)
      (load-param v3)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (move v1 v2)
      (if-eqz v3 :rejoin)
      (move v2 v0)
      (goto :region)
  )");
  auto* entry = region_entry(cfg);
  std::vector<cfg::Block*> region{entry};
  // Every edge from outside into the region targets the entry: one from the
  // parameter block and the back edge from the outside block.
  ASSERT_EQ(entry->preds().size(), 2u)
      << "fixture no longer re-enters the region from outside it";
  auto rrd = RegionReachingDefs::make(region, entry, {0, 1, 2});
  ASSERT_TRUE(rrd.has_value());
  EXPECT_FALSE(rrd->defs_at(rejoin(cfg), 1).handed_in.contains(0));
  EXPECT_TRUE(rrd->defs_at(rejoin(cfg), 1).handed_in.contains(2));
}

// Whether `producers` holds a `move-exception`.
static bool holds_caught_exception(
    const UnorderedSet<const IRInstruction*>& producers) {
  return unordered_any_of(producers, [](const IRInstruction* insn) {
    return insn->opcode() == OPCODE_MOVE_EXCEPTION;
  });
}

// A caught exception at the exit is a value the region produced: the
// `move-exception` that caught it is among the producers of the register it
// was caught into and of every copy of it.
TEST_F(RegionReachingDefsTest, CaughtExceptionIsAProducer) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (.try_start t)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end t)
      (goto :rejoin)
      (.catch (t))
      (move-exception v1)
      (move-object v2 v1)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0, 1, 2});
  EXPECT_TRUE(holds_caught_exception(rrd.defs_at(1).producers));
  EXPECT_TRUE(holds_caught_exception(rrd.defs_at(2).producers));
  EXPECT_FALSE(holds_caught_exception(rrd.defs_at(0).producers));
}

// A caught exception that a later write replaces before the continuation is not
// in the register when the split returns.
TEST_F(RegionReachingDefsTest, OverwrittenExceptionIsNoProducer) {
  auto& cfg = build(R"(
      (load-param-object v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (.try_start t)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end t)
      (goto :rejoin)
      (.catch (t))
      (move-exception v1)
      (const v1 0)
      (goto :rejoin)
  )");
  EXPECT_FALSE(holds_caught_exception(analyze(cfg, {1}).defs_at(1).producers));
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

// The producers the register's value comes from: a copy is replaced by what its
// source held, and an argument is not one of them.
TEST_F(RegionReachingDefsTest, ProducersPeelCopies) {
  auto& cfg = build(R"(
      (load-param v0)
      (load-param v15)
      (if-eqz v15 :rejoin)
      (:region)
      (if-eqz v0 :copy_param)
      (const v1 7)
      (move v2 v1)
      (goto :rejoin)
      (:copy_param)
      (move v2 v0)
      (goto :rejoin)
  )");
  auto rrd = analyze(cfg, {0, 2});
  const auto& defs = rrd.defs_at(2);
  EXPECT_EQ(defs.writers.size(), 2u);
  ASSERT_EQ(defs.producers.size(), 1u);
  EXPECT_EQ((*unordered_any(defs.producers))->opcode(), OPCODE_CONST);
  EXPECT_TRUE(rrd.entry_may_reach(0, 2));
}

// One analysis answers every exit, each by the paths that leave for it: a
// register written only on the way to one exit holds the region's value there
// and the argument at the other.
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
  EXPECT_FALSE(rrd->defs_at(rejoin(cfg), 0).handed_in.contains(0));
  EXPECT_TRUE(rrd->defs_at(other, 0).writers.empty());
  EXPECT_TRUE(rrd->defs_at(other, 0).handed_in.contains(0));
}
