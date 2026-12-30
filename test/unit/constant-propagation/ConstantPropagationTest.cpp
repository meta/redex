/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ConstantPropagationAnalysis.h"
#include "SignedConstantDomain.h"

#include <map>

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "ConstantPropagationTestUtil.h"
#include "CppUtil.h"
#include "Creators.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "RedexContext.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "SourceBlocks.h"

using ::testing::AnyNumber;
using ::testing::AtLeast;
using ::testing::Return;

TEST_F(ConstantPropagationTest, SourceBlockTargetMutating) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (.src_block "LTail;.duplication:(I)V" 0 (1.0 1.0))
     (if-eqz v0 :nine)
     (.src_block "LTail;.duplication:(I)V" 1 (0 0))
     (move-object v0 v1)
     (:two)
     (.src_block "LTail;.duplication:(I)V" 2 (1.0 1.0))
     (if-nez v0 :end2)
     (:end1)
     (.src_block "LTail;.duplication:(I)V" 3 (1.0 1.0))
     (return v0)
     (:end2)
     (.src_block "LTail;.duplication:(I)V" 4 (0 0))
     (add-int v0 v0 v1)
     (return v0)
     (:nine)
     (.src_block "LTail;.duplication:(I)V" 5 (1.0 1.0))
     (goto :two)
    )
  )");

  code->build_cfg();

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::All);

  code->build_cfg();

  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      if (sb->id == 2) {
        auto value = sb->get_at(0);
        ASSERT_TRUE(value);
        ASSERT_EQ(value->val, 0);
        ASSERT_EQ(value->appear100, 0);
      }
    }
  }
}

// Runs constant propagation on `code_str` and returns each remaining source
// block's first value by id
std::map<uint32_t, float> dead_branch_counts(const std::string& code_str,
                                             bool counts) {
  g_redex->preserve_count_integrity = counts;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto code = assembler::ircode_from_string(code_str);
  ConstantPropagationTest::do_const_prop(code.get());
  code->build_cfg();
  std::map<uint32_t, float> res;
  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      res[sb->id] = sb->get_val(0).value_or(-1.0f);
    }
  }
  return res;
}

// The profile has 2 of the branch's 10 executions take the edge constant
// propagation proves dead. All 10 now take the other edge, so its block gets
// all of them; the join already counted the 2.
TEST_F(ConstantPropagationTest, DeadBranchCountMovesToKeptSuccessor) {
  const std::string code = R"(
    (
     (load-param v0)
     (.src_block "LDead;.f:(I)V" 0 (10.0 1.0))
     (const v1 1)
     (if-eqz v1 :dead)
     (.src_block "LDead;.f:(I)V" 1 (8.0 1.0))
     (invoke-static (v0) "LDead;.kept:(I)V")
     (:join)
     (.src_block "LDead;.f:(I)V" 2 (10.0 1.0))
     (return-void)
     (:dead)
     (.src_block "LDead;.f:(I)V" 3 (2.0 1.0))
     (invoke-static (v0) "LDead;.dead:(I)V")
     (goto :join)
    )
  )";
  auto counts = dead_branch_counts(code, /* counts */ true);
  EXPECT_EQ(counts.at(1), 10.0f);
  EXPECT_EQ(counts.at(2), 10.0f);
  EXPECT_EQ(counts.count(3), 0u);
  // Coverage values are left alone
  EXPECT_EQ(dead_branch_counts(code, /* counts */ false).at(1), 8.0f);
}

// The deleted edge leads out of the method, so the paths never rejoin, and
// the block after the kept one already reads the branch's 10 although only
// the kept block's 4 reach it. It already counts the executions that move, so
// it stays at 10 rather than growing to 25.
TEST_F(ConstantPropagationTest, DeadBranchCountRaisesNoBlockAboveTheBranch) {
  auto counts = dead_branch_counts(R"(
    (
     (load-param v0)
     (.src_block "LDead;.h:(I)V" 0 (10.0 1.0))
     (const v1 1)
     (if-eqz v1 :dead)
     (.src_block "LDead;.h:(I)V" 1 (4.0 1.0))
     (invoke-static (v0) "LDead;.kept:(I)V")
     (.src_block "LDead;.h:(I)V" 2 (10.0 1.0))
     (return-void)
     (:dead)
     (.src_block "LDead;.h:(I)V" 3 (6.0 1.0))
     (const v2 0)
     (throw v2)
    )
  )",
                                   /* counts */ true);
  EXPECT_EQ(counts.at(1), 10.0f);
  EXPECT_EQ(counts.at(2), 10.0f);
}

// The kept block also runs from elsewhere, so which share of its count came
// from the branch is unknown, and it is left alone.
TEST_F(ConstantPropagationTest, DeadBranchCountStaysWhenKeptHasOtherInflow) {
  auto counts = dead_branch_counts(R"(
    (
     (load-param v0)
     (const v1 1)
     (.src_block "LDead;.g:(I)V" 0 (10.0 1.0))
     (if-eqz v0 :other)
     (.src_block "LDead;.g:(I)V" 1 (6.0 1.0))
     (if-eqz v1 :dead)
     (:kept)
     (.src_block "LDead;.g:(I)V" 2 (8.0 1.0))
     (return-void)
     (:other)
     (.src_block "LDead;.g:(I)V" 3 (4.0 1.0))
     (invoke-static (v0) "LDead;.other:(I)V")
     (goto :kept)
     (:dead)
     (.src_block "LDead;.g:(I)V" 4 (2.0 1.0))
     (return-void)
    )
  )",
                                   /* counts */ true);
  EXPECT_EQ(counts.at(2), 8.0f);
}

namespace {

// Runs constant propagation on `code_str`, whose source blocks are coverage,
// and returns each remaining source block's first appearance by id, or -1
// where it is unknown
std::map<uint32_t, float> coverage_appear100s(const std::string& code_str) {
  auto code = assembler::ircode_from_string(code_str);
  ConstantPropagationTest::do_const_prop(code.get());
  code->build_cfg();
  std::map<uint32_t, float> res;
  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      res[sb->id] = sb->get_appear100(0).value_or(-1.0f);
    }
  }
  return res;
}

// `v1` is 1, so the edge to `:chain` is dead, and nothing else reaches
// `:chain`. `:join` then runs only after `:other`, which appears in 10% of the
// traces, and `:hot`, which only `:join` reaches, only after `:join`.
std::map<uint32_t, float> appear100s_after_dead_branch_cuts_off_join() {
  return coverage_appear100s(R"(
    (
     (load-param v0)
     (.src_block "LDead;.j:(I)V" 0 (1.0 100.0))
     (const v1 1)
     (if-eqz v0 :other)
     (.src_block "LDead;.j:(I)V" 1 (1.0 100.0))
     (if-eqz v1 :chain)
     (:exit)
     (.src_block "LDead;.j:(I)V" 2 (1.0 100.0))
     (return-void)
     (:chain)
     (.src_block "LDead;.j:(I)V" 3 (1.0 30.0))
     (invoke-static (v0) "LDead;.chain:(I)V")
     (:join)
     (.src_block "LDead;.j:(I)V" 4 (1.0 30.0))
     (invoke-static () "LDead;.cond:()Z")
     (move-result v2)
     (if-eqz v2 :exit)
     (:hot)
     (.src_block "LDead;.j:(I)V" 5 (1.0 30.0))
     (invoke-static (v0) "LDead;.hot:(I)V")
     (goto :exit)
     (:other)
     (.src_block "LDead;.j:(I)V" 6 (1.0 10.0))
     (invoke-static (v0) "LDead;.other:(I)V")
     (goto :join)
    )
  )");
}

// `v1` is 1, so the edge from the branch to `:join` is dead, and `:join` keeps
// only the inflow of `:b`, whose value is `b_val`. Returns `:join`'s appearance
// afterwards.
float join_appear100_after_dead_edge(const std::string& b_val) {
  return coverage_appear100s(R"(
    (
     (load-param v0)
     (.src_block "LDead;.k:(I)V" 0 (1.0 100.0))
     (const v1 1)
     (if-eqz v0 :b)
     (.src_block "LDead;.k:(I)V" 1 (1.0 100.0))
     (if-eqz v1 :join)
     (.src_block "LDead;.k:(I)V" 2 (1.0 100.0))
     (return-void)
     (:b)
     (.src_block "LDead;.k:(I)V" 3 )" +
                             b_val + R"()
     (invoke-static (v0) "LDead;.b:(I)V")
     (:join)
     (.src_block "LDead;.k:(I)V" 4 (1.0 60.0))
     (return-void)
    )
  )")
      .at(4);
}

} // namespace

TEST_F(ConstantPropagationTest, DeadBranchBoundsBlocksThatLostTheirInflow) {
  auto appear100s = appear100s_after_dead_branch_cuts_off_join();
  EXPECT_EQ(appear100s.count(3), 0u);
  EXPECT_EQ(appear100s.at(4), 10.0f);
  EXPECT_EQ(appear100s.at(5), 10.0f);
  // `:exit` keeps the inflow of the branch's other edge
  EXPECT_EQ(appear100s.at(2), 100.0f);
}

// With `disable_violation_fixes` set, the blocks keep their values, as before.
TEST_F(ConstantPropagationTest, DeadBranchBoundsNothingWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto appear100s = appear100s_after_dead_branch_cuts_off_join();
  EXPECT_EQ(appear100s.at(4), 30.0f);
  EXPECT_EQ(appear100s.at(5), 30.0f);
}

TEST_F(ConstantPropagationTest, DeadBranchBoundsTargetOfTheDeadEdge) {
  EXPECT_EQ(join_appear100_after_dead_edge("(1.0 20.0)"), 20.0f);
}

// A predecessor whose value is unknown may hand `:join` any number of runs.
TEST_F(ConstantPropagationTest, DeadBranchKeepsTargetWithUnknownPredecessor) {
  EXPECT_EQ(join_appear100_after_dead_edge("()"), 60.0f);
}

namespace {

// With count-preserving source blocks, forwarding a branch past a block takes
// from that block only the executions the moved edge brought. The entry block
// `:head` also runs once per call, which no edge carries: of its 5
// executions, 2 are calls and 3 come back over the loop's back edge from
// `:latch`. Forwarding that back edge past `:head` (it re-sets `v0`, so the
// `if-nez` in `:loop` is decided) must leave the 2 calls on `:head`.
//
// This is what d8, keeping local variables, makes of
//
//   static void bar() {
//     while (true) {
//       boolean started = false;
//       while (!started) {
//         a();
//         started = true;
//       }
//       if (b()) {
//         return;
//       }
//       c();
//     }
//   }
//
// minus the leading `nop` that Redex drops on load. Returns the entry block's
// value afterwards.
SourceBlock::Val entry_after_forwarding_back_edge_past_calls() {
  auto code = assembler::ircode_from_string(R"(
    (
     (:head)
     (.src_block "LFoo;.bar:()V" 0 (5 100))
     (const v0 0)
     (:loop)
     (.src_block "LFoo;.bar:()V" 1 (10 100))
     (if-nez v0 :tail)
     (.src_block "LFoo;.bar:()V" 2 (5 100))
     (invoke-static () "LFoo;.a:()V")
     (const v0 1)
     (goto :loop)
     (:tail)
     (.src_block "LFoo;.bar:()V" 3 (5 100))
     (invoke-static () "LFoo;.b:()Z")
     (move-result v0)
     (if-eqz v0 :latch)
     (.src_block "LFoo;.bar:()V" 4 (2 100))
     (return-void)
     (:latch)
     (.src_block "LFoo;.bar:()V" 5 (3 100))
     (invoke-static () "LFoo;.c:()V")
     (goto :head)
    )
  )");

  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  always_assert(code->cfg().entry_block()->preds().empty());
  const auto* head =
      source_blocks::get_first_source_block(code->cfg().entry_block());
  always_assert(head != nullptr && head->id == 0);
  return head->get_at(0);
}

} // namespace

TEST_F(ConstantPropagationTest, ForwardingKeepsEntryBlockCallCount) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore_count_integrity{
      []() { g_redex->preserve_count_integrity = false; }};
  auto value = entry_after_forwarding_back_edge_past_calls();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 2);
}

// With `disable_violation_fixes` set, redex-all clears
// `preserve_count_integrity`, so forwarding the back edge apportions no count:
// the entry block is bounded by its predecessors like any other block, and with
// none left it reads as never run.
TEST_F(ConstantPropagationTest,
       ForwardingDropsEntryBlockCallCountWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  g_redex->preserve_count_integrity = false;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto value = entry_after_forwarding_back_edge_past_calls();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 0);
  EXPECT_EQ(value->appear100, 0);
}

namespace {

const SourceBlock* find_source_block(cfg::ControlFlowGraph& cfg, uint32_t id) {
  for (auto* block : cfg.blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      if (sb->id == id) {
        return sb;
      }
    }
  }
  return nullptr;
}

// `:p1` always sets v2 to 1, so its edge into `:join` is forwarded past the
// branch to `:nz`. `:join` keeps the inflow of `:p2` (15 runs in 40% of the
// traces) and `:p3` (10 runs in 30%). Returns `:join`'s value afterwards.
SourceBlock::Val join_after_forwarding_one_of_three_preds() {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (.src_block "LFoo;.bar:(II)V" 0 (40 90))
     (if-eqz v0 :p1)
     (.src_block "LFoo;.bar:(II)V" 1 (25 70))
     (if-eqz v1 :p2)
     (.src_block "LFoo;.bar:(II)V" 2 (10 30))
     (invoke-static () "LFoo;.c:()I")
     (move-result v2)
     (goto :join)
     (:p2)
     (.src_block "LFoo;.bar:(II)V" 3 (15 40))
     (invoke-static () "LFoo;.d:()I")
     (move-result v2)
     (goto :join)
     (:p1)
     (.src_block "LFoo;.bar:(II)V" 4 (15 40))
     (invoke-static () "LFoo;.f:()V")
     (const v2 1)
     (:join)
     (.src_block "LFoo;.bar:(II)V" 5 (40 90))
     (if-eqz v2 :z)
     (:nz)
     (.src_block "LFoo;.bar:(II)V" 6 (30 80))
     (invoke-static () "LFoo;.e:()V")
     (return-void)
     (:z)
     (.src_block "LFoo;.bar:(II)V" 7 (10 30))
     (return-void)
    )
  )");

  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  const auto* join = find_source_block(code->cfg(), 5);
  always_assert(join != nullptr);
  return join->get_at(0);
}

} // namespace

// `:join` can run as often as its two remaining predecessors together, and
// appear in as many runs as both together (capped at 100), so it is bounded by
// their sum, not by the larger of the two.
TEST_F(ConstantPropagationTest, SourceBlockBoundedBySumOfRemainingPreds) {
  auto value = join_after_forwarding_one_of_three_preds();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 25);
  EXPECT_EQ(value->appear100, 70);
}

// With `disable_violation_fixes` set, the larger remaining predecessor bounds
// `:join`, as before the sum.
TEST_F(ConstantPropagationTest,
       SourceBlockBoundedByLargestRemainingPredWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto value = join_after_forwarding_one_of_three_preds();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 15);
  EXPECT_EQ(value->appear100, 40);
}

// `:sw` reaches `:join` over two switch cases, and `:p1` always sets v2 to 1,
// so its edge into `:join` is forwarded past the branch to `:nz`. `:join` then
// runs at most once per run of `:sw`: a block hands control to one successor
// per execution, however many of its edges lead to the same block.
TEST_F(ConstantPropagationTest, SourceBlockCountsEachPredecessorOnce) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (.src_block "LFoo;.bar:(II)V" 0 (20 100))
     (if-eqz v0 :p1)
     (:sw)
     (.src_block "LFoo;.bar:(II)V" 1 (10 50))
     (invoke-static () "LFoo;.c:()I")
     (move-result v2)
     (switch v1 (:a :b))
     (.src_block "LFoo;.bar:(II)V" 2 (0 0))
     (return-void)
     (:p1)
     (.src_block "LFoo;.bar:(II)V" 3 (10 50))
     (const v2 1)
     (goto :join)
     (:a 0)
     (:b 1)
     (:join)
     (.src_block "LFoo;.bar:(II)V" 4 (20 100))
     (if-eqz v2 :z)
     (:nz)
     (.src_block "LFoo;.bar:(II)V" 5 (20 100))
     (return-void)
     (:z)
     (.src_block "LFoo;.bar:(II)V" 6 (0 0))
     (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  const auto* join = find_source_block(code->cfg(), 4);
  ASSERT_NE(join, nullptr);
  auto value = join->get_at(0);
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 10);
  EXPECT_EQ(value->appear100, 50);
}

namespace {

// `:pf` always sets v2 to 1, so its edge into `:join` is forwarded past the
// branch to `:nz`, which leaves `:pk` as the only predecessor of `:join`. `:nz`
// reads v2, so the entry block's edge cannot skip `:pf` too. The arguments are
// the values of `:pf`, `:pk` and `:join`, written as in `.src_block`. Returns
// `:join`'s source block afterwards.
std::unique_ptr<SourceBlock> join_after_forwarding(
    const std::string& pf_vals,
    const std::string& pk_vals,
    const std::string& join_vals) {
  auto code = assembler::ircode_from_string(
      R"((
        (load-param v0)
        (.src_block "LFoo;.bar:(I)V" 0 (10 100) (10 100))
        (if-eqz v0 :pf)
        (.src_block "LFoo;.bar:(I)V" 1 )" +
      pk_vals + R"()
        (invoke-static () "LFoo;.c:()I")
        (move-result v2)
        (goto :join)
        (:pf)
        (.src_block "LFoo;.bar:(I)V" 2 )" +
      pf_vals + R"()
        (const v2 1)
        (:join)
        (.src_block "LFoo;.bar:(I)V" 3 )" +
      join_vals + R"()
        (if-eqz v2 :z)
        (:nz)
        (.src_block "LFoo;.bar:(I)V" 4 (10 100) (10 100))
        (invoke-static (v2) "LFoo;.e:(I)V")
        (return-void)
        (:z)
        (.src_block "LFoo;.bar:(I)V" 5 (0 0) (0 0))
        (return-void)
      ))");

  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  for (auto* block : code->cfg().blocks()) {
    auto sbs = source_blocks::gather_source_blocks(block);
    auto it = std::find_if(sbs.begin(), sbs.end(),
                           [](const SourceBlock* sb) { return sb->id == 3; });
    if (it == sbs.end()) {
      continue;
    }
    // The edge from `:pf` was forwarded, and `:pk` is all that is left: it is
    // `:join`'s only predecessor, or the CFG merged the two.
    if (it == sbs.begin()) {
      always_assert(block->preds().size() == 1);
      const auto* pred_sb =
          source_blocks::get_last_source_block(block->preds().front()->src());
      always_assert(pred_sb != nullptr && pred_sb->id == 1);
    } else {
      always_assert((*std::prev(it))->id == 1);
    }
    return std::make_unique<SourceBlock>(**it);
  }
  not_reached();
}

} // namespace

// `:pf` has an unknown value, so the 10 runs of `:join` may all have come from
// it, and forwarding its edge may take them all away. `:join` is bounded by
// what `:pk`, its only remaining predecessor, can send it.
TEST_F(ConstantPropagationTest,
       SourceBlockBoundedAfterForwardingPredWithUnknownValue) {
  auto join =
      join_after_forwarding("() ()", "(3 40) (3 40)", "(10 100) (10 100)");
  for (size_t i = 0; i != 2; ++i) {
    auto value = join->get_at(i);
    ASSERT_TRUE(value);
    EXPECT_EQ(value->val, 3);
    EXPECT_EQ(value->appear100, 40);
  }
}

// `:pf` is known never to have run, so no execution took the forwarded edge,
// and `:join` keeps its count.
TEST_F(ConstantPropagationTest, SourceBlockKeptAfterForwardingPredNeverRun) {
  auto join = join_after_forwarding("(0 0) (0 0)", "(3 40) (3 40)",
                                    "(10 100) (10 100)");
  for (size_t i = 0; i != 2; ++i) {
    auto value = join->get_at(i);
    ASSERT_TRUE(value);
    EXPECT_EQ(value->val, 10);
    EXPECT_EQ(value->appear100, 100);
  }
}

// `:pf` ran, so `:join` is bounded by what `:pk` can send it.
TEST_F(ConstantPropagationTest, SourceBlockBoundedAfterForwardingPredThatRan) {
  auto join = join_after_forwarding("(7 60) (7 60)", "(3 40) (3 40)",
                                    "(10 100) (10 100)");
  for (size_t i = 0; i != 2; ++i) {
    auto value = join->get_at(i);
    ASSERT_TRUE(value);
    EXPECT_EQ(value->val, 3);
    EXPECT_EQ(value->appear100, 40);
  }
}

// The remaining predecessor `:pk` has no known value either, so nothing bounds
// `:join`: it keeps its known count, and its unknown value stays unknown.
TEST_F(ConstantPropagationTest,
       SourceBlockNotBoundedByRemainingPredWithUnknownValue) {
  auto join = join_after_forwarding("() ()", "() (3 40)", "(10 100) ()");
  auto known = join->get_at(0);
  ASSERT_TRUE(known);
  EXPECT_EQ(known->val, 10);
  EXPECT_EQ(known->appear100, 100);
  EXPECT_FALSE(join->get_at(1));
}

// Interactions are bounded separately: in the first, `:pf` is unknown and
// `:join` is bounded by `:pk`; in the second, `:pf` never ran, and `:join`,
// already within what `:pk` sends it, keeps its count.
TEST_F(ConstantPropagationTest,
       SourceBlockBoundedAfterForwardingPredUnknownInOneInteraction) {
  auto join =
      join_after_forwarding("() (0 0)", "(3 40) (5 50)", "(10 100) (5 50)");
  auto first = join->get_at(0);
  ASSERT_TRUE(first);
  EXPECT_EQ(first->val, 3);
  EXPECT_EQ(first->appear100, 40);
  auto second = join->get_at(1);
  ASSERT_TRUE(second);
  EXPECT_EQ(second->val, 5);
  EXPECT_EQ(second->appear100, 50);
}

// `:pf` has a value for the first interaction only. A missing interaction
// shows nothing about the forwarded edge, so `:join` is bounded by `:pk` in
// the second interaction too.
TEST_F(ConstantPropagationTest,
       SourceBlockBoundedAfterForwardingPredWithFewerInteractions) {
  auto join = join_after_forwarding("(0 0)", "(3 40) (5 50)", "(3 40) (9 90)");
  auto first = join->get_at(0);
  ASSERT_TRUE(first);
  EXPECT_EQ(first->val, 3);
  EXPECT_EQ(first->appear100, 40);
  auto second = join->get_at(1);
  ASSERT_TRUE(second);
  EXPECT_EQ(second->val, 5);
  EXPECT_EQ(second->appear100, 50);
}

// With `disable_violation_fixes` set, the skipped blocks are bounded only
// when the forwarded predecessor is known to have run.
TEST_F(ConstantPropagationTest,
       SourceBlockKeptAfterForwardingPredWithUnknownValueWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto join =
      join_after_forwarding("() ()", "(3 40) (3 40)", "(10 100) (10 100)");
  for (size_t i = 0; i != 2; ++i) {
    auto value = join->get_at(i);
    ASSERT_TRUE(value);
    EXPECT_EQ(value->val, 10);
    EXPECT_EQ(value->appear100, 100);
  }
}

namespace {

// The entry block `:head` is also the head of a loop. Its back edge from
// `:tail` is forwarded to `:body`, which leaves the entry block with no
// predecessors. Returns the entry block's value afterwards.
SourceBlock::Val entry_after_forwarding_its_back_edge() {
  auto code = assembler::ircode_from_string(R"(
    (
     (:head)
     (.src_block "LFoo;.bar:()V" 0 (3 100))
     (const v0 0)
     (:loop)
     (.src_block "LFoo;.bar:()V" 1 (6 100))
     (if-nez v0 :tail)
     (:body)
     (.src_block "LFoo;.bar:()V" 2 (3 100))
     (invoke-static () "LFoo;.a:()V")
     (const v0 1)
     (goto :loop)
     (:tail)
     (.src_block "LFoo;.bar:()V" 3 (3 100))
     (invoke-static () "LFoo;.b:()Z")
     (move-result v1)
     (if-eqz v1 :head)
     (.src_block "LFoo;.bar:()V" 4 (1 100))
     (return-void)
    )
  )");

  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  always_assert(code->cfg().entry_block()->preds().empty());
  const auto* head =
      source_blocks::get_first_source_block(code->cfg().entry_block());
  always_assert(head != nullptr && head->id == 0);
  return head->get_at(0);
}

} // namespace

// The entry block still runs once per invocation, an inflow that no
// predecessor edge carries, so its values must not be bounded by those edges.
TEST_F(ConstantPropagationTest, SourceBlockEntryNotBoundedByPreds) {
  auto value = entry_after_forwarding_its_back_edge();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 3);
  EXPECT_EQ(value->appear100, 100);
}

// With `disable_violation_fixes` set, the entry block is bounded by its
// predecessors like any other block, as before: with none left, it reads as
// never run.
TEST_F(ConstantPropagationTest,
       SourceBlockEntryBoundedByPredsWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto value = entry_after_forwarding_its_back_edge();
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 0);
  EXPECT_EQ(value->appear100, 0);
}

// `x instanceof ArrayList ? (ArrayList) x : null`, then a null check. The
// branch over the cast reaches the null check only with the constant null, so
// forwarding sends it straight to the null path. Of the 10 runs of the block
// holding the branch, the 5 that take the cast go to it, so only the other 5
// leave the null check, which keeps the 5 that come through the cast.
TEST_F(ConstantPropagationTest, ForwardedBranchTakesOnlyItsOwnCount) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (.src_block "LFwd;.f:(Ljava/lang/Object;)V" 0 (10.0 1.0))
     (const v2 0)
     (instance-of v0 "Ljava/util/ArrayList;")
     (move-result-pseudo v1)
     (if-eqz v1 :join)
     (.src_block "LFwd;.f:(Ljava/lang/Object;)V" 1 (5.0 1.0))
     (move-object v2 v0)
     (check-cast v2 "Ljava/util/ArrayList;")
     (move-result-pseudo-object v2)
     (:join)
     (.src_block "LFwd;.f:(Ljava/lang/Object;)V" 2 (10.0 1.0))
     (if-eqz v2 :null)
     (.src_block "LFwd;.f:(Ljava/lang/Object;)V" 3 (5.0 1.0))
     (invoke-static () "LFwd;.nonnull:()V")
     (return-void)
     (:null)
     (.src_block "LFwd;.f:(Ljava/lang/Object;)V" 4 (5.0 1.0))
     (invoke-static () "LFwd;.isnull:()V")
     (return-void)
    )
  )");
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);
  code->build_cfg();
  std::map<uint32_t, float> counts;
  cfg::Block* join = nullptr;
  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      counts[sb->id] = sb->get_val(0).value_or(-1.0f);
      if (sb->id == 2) {
        join = block;
      }
    }
  }
  ASSERT_NE(join, nullptr);
  // The forwarding happened: the null check is only reached through the cast
  ASSERT_EQ(join->preds().size(), 1u);
  EXPECT_FLOAT_EQ(counts.at(2), 5.0f);
  EXPECT_LE(counts.at(3), counts.at(2));
}

namespace {

// An index check, as `SimpleArrayMap.keyAt` has it: the entry sets v1 to 0 and
// branches to `:join` for a negative index, and otherwise goes on to `:ok`,
// which sets v1 to 1; `:join` throws for v1 == 0. Both successors of the entry
// ran, so the counts split its 10 runs evenly between them, although the
// throwing block never ran. On the edge from the entry, v1 is 0, so forwarding
// sends that edge straight to `:throw`. Returns the values of `:ok` and `:ret`
// afterwards.
std::pair<float, float> ok_and_ret_after_forwarding_into_cold_block() {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (.src_block "LFoo;.bar:(I)V" 0 (10 100))
     (const v1 0)
     (if-ltz v0 :join)
     (:ok)
     (.src_block "LFoo;.bar:(I)V" 1 (5 100))
     (invoke-static () "LFoo;.a:()V")
     (const v1 1)
     (:join)
     (.src_block "LFoo;.bar:(I)V" 2 (10 100))
     (if-nez v1 :ret)
     (:throw)
     (.src_block "LFoo;.bar:(I)V" 3 (0 0))
     (const v2 0)
     (throw v2)
     (:ret)
     (.src_block "LFoo;.bar:(I)V" 4 (10 100))
     (return-void)
    )
  )");

  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);

  code->build_cfg();
  auto& cfg = code->cfg();
  // The entry's branch now leads to the throwing block itself
  auto* entry = cfg.entry_block();
  always_assert(entry->branchingness() == opcode::BRANCH_IF);
  auto* taken = cfg.get_succ_edge_of_type(entry, cfg::EDGE_BRANCH)->target();
  const auto* taken_sb = source_blocks::get_first_source_block(taken);
  always_assert(taken_sb != nullptr && taken_sb->id == 3);
  const auto* ok = find_source_block(cfg, 1);
  const auto* ret = find_source_block(cfg, 4);
  always_assert(ok != nullptr && ret != nullptr);
  return {ok->get_val(0).value_or(-1.0f), ret->get_val(0).value_or(-1.0f)};
}

} // namespace

// The branch's edge now leads to a block that never ran, so it carried none of
// the entry's runs: all 10 went to `:ok`, and from it to `:ret`, which `:ok`
// alone now reaches.
TEST_F(ConstantPropagationTest, ForwardedBranchIntoColdBlockLeavesItsRunsOnOk) {
  auto [ok, ret] = ok_and_ret_after_forwarding_into_cold_block();
  EXPECT_EQ(ok, 10.0f);
  EXPECT_EQ(ret, 10.0f);
}

// With `disable_violation_fixes` set, `:ok` keeps its half, as before
TEST_F(ConstantPropagationTest,
       ForwardedBranchIntoColdBlockKeepsCountsWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto [ok, ret] = ok_and_ret_after_forwarding_into_cold_block();
  EXPECT_EQ(ok, 5.0f);
  EXPECT_EQ(ret, 10.0f);
}

namespace {

// Runs constant propagation's forwarding with count-preserving source blocks
// and returns each source block's value in the first interaction, by id
std::map<uint32_t, float> counts_after_forwarding(const std::string& ir) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto code = assembler::ircode_from_string(ir);
  ConstantPropagationTest::do_const_prop(
      code.get(), cp::ConstantPrimitiveAnalyzer(), cp::Transform::Config(),
      ConstPropMode::OnlyForwardTargets);
  code->build_cfg();
  std::map<uint32_t, float> counts;
  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      counts[sb->id] = sb->get_val(0).value_or(-1.0f);
    }
  }
  return counts;
}

} // namespace

// The entry's branch reaches `:join` with v1 == 0, so forwarding sends it to
// `:throw`, which never ran: the entry's 10 runs all went to `:b1`, and `:b1`
// alone, which sets v1 by a call, still enters `:join`. Before the forwarding,
// the counts said that the branch and `:b1` brought `:join` 5 each; now `:b1`
// brings all 10, so `:join` keeps its 10, which is what `:ret` reads too.
TEST_F(ConstantPropagationTest,
       ForwardedBranchIntoColdBlockKeepsWhatTheOtherSuccessorBrings) {
  auto counts = counts_after_forwarding(R"(
    (
     (load-param v0)
     (.src_block "LFoo;.bar:(I)V" 0 (10 100))
     (const v1 0)
     (if-ltz v0 :join)
     (:b1)
     (.src_block "LFoo;.bar:(I)V" 1 (5 100))
     (invoke-static () "LFoo;.c:()I")
     (move-result v1)
     (:join)
     (.src_block "LFoo;.bar:(I)V" 2 (10 100))
     (if-nez v1 :ret)
     (:throw)
     (.src_block "LFoo;.bar:(I)V" 3 (0 0))
     (const v2 0)
     (throw v2)
     (:ret)
     (.src_block "LFoo;.bar:(I)V" 4 (10 100))
     (return-void)
    )
  )");
  EXPECT_EQ(counts.at(1), 10.0f);
  EXPECT_EQ(counts.at(2), 10.0f);
  EXPECT_EQ(counts.at(4), 10.0f);
}

// `:b`'s branch reaches `:join` with v1 == 0 and is forwarded to `:throw`,
// which never ran, so `:b`'s other successor `:k` gets `:b`'s 5. `:join` keeps
// only `:x`, which can send it no more than its own 5.
TEST_F(ConstantPropagationTest,
       ForwardedBranchIntoColdBlockBoundsSkippedBlockByRemainingInflow) {
  auto counts = counts_after_forwarding(R"(
    (
     (load-param v0)
     (load-param v3)
     (.src_block "LFoo;.bar:(II)V" 0 (10 100))
     (if-eqz v3 :x)
     (:b)
     (.src_block "LFoo;.bar:(II)V" 1 (5 100))
     (const v1 0)
     (if-ltz v0 :join)
     (:k)
     (.src_block "LFoo;.bar:(II)V" 2 (2.5 100))
     (invoke-static () "LFoo;.k:()V")
     (return-void)
     (:x)
     (.src_block "LFoo;.bar:(II)V" 3 (5 100))
     (invoke-static () "LFoo;.c:()I")
     (move-result v1)
     (:join)
     (.src_block "LFoo;.bar:(II)V" 4 (7.5 100))
     (if-nez v1 :ret)
     (:throw)
     (.src_block "LFoo;.bar:(II)V" 5 (0 0))
     (const v2 0)
     (throw v2)
     (:ret)
     (.src_block "LFoo;.bar:(II)V" 6 (7.5 100))
     (return-void)
    )
  )");
  EXPECT_EQ(counts.at(2), 5.0f);
  EXPECT_EQ(counts.at(4), 5.0f);
}

// A method handle call has no callee to resolve. The analyzers that model
// particular callees must leave it alone, and its result is unknown.
TEST_F(ConstantPropagationTest, MethodHandleCallWithBoxedAnalyzers) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 1)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(I)I")
      (move-result v2)
      (return v2)
    )
  )");
  auto expected = assembler::to_s_expr(code.get());

  cp::ImmutableAttributeAnalyzerState immut_state;
  auto string_state = cp::StringAnalyzerState::make_default();
  auto package_name_state = cp::PackageNameState::make(std::nullopt);
  cp::EnumFieldAnalyzerState enum_state;
  cp::BoxedBooleanAnalyzerState boxed_boolean_state;
  cp::ApiLevelAnalyzerState api_level_state(21);
  do_const_prop(code.get(),
                cp::ConstantPrimitiveAndBoxedAnalyzer(
                    &immut_state, &immut_state, enum_state, boxed_boolean_state,
                    &string_state, api_level_state, &package_name_state,
                    nullptr, &immut_state, nullptr, nullptr));

  EXPECT_EQ(assembler::to_s_expr(code.get()), expected);
}

TEST_F(ConstantPropagationTest, ArrayLengthNonNegative) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (if-ltz v0 :next)
      (:next)
      (return-void)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (return-void)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, DereferenceWithoutThrowBlock) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (array-length v0)
      (move-result-pseudo v1)
      (if-eqz v0 :next)
      (:next)
      (return-void)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (array-length v0)
      (move-result-pseudo v1)
      (return-void)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, DereferenceWithThrowBlock) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (array-length v0)
      (move-result-pseudo v1)
      (.try_end a)
      (if-eqz v0 :next1)
      (:next1)
      (return-void)
      (.catch (a))
      (if-eqz v0 :next2)
      (:next2)
      (return-void)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (array-length v0)
      (move-result-pseudo v1)
      (return-void)
      (.try_end a)
      (.catch (a))
      (if-eqz v0 :next2)
      (:next2)
      (return-void)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, NullCheckCastYieldsNull) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo v1)
     (if-eqz v1 :next)
     (const v2 1)
     (goto :end)
     (:next)
     (const v2 2)
     (:end)
     (return-void)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 2)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A non-null value (from new-instance, which is NEZ) retains its non-nullness
// through a check-cast, so the following null check folds to the non-null path.
TEST_F(ConstantPropagationTest, NonNullSurvivesCheckCast) {
  auto code = assembler::ircode_from_string(R"(
    (
     (new-instance "LFoo;")
     (move-result-pseudo-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v1)
     (if-eqz v1 :next)
     (const v2 1)
     (goto :end)
     (:next)
     (const v2 2)
     (:end)
     (return v2)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (const v2 1)
      (return v2)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A check-cast applied to a known object constant (e.g. from const-string or
// const-class) is kept, not deleted -- removing a cast that can throw at
// runtime would change behavior.
TEST_F(ConstantPropagationTest, CheckCastPreservedWhenOperandIsConstant) {
  const auto* code_str = R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (check-cast v0 "LBar;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )";
  auto code = assembler::ircode_from_string(code_str);

  auto state = cp::StringAnalyzerState::make_default();
  do_const_prop(
      code.get(),
      InstructionAnalyzerCombiner<cp::StringAnalyzer, cp::PrimitiveAnalyzer>(
          &state, nullptr));

  auto expected_code = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// The exact string constant reaches the check-cast's result register in the
// abstract state, not merely non-nullness.
TEST_F(ConstantPropagationTest, CheckCastResultRetainsExactConstant) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (check-cast v0 "LBar;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  cp::NullCheckMethods null_check_methods;
  auto state = cp::StringAnalyzerState::make_default();
  cp::intraprocedural::FixpointIterator intra_cp(
      cfg,
      InstructionAnalyzerCombiner<cp::StringAnalyzer, cp::PrimitiveAnalyzer>(
          &state, nullptr),
      cp::intraprocedural::make_default_no_throw_analyzer(&null_check_methods));
  intra_cp.run(ConstantEnvironment());

  auto exit_state = intra_cp.get_exit_state_at(cfg.exit_block());
  auto v1 = exit_state.get(1u).maybe_get<StringDomain>();
  ASSERT_TRUE(v1 && v1->get_constant());
  EXPECT_EQ(*v1->get_constant(), DexString::make_string("foo"));
}

// A non-null object constant whose type is castable to the target passes the
// check-cast, so the cast never throws and is deleted (its result
// materialized).
TEST_F(ConstantPropagationTest, CheckCastDeletedWhenProvablySucceeds) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (check-cast v0 "Ljava/lang/String;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )");

  auto state = cp::StringAnalyzerState::make_default();
  do_const_prop(
      code.get(),
      InstructionAnalyzerCombiner<cp::StringAnalyzer, cp::PrimitiveAnalyzer>(
          &state, nullptr));

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (const-string "foo")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, JumpToImmediateNext) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (if-eqz v0 :next) ; This jumps to the next opcode regardless of whether
                       ; the test is true or false. So in this case we cannot
                       ; conclude that v0 == 0 in the 'true' block, since that
                       ; is identical to the 'false' block.
     (:next)
     (if-eqz v0 :end)
     (const v0 1)
     (:end)
     (return-void)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (if-eqz v0 :next)
     (:next)
     (if-eqz v0 :end)
     (const v0 1)
     (:end)
     (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// An analysis that tracks r-const as a resource id finds neither successor of
// `if-nez` on it feasible, so the transform counts that branch. A branch on a
// const has one feasible successor and is not counted. (When resource ids are
// modeled as non-zero, the r-const case stops being a trigger.)
TEST_F(ConstantPropagationTest, BranchWithBothSuccessorsInfeasible) {
  auto run =
      [](const std::string& load_opcode,
         const std::function<void(const IRInstruction*, ConstantEnvironment*)>&
             analyzer) {
        auto code = assembler::ircode_from_string("((" + load_opcode +
                                                  " v0 2131230721)" + R"(
      (if-nez v0 :non_zero)
      (const v1 0)
      (return v1)
      (:non_zero)
      (const v1 1)
      (return v1)
    ))");
        code->build_cfg();
        cp::NullCheckMethods null_check_methods;
        cp::intraprocedural::FixpointIterator intra_cp(
            code->cfg(), analyzer,
            cp::intraprocedural::make_default_no_throw_analyzer(
                &null_check_methods));
        intra_cp.run(ConstantEnvironment());
        cp::Transform::Config config;
        config.swap_kotlin_areequal = false;
        config.forward_targets = false;
        cp::Transform tf(config, null_check_methods);
        tf.apply(intra_cp, cp::WholeProgramState(), code->cfg(), nullptr,
                 /* is_static */ false, nullptr, nullptr);
        return tf.get_stats();
      };

  using RConstAwareAnalyzer =
      InstructionAnalyzerCombiner<cp::ResourceIdAnalyzer,
                                  cp::PrimitiveAnalyzer>;
  auto r_const_stats = run("r-const", RConstAwareAnalyzer(nullptr, nullptr));
  EXPECT_EQ(r_const_stats.branches_removed, 1);
  EXPECT_EQ(r_const_stats.branches_with_both_successors_infeasible, 1);

  auto const_stats = run("const", cp::ConstantPrimitiveAnalyzer());
  EXPECT_EQ(const_stats.branches_removed, 1);
  EXPECT_EQ(const_stats.branches_with_both_successors_infeasible, 0);
}

TEST_F(ConstantPropagationTest, InstanceOfNull) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (instance-of v0 "Ljava/lang/String;")
     (move-result-pseudo v1)
     (if-eqz v1 :next)
     (const v2 1)
     (goto :end)
     (:next)
     (const v2 2)
     (:end)
     (return-void)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 2)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, InstanceOfEvaluatedToTrueWhenEvaluableToTrue) {
  // There is no evaluated-to-false counterpart test case when v0 is a nonnull
  // constant: an object constant is only ever a java.lang.String or a
  // java.lang.Class, and evaluate_type_check returns nullopt for external
  // types, so instance-of on one never folds to 0.
  auto code = assembler::ircode_from_string(R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (instance-of v0 "Ljava/lang/String;")
     (move-result-pseudo v1)
     (return v1)
    )
  )");

  auto state = cp::StringAnalyzerState::make_default();
  do_const_prop(
      code.get(),
      InstructionAnalyzerCombiner<cp::StringAnalyzer, cp::PrimitiveAnalyzer>(
          &state, nullptr));

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (const v1 1)
     (return v1)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, InstanceOfPreservedWhenRelationUndecidable) {
  const auto* code_str = R"(
    (
     (const-string "foo")
     (move-result-pseudo-object v0)
     (instance-of v0 "LBar;")
     (move-result-pseudo v1)
     (return v1)
    )
  )";
  auto code = assembler::ircode_from_string(code_str);

  auto state = cp::StringAnalyzerState::make_default();
  do_const_prop(
      code.get(),
      InstructionAnalyzerCombiner<cp::StringAnalyzer, cp::PrimitiveAnalyzer>(
          &state, nullptr));

  auto expected_code = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A typical case where a non-default block is uniquely reachable.
TEST_F(ConstantPropagationTest, Switch1) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (switch v0 (:b :c))
     (const v1 100)
     (return v1)

     (:b 1) ; reachable
     (const v1 200)
     (return v1)

     (:c 3) ; unreachable
     (const v1 300)
     (return v1)
  )

  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (const v1 200)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Default block also has a unreachable label.
TEST_F(ConstantPropagationTest, Switch2) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (switch v0 (:a :b :c))

     (:a 0) ; default or unreachable
     (const v1 100)
     (return v1)

     (:b 1) ; reachable
     (const v1 200)
     (return v1)

     (:c 3) ; unreachable
     (const v1 300)
     (return v1)
  )

  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (const v1 200)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Multiple unreachables labels fall into a block
TEST_F(ConstantPropagationTest, Switch3) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (switch v0 (:b :c :d))

     (const v1 100)
     (return v1)

     (:b 1) ; reachable
     (const v1 200)
     (return v1)

     (:c 3) ; unreachable
     (:d 4) ; unreachable
     (const v1 300)
     (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (const v1 200)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// When reachable and unreachable fall into a same block
TEST_F(ConstantPropagationTest, Switch4) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (switch v0 (:b :c :d))

     (const v1 100)
     (return v1)

     (:b 1) ; reachable
     (:c 3) ; unreachable
     (const v1 200)
     (return v1)

     (:d 4) ; unreachable
     (const v1 300)
     (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (const v1 200)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Except default block, all are unreachable
// Switch is just deleted.
TEST_F(ConstantPropagationTest, Switch5) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 3)
     (switch v0 (:b :d))

     (const v1 100)
     (return v1)

     (:b 1) ; unreachable
     (const v1 200)
     (return v1)

     (:d 4) ; unreachable
     (const v1 300)
     (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 3)

     (const v1 100)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Except default block with a switch target, all are unreachable.
// Switch is just deleted.
TEST_F(ConstantPropagationTest, Switch6) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 2)
     (switch v0 (:a :b :d))

     (:a 2)
     (const v1 100)
     (return v1)

     (:b 1) ; unreachable
     (const v1 200)
     (return v1)

     (:d 4) ; unreachable
     (const v1 300)
     (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 2)

     (const v1 100)
     (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// A uniquely non-default case with constant.
TEST_F(ConstantPropagationTest, SwitchOnExactConstant) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (switch v0 (:b))
      ; unreachable
      (const v1 100)
      (return v1)

      (:b 1) ; reachable
      (const v1 200)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (const v1 200)
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, SwitchOnInterval) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-gez v0 :a)
      (const v0 0)
      (:a)
      ; at this point, we know v0 is >= 0

      (switch v0 (:b))
      ; reachable
      (const v1 100)
      (return v1)
      (:b 1) ; reachable
      (const v1 200)
      (return v1)
    )
  )");

  auto original = assembler::to_s_expr(code.get());
  do_const_prop(code.get());

  EXPECT_EQ(assembler::to_s_expr(code.get()), original) << show(code.get());
}

// A uniquely non-default case with non-constant.
// Do not optimize this since default is reachable.
TEST_F(ConstantPropagationTest, Switch8) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (switch v0 (:b))
      ; reachable
      (const v1 100)
      (return v1)

      (:b 1) ; reachable
      (const v1 200)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (switch v0 (:b))
      ; reachable
      (const v1 100)
      (return v1)

      (:b 1) ; reachable
      (const v1 200)
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Remove dead switch if no non-default block exists.
TEST_F(ConstantPropagationTest, Switch9) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (switch v0  (:a :b))
      (:b 1) ; reachable
      (:a 2) ;
      (const v1 200)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 200)
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Constant-propagation recognizes and propagates information about infeasible
// switch non-default cases
TEST_F(ConstantPropagationTest, SwitchInfeasibleNonDefault) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (switch v0 (:a))
      (const v0 0)
      (goto :b)
      (:a 0) ; unreachable
      (:b)
      (move v1 v0)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (const v0 0)
      (const v1 0) ; replacement from move
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, SwitchExtremeCaseKeys) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 -2000000000)
      (if-lt v0 v1 :exit)
      (const v1 2000000000)
      (if-gt v0 v1 :exit)
      (switch v0 (:a :b))
      (:a -2000000000) ; reachable
      (:b 2000000000) ; reachable
      (:exit)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 -2000000000)
      (if-lt v0 v1 :exit)
      (const v1 2000000000)
      (if-gt v0 v1 :exit)
      (:exit)
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Constant-propagation recognizes and propagates information about infeasible
// switch default cases
TEST_F(ConstantPropagationTest, SwitchInfeasibleDefault) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (switch v0 (:a))
      ; unreachable
      (const v0 1)
      (:a 0) ; reachable
      (move v1 v0)
      (return v1)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0) ; replacement from move, as we know the other const is unreachable
      (return v1)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Constant-propagation rewrites switches with dead default cases to use the
// most popular branch target instead.
TEST_F(ConstantPropagationTest, SwitchInfeasibleDefaultManyFeasibleBranches) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a :b :c :d))
      ; unreachable
      (const v0 200)
      (return v0)

      (:a 0) ; reachable
      (const v0 300)

      (return v0)
      (:b 1) ; reachable
      (:c 2) ; reachable
      (:d 3) ; reachable
      (const v0 400)
      (return v0)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a))
      ; reachable, combined b,c,d
      (const v0 400)
      (return v0)

      (:a 0) ; reachable
      (const v0 300)
      (return v0)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Constant-propagation rewrites switches with dead default cases to use the
// most popular branch target instead.
TEST_F(ConstantPropagationTest,
       SwitchInfeasibleDefaultManyFeasibleBranchesRegression) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a :b :c :d))
      ; unreachable

      (:a 0) ; reachable
      (const v0 300)

      (return v0)
      (:b 1) ; reachable
      (:c 2) ; reachable
      (:d 3) ; reachable
      (const v0 400)
      (return v0)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a))
      ; reachable, combined b,c,d
      (const v0 400)
      (return v0)

      (:a 0) ; reachable
      (const v0 300)
      (return v0)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

// Constant-propagation rewrites switches with dead default cases to use the
// most popular branch target instead, preferring to keep the smallest case
// keys.
TEST_F(ConstantPropagationTest,
       SwitchInfeasibleDefaultManyFeasibleBranchesKeepSmallCaseKeys) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v1 4)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a :b :c :d :e))
      ; unreachable
      (const v0 200)
      (return v0)

      (:a 0) ; reachable
      (const v0 300)
      (return v0)

      (:b 1) ; reachable
      (:c 2) ; reachable
      (const v0 400)
      (return v0)

      (:d 3) ; reachable
      (:e 4) ; reachable
      (const v0 450)
      (return v0)
    )
  )");
  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v1 0)
      (if-eq v0 v1 :selected)
      (const v1 1)
      (if-eq v0 v1 :selected)
      (const v1 2)
      (if-eq v0 v1 :selected)
      (const v1 3)
      (if-eq v0 v1 :selected)
      (const v1 4)
      (if-eq v0 v1 :selected)
      (const v0 100)
      (return v0)

      (:selected)
      (switch v0 (:a :b :c))
      ; reachable, combined d,e
      (const v0 450)
      (return v0)

      (:c 2) ; reachable
      (:b 1) ; reachable
      (const v0 400)
      (return v0)

      (:a 0) ; reachable
      (const v0 300)
      (return v0)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, WhiteBox1) {
  auto code = assembler::ircode_from_string(R"( (
     (load-param v0)

     (const v1 0)
     (const v2 1)
     (move v3 v1)
     (if-eqz v0 :if-true-label)

     (const v2 0)
     (if-gez v0 :if-true-label)

     (:if-true-label)
     (return-void)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  cp::NullCheckMethods null_check_methods;
  cp::intraprocedural::FixpointIterator intra_cp(
      cfg, cp::ConstantPrimitiveAnalyzer(),
      cp::intraprocedural::make_default_no_throw_analyzer(&null_check_methods));
  intra_cp.run(ConstantEnvironment());

  auto exit_state = intra_cp.get_exit_state_at(cfg.exit_block());
  // Specifying `0u` here to avoid any ambiguity as to whether it is the null
  // pointer
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(0u),
            SignedConstantDomain::top());
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(1), SignedConstantDomain(0));
  // v2 can contain either the value 0 or 1
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(2),
            SignedConstantDomain::from_constants({0, 1}));
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(3), SignedConstantDomain(0));
}

TEST_F(ConstantPropagationTest, WhiteBox2) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)

     (:loop)
     (const v1 0)
     (if-gez v0 :if-true-label)
     (goto :loop)
     ; if we get here, that means v0 >= 0

     (:if-true-label)
     (return-void)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  cp::NullCheckMethods null_check_methods;
  cp::intraprocedural::FixpointIterator intra_cp(
      cfg, cp::ConstantPrimitiveAnalyzer(),
      cp::intraprocedural::make_default_no_throw_analyzer(&null_check_methods));
  intra_cp.run(ConstantEnvironment());

  auto exit_state = intra_cp.get_exit_state_at(cfg.exit_block());
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(0u),
            SignedConstantDomain(sign_domain::Interval::GEZ));
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(1), SignedConstantDomain(0));
}

TEST_F(ConstantPropagationTest, ForwardBranchesIf) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (const v0 1)
      (goto :L2)
      (:L1)
      (const v0 0)
      (:L2)
      (if-eqz v0 :L3)
      (:L4)
      (const v0 0)
      (:L3)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (:L1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ForwardBranchesIfSideEffectFreeComputation) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (const v0 1)
      (goto :L2)
      (:L1)
      (const v0 42)
      (sub-int v0 v0 v0)
      (:L2)
      (if-eqz v0 :L3)
      (:L4)
      (const v0 0)
      (:L3)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (:L1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ForwardBranchesIfSideEffectingComputation) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (const v0 1)
      (goto :L2)
      (:L1)
      (const v0 42)
      (div-int v0 v0)
      (move-result-pseudo v0) ; thiss instruction isn't supported yet
      (:L2)
      (if-eqz v0 :L3)
      (:L4)
      (const v0 0)
      (:L3)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (:L3)
      (return-void)
      (:L1)
      (const v0 42)
      (div-int v0 v0)
      (move-result-pseudo v0) ; thiss instruction isn't supported yet
      (goto :L3)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ForwardBranchesSwitch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L0)
      (if-eqz v1 :L1)
      (const v0 2)
      (goto :SWITCH)
      (:L0)
      (const v0 0)
      (goto :SWITCH)
      (:L1)
      (const v0 1)
      (goto :SWITCH)

      (:SWITCH)
      (switch v0 (:S0 :S1))
      (:FALLTHROUGH)
      (const v0 2)
      (goto :END)
      (:S0 0)
      (const v0 0)
      (goto :END)
      (:S1 1)
      (const v0 1)
      (goto :END)
      (:END)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L0)
      (if-eqz v1 :L1)
      (:L0)
      (:L1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ForwardBranchesWithTwoLevelsOfBottom) {
  using signed_constant_domain_internal::Bitset;
  using signed_constant_domain_internal::Bounds;
  using signed_constant_domain_internal::Low6Bits;
  // This test requires most optimization turned off to be reliably reproduced.
  // Without this, the test may still succeed in the future but tests nothing.
  // BottomSettingMinimizeSubdomains only enforces the normality of bottomness
  // across subdomains.
  class BottomSettingMinimizeSubdomains
      : public signed_constant_domain_internal::MinimizeSubdomainsBase {
   public:
    MOCK_METHOD(void, call, (Bounds&, Low6Bits&, Bitset&), (const));

    void operator()(Bounds& bounds,
                    Low6Bits& low6bits,
                    Bitset& bitset) const override {
      call(bounds, low6bits, bitset);
      set_all_to_bottom_if_any(bounds, low6bits, bitset);
    }
  };
  ScopedMinimizeSubdomains scoped_minimize_subdomains(
      new BottomSettingMinimizeSubdomains());

  // Sanity check: Make sure v0 = [1, 2]{9} (not bottom but equals bottom) has
  // appeared at least once, so we know there are two levels of bottom.
  EXPECT_CALL(scoped_minimize_subdomains.get(),
              call(::testing::_, ::testing::_, ::testing::_))
      .Times(testing::AnyNumber());
  Bounds bounds = Bounds::from_range(1, 2);
  EXPECT_CALL(scoped_minimize_subdomains.get(),
              call(bounds, Low6Bits(0).join_with(Low6Bits(3)), ::testing::_))
      .Times(AtLeast(1u));

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L0)
      (const v0 0)
      (goto :end-setup)
      (:L0)
      (const v0 3)
      (:end-setup)  ;; v0 is [0,3]{9}

      (const v1 3)
      (if-eq v0 v1 :end)
      (if-eqz v0 :end)
      ;; v0 is [1, 2]{9}. It equals _|_ but is not _|_.
      (const v1 2)
      (if-eq v0 v1 :end)  ;; _|_ on both branches.
      (:end)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::OnlyForwardTargets);

  // The full optimization still takes place because the offending
  // forward_targets invokation (i.e., with a false only_feasible) only
  // starts visiting in (const v1 2). See P2034419723 for the full log.
  const auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (:L1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, RedundantNullCheck) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (invoke-static (v1) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (invoke-static (v1) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, RedundantNullCheckCmp) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (if-eqz v0 :L0)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (:L0)
      (return-void)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ArithmeticFolding) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 0)

      (add-int v2 v0 v1)
      (add-int v3 v1 v0)

      (mul-int v4 v0 v1)
      (mul-int v5 v0 v1)

      (const v1 1)

      (mul-int v4 v0 v1)
      (mul-int v5 v0 v1)

      (const v1 -1)

      (mul-int v4 v0 v1)
      (mul-int v5 v0 v1)

      (const v1 0)

      (or-int v6 v0 v1)
      (or-int v7 v0 v1)

      (const v1 -1)

      (or-int v6 v0 v1)
      (or-int v7 v0 v1)

      (const v1 0)

      (and-int v8 v0 v1)
      (and-int v9 v0 v1)

      (const v1 -1)

      (and-int v8 v0 v1)
      (and-int v9 v0 v1)

      (const v1 0)

      (xor-int v10 v0 v1)
      (xor-int v11 v0 v1)

      (return v2)
    )
  )");

  DexMethod::make_method("LFoo;.bar:(I)I");
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 0)

      (move v2 v0)
      (move v3 v0)

      (const v4 0)
      (const v5 0)

      (const v1 1)

      (move v4 v0)
      (move v5 v0)

      (const v1 -1)

      (neg-int v4 v0)
      (neg-int v5 v0)

      (const v1 0)

      (move v6 v0)
      (move v7 v0)

      (const v1 -1)

      (const v6 -1)
      (const v7 -1)

      (const v1 0)

      (const v8 0)
      (const v9 0)

      (const v1 -1)

      (move v8 v0)
      (move v9 v0)

      (const v1 0)

      (move v10 v0)
      (move v11 v0)

      (return v2)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ArithmeticFoldingLong) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const-wide v2 0)

      (add-long v4 v0 v2)
      (add-long v6 v2 v0)

      (mul-long v8 v0 v2)
      (mul-long v10 v0 v2)

      (const-wide v2 1)

      (mul-long v8 v0 v2)
      (mul-long v10 v0 v2)

      (const-wide v2 -1)

      (mul-long v8 v0 v2)
      (mul-long v10 v0 v2)

      (const-wide v2 0)

      (or-long v12 v0 v2)
      (or-long v14 v0 v2)

      (const-wide v2 -1)

      (or-long v12 v0 v2)
      (or-long v14 v0 v2)

      (const-wide v2 0)

      (and-long v16 v0 v2)
      (and-long v18 v0 v2)

      (const-wide v2 -1)

      (and-long v16 v0 v2)
      (and-long v18 v0 v2)

      (const-wide v2 0)

      (xor-long v20 v0 v2)
      (xor-long v22 v0 v2)

      (return v4)
    )
  )");

  DexMethod::make_method("LFoo;.bar:(I)I");
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const-wide v2 0)

      (move-wide v4 v0)
      (move-wide v6 v0)

      (const-wide v8 0)
      (const-wide v10 0)

      (const-wide v2 1)

      (move-wide v8 v0)
      (move-wide v10 v0)

      (const-wide v2 -1)

      (neg-long v8 v0)
      (neg-long v10 v0)

      (const-wide v2 0)

      (move-wide v12 v0)
      (move-wide v14 v0)

      (const-wide v2 -1)

      (const-wide v12 -1)
      (const-wide v14 -1)

      (const-wide v2 0)

      (const-wide v16 0)
      (const-wide v18 0)

      (const-wide v2 -1)

      (move-wide v16 v0)
      (move-wide v18 v0)

      (const-wide v2 0)

      (move-wide v20 v0)
      (move-wide v22 v0)

      (return v4)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ArithmeticFoldingFromLit) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (add-int/lit v2 v0 0)
      (add-int/lit v3 v1 0)

      (rsub-int/lit v4 v0 0)
      (rsub-int/lit v5 v0 0)

      (mul-int/lit v6 v0 0)
      (mul-int/lit v7 v0 0)

      (mul-int/lit v8 v0 1)
      (mul-int/lit v9 v0 1)

      (mul-int/lit v10 v0 -1)
      (mul-int/lit v11 v0 -1)

      (or-int/lit v12 v0 0)
      (or-int/lit v13 v0 0)

      (or-int/lit v14 v0 -1)
      (or-int/lit v15 v0 -1)

      (and-int/lit v1 v0 0)
      (and-int/lit v2 v0 0)

      (and-int/lit v3 v0 -1)
      (and-int/lit v4 v0 -1)

      (xor-int/lit v16 v0 0)
      (xor-int/lit v17 v0 0)

      (return v0)
    )
  )");

  DexMethod::make_method("LFoo;.bar:(I)I");
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (move v2 v0)
      (move v3 v1)

      (neg-int v4 v0)
      (neg-int v5 v0)

      (const v6 0)
      (const v7 0)

      (move v8 v0)
      (move v9 v0)

      (neg-int v10 v0)
      (neg-int v11 v0)

      (move v12 v0)
      (move v13 v0)

      (const v14 -1)
      (const v15 -1)

      (const v1 0)
      (const v2 0)

      (move v3 v0)
      (move v4 v0)

      (move v16 v0)
      (move v17 v0)

      (return v0)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ArithmeticFoldingToLit8) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v127 127)
      (const v128 -128)

      (add-int v2 v0 v127)
      (add-int v3 v128 v0)

      (mul-int v4 v0 v127)
      (mul-int v5 v128 v0)

      (or-int v6 v0 v127)
      (or-int v7 v128 v0)

      (and-int v8 v0 v127)
      (and-int v9 v128 v0)

      (xor-int v10 v0 v127)
      (xor-int v11 v128 v0)

      (return v0)
    )
  )");

  DexMethod::make_method("LFoo;.bar:(I)I");
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v127 127)
      (const v128 -128)

      (add-int/lit v2 v0 127)
      (add-int/lit v3 v0 -128)

      (mul-int/lit v4 v0 127)
      (mul-int/lit v5 v0 -128)

      (or-int/lit v6 v0 127)
      (or-int/lit v7 v0 -128)

      (and-int/lit v8 v0 127)
      (and-int/lit v9 v0 -128)

      (xor-int/lit v10 v0 127)
      (xor-int/lit v11 v0 -128)

      (return v0)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ArithmeticFoldingToLit16) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v127 32767)
      (const v128 -32768)

      (add-int v2 v0 v127)
      (add-int v3 v128 v0)

      (mul-int v4 v0 v127)
      (mul-int v5 v128 v0)

      (or-int v6 v0 v127)
      (or-int v7 v128 v0)

      (and-int v8 v0 v127)
      (and-int v9 v128 v0)

      (xor-int v10 v0 v127)
      (xor-int v11 v128 v0)

      (return v0)
    )
  )");

  DexMethod::make_method("LFoo;.bar:(I)I");
  auto config = cp::Transform::Config();
  config.to_int_lit16 = true;
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(), config);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)

      (const v127 32767)
      (const v128 -32768)

      (add-int/lit v2 v0 32767)
      (add-int/lit v3 v0 -32768)

      (mul-int/lit v4 v0 32767)
      (mul-int/lit v5 v0 -32768)

      (or-int/lit v6 v0 32767)
      (or-int/lit v7 v0 -32768)

      (and-int/lit v8 v0 32767)
      (and-int/lit v9 v0 -32768)

      (xor-int/lit v10 v0 32767)
      (xor-int/lit v11 v0 -32768)

      (return v0)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, ComparisonRefinesNumericInterval) {
  // v0: [200, +inf)
  // v1: (-inf, 100)
  // ==> v0 > v1, v0 >= v1, v0 != v1
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (const v2 200)
      (if-lt v0 v2 :exit)
      (const v2 100)
      (if-gt v1 v2 :exit)

      (if-gt v0 v1 :exit)
      (if-ge v0 v1 :exit)
      (if-ne v0 v1 :exit)
      (const-string "unreachable")
      (move-result-pseudo-object v3)
      (return-object v3)

      (:exit)
      (const v3 0)
      (return-object v3)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (const v2 200)
      (if-lt v0 v2 :exit)
      (const v2 100)
      (if-gt v1 v2 :exit)

      (:exit)
      (const v3 0)
      (return-object v3)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest, NEChopsOffNumericInterval) {
  // If we have x >= 200 and x != 200, then we know that x > 200.
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v2 200)
      (if-lt v0 v2 :exit)
      (if-eq v0 v2 :exit)

      (if-gt v0 v2 :exit)
      (const-string "unreachable")
      (move-result-pseudo-object v3)
      (return-object v3)

      (:exit)
      (const v3 0)
      (return-object v3)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v2 200)
      (if-lt v0 v2 :exit)
      (if-eq v0 v2 :exit)

      (:exit)
      (const v3 0)
      (return-object v3)
    )
  )");

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected_code.get()));
}

TEST_F(ConstantPropagationTest,
       ForwardAfterReplacingMoveResultWithThrowBlockRegression) {
  // The bug was that "(move-result-pseudo v1)" gets folded to "const v1 2", but
  // in the wrong block, so that the earlier assigned value 23 leaked through.
  // This caused the forwarding logic to apply a wrong transformation.
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v3)
      (const v1 23)
      (if-ge v3 v1 :exit)

    (.try_start a)
    (:start)
      (const v0 6)
      (div-int/lit v0 3)
      (move-result-pseudo v1)
      (if-lt v1 v3 :exit)
      (const v0 42)
      (return v0)
    (:exit)
      (return v0)
    (.try_end a)
    (.catch (a))
    (:loop)
      (goto :loop)
    )
  )");

  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer(),
                cp::Transform::Config(), ConstPropMode::All);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v3)
      (const v1 23)
      (if-ge v3 v1 :exit)
      (const v0 6)
      (const v1 2)
      (if-lt v1 v3 :exit)
      (const v0 42)
      (return v0)
    (:exit)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// Verify that null checks on new-instance results are eliminated when
// NewObjectAnalyzer runs (as in ConstantPrimitiveAndBoxedAnalyzer). The
// NewObjectAnalyzer sets RESULT_REGISTER to NewObjectDomain and short-circuits
// PrimitiveAnalyzer, so the value is not a SignedConstantDomain(NEZ). The
// transform must recognize object domains as non-null.
TEST_F(ConstantPropagationTest, NewInstanceNullCheckElimination) {
  // Create the Kotlin null check method so cp::NullCheckMethods picks it up.
  auto* null_check = DexMethod::make_method(
      "Lkotlin/jvm/internal/Intrinsics;.checkParameterIsNotNull:"
      "(Ljava/lang/Object;Ljava/lang/String;)V");
  null_check->make_concrete(ACC_PUBLIC | ACC_STATIC, true);

  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (const-string "param")
      (move-result-pseudo-object v1)
      (invoke-static (v0 v1) "Lkotlin/jvm/internal/Intrinsics;.checkParameterIsNotNull:(Ljava/lang/Object;Ljava/lang/String;)V")
      (return-void)
    )
  )");

  // do_const_prop's default analyzer is ConstantPrimitiveAnalyzer (just
  // PrimitiveAnalyzer), which handles new-instance by setting RESULT_REGISTER
  // to SignedConstantDomain(NEZ). That would make the null check elimination
  // succeed via is_nez() alone, never exercising the is_object() path. We
  // include NewObjectAnalyzer in the combiner so it short-circuits
  // PrimitiveAnalyzer and produces a NewObjectDomain value instead, verifying
  // that even without PrimitiveAnalyzer's NEZ fallback, is_object() recognizes
  // object domains as non-null and eliminates the null check.
  cp::ImmutableAttributeAnalyzerState immut_analyzer_state;
  using Analyzer =
      InstructionAnalyzerCombiner<cp::NewObjectAnalyzer, cp::PrimitiveAnalyzer>;
  Analyzer analyzer(&immut_analyzer_state, nullptr);

  do_const_prop(code.get(), analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LFoo;.<init>:()V")
      (const-string "param")
      (move-result-pseudo-object v1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// Verify that checkNotNull teaches constant propagation that the value is
// non-null, enabling elimination of a subsequent null check branch.
TEST_F(ConstantPropagationTest, CheckNotNullEnablesNullCheckElimination) {
  auto* check_not_null = DexMethod::make_method(
      "Lkotlin/jvm/internal/Intrinsics;.checkNotNull:"
      "(Ljava/lang/Object;)V");
  check_not_null->make_concrete(ACC_PUBLIC | ACC_STATIC, true);

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.checkNotNull:(Ljava/lang/Object;)V")
      (if-eqz v0 :is_null)
      (const v1 1)
      (goto :end)
      (:is_null)
      (const v1 0)
      (:end)
      (return v1)
    )
  )");

  do_const_prop(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-static (v0) "Lkotlin/jvm/internal/Intrinsics;.checkNotNull:(Ljava/lang/Object;)V")
      (const v1 1)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

namespace {

// Applies the transform, branch forwarding included, to `code` as the body of
// the static method `LFoo;.bar` with prototype `proto`.
void forward_targets_in_static_method(IRCode* code, std::string_view proto) {
  auto* foo = DexType::make_type("LFoo;");
  ClassCreator creator(foo);
  creator.set_super(type::java_lang_Object());
  DexStore store("store");
  store.add_classes({creator.create()});
  DexStoresVector stores{store};
  XStoreRefs xstores(stores, /* normal_primary_dex */ false);

  code->build_cfg();
  cp::NullCheckMethods state;
  cp::intraprocedural::FixpointIterator intra_cp(
      code->cfg(), cp::ConstantPrimitiveAnalyzer(),
      cp::intraprocedural::make_default_no_throw_analyzer(&state));
  intra_cp.run(ConstantEnvironment());
  cp::Transform tf(cp::Transform::Config(), state);
  tf.apply(intra_cp, cp::WholeProgramState(), code->cfg(), &xstores,
           /* is_static */ true, foo, DexProto::make_proto(proto));
  code->clear_cfg();
}

} // namespace

// Branch forwarding skips a method with a catch block that returns a value of
// an unavailable type, to avoid an Android bug. That includes a value returned
// by a method handle call.
TEST_F(ConstantPropagationTest, NoForwardingWithUnavailableMethodHandleResult) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (.try_start a)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()LUnavailable;")
      (move-result-object v2)
      (.try_end a)
      (if-eqz v1 :L1)
      (const v3 1)
      (goto :L2)
      (:L1)
      (const v3 0)
      (:L2)
      (if-eqz v3 :L3)
      (const v4 0)
      (:L3)
      (return-object v2)
      (.catch (a))
      (const v2 0)
      (return-object v2)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);
  // Only the round trip through the CFG.
  expected_code->build_cfg();
  expected_code->clear_cfg();

  forward_targets_in_static_method(
      code.get(), "(Ljava/lang/invoke/MethodHandle;I)LUnavailable;");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// The same holds for an element read from an array whose element class is
// missing from the input.
TEST_F(ConstantPropagationTest, NoForwardingWithUnavailableArrayElement) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (.try_start a)
      (const v5 0)
      (aget-object v0 v5)
      (move-result-pseudo-object v2)
      (.try_end a)
      (if-eqz v1 :L1)
      (const v3 1)
      (goto :L2)
      (:L1)
      (const v3 0)
      (:L2)
      (if-eqz v3 :L3)
      (const v4 0)
      (:L3)
      (return-object v2)
      (.catch (a))
      (const v2 0)
      (return-object v2)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);
  // Only the round trip through the CFG.
  expected_code->build_cfg();
  expected_code->clear_cfg();

  forward_targets_in_static_method(code.get(),
                                   "([LUnavailable;I)LUnavailable;");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// The same holds for a value returned by invoke-custom.
TEST_F(ConstantPropagationTest, NoForwardingWithUnavailableCallSiteResult) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (.try_start a)
      (invoke-static (v0) "LFoo;.placeholder:(Ljava/lang/Object;)LUnavailable;")
      (move-result-object v2)
      (.try_end a)
      (if-eqz v1 :L1)
      (const v3 1)
      (goto :L2)
      (:L1)
      (const v3 0)
      (:L2)
      (if-eqz v3 :L3)
      (const v4 0)
      (:L3)
      (return-object v2)
      (.catch (a))
      (const v2 0)
      (return-object v2)
    )
  )");
  redex::make_invoke_custom(code.get(), "run",
                            "(Ljava/lang/Object;)LUnavailable;");
  auto expected_code = std::make_unique<IRCode>(*code);
  // Only the round trip through the CFG.
  expected_code->build_cfg();
  expected_code->clear_cfg();

  forward_targets_in_static_method(code.get(),
                                   "(Ljava/lang/Object;I)LUnavailable;");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A method handle or method type constant, like a string or class constant,
// leaves its value in the result register for a move-result-pseudo. Its value
// is not modeled, so the null test stays.
TEST_F(ConstantPropagationTest, MethodHandleConstantIsUnknown) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const-method-handle invoke-static "LFoo;.bar:()V")
      (move-result-pseudo-object v0)
      (if-eqz v0 :null)
      (const v1 1)
      (return v1)
      (:null)
      (const v1 0)
      (return v1)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);

  do_const_prop(code.get());

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantPropagationTest, MethodTypeConstantIsUnknown) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const-method-type "(I)V")
      (move-result-pseudo-object v0)
      (if-eqz v0 :null)
      (const v1 1)
      (return v1)
      (:null)
      (const v1 0)
      (return v1)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);

  do_const_prop(code.get());

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// javac's shape of `if (b) return; while (true) { switch (next()) {...} }`:
// once the exit block is calculated, the loop head, which ends in the switch,
// has a ghost edge to it. The ghost edge carries the loop's state unchanged;
// no case of the switch applies to it.
TEST_F(ConstantPropagationTest, SwitchHeadedInfiniteLoopWithGhostExit) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (if-eqz v0 :loop)
     (return-void)

     (:loop)
     (invoke-static () "LFoo;.next:()I")
     (move-result v1)
     (switch v1 (:a :b))
     (goto :loop)

     (:a 1)
     (invoke-static () "LFoo;.a:()V")
     (goto :loop)

     (:b 2)
     (invoke-static () "LFoo;.b:()V")
     (goto :loop)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  cp::NullCheckMethods null_check_methods;
  cp::intraprocedural::FixpointIterator intra_cp(
      cfg, cp::ConstantPrimitiveAnalyzer(),
      cp::intraprocedural::make_default_no_throw_analyzer(&null_check_methods));
  intra_cp.run(ConstantEnvironment());

  // The exit joins the return (v0 is not zero) with the loop (v0 is zero).
  auto exit_state = intra_cp.get_exit_state_at(cfg.exit_block());
  EXPECT_EQ(exit_state.get<SignedConstantDomain>(0u),
            SignedConstantDomain::top());
}
