/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>

#include <gtest/gtest.h>

#include "CppUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IROpcode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "ReduceGotos.h"
#include "Show.h"
#include "SourceBlocks.h"

class ReduceGotosTest : public RedexTest {};

void test(const std::string& code_str,
          const std::string& expected_str,
          size_t expected_replaced_gotos_with_returns,
          size_t expected_removed_trailing_moves,
          size_t expected_inverted_conditional_branches,
          size_t expected_removed_switches = 0,
          size_t expected_reduced_switches = 0,
          size_t expected_remaining_trivial_switches = 0,
          size_t expected_removed_switch_cases = 0,
          size_t expected_replaced_trivial_switches = 0) {

  auto code = assembler::ircode_from_string(code_str);
  auto expected = assembler::ircode_from_string(expected_str);
  code->build_cfg();
  ReduceGotosPass::Stats stats = ReduceGotosPass::process_code(code.get());
  EXPECT_EQ(expected_replaced_gotos_with_returns,
            stats.replaced_gotos_with_returns);
  EXPECT_EQ(expected_removed_trailing_moves, stats.removed_trailing_moves);
  EXPECT_EQ(expected_inverted_conditional_branches,
            stats.inverted_conditional_branches);
  EXPECT_EQ(expected_removed_switches, stats.removed_switches);
  EXPECT_EQ(expected_reduced_switches, stats.reduced_switches);
  EXPECT_EQ(expected_remaining_trivial_switches,
            stats.remaining_trivial_switches);
  EXPECT_EQ(expected_removed_switch_cases, stats.removed_switch_cases);
  EXPECT_EQ(expected_replaced_trivial_switches,
            stats.replaced_trivial_switches);
  code->clear_cfg();
  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected.get()))
      << "  " << assembler::to_s_expr(code.get()).str() << "\n---\n"
      << "  " << assembler::to_s_expr(expected.get()).str();
}

TEST_F(ReduceGotosTest, packed_switch_useless) {
  const auto* code_str = R"(
    (
      (switch v0 (:b :a))
      (:a)
      (:b)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 1, 0, 0, 2);
}

TEST_F(ReduceGotosTest, sparse_switch_useless) {
  const auto* code_str = R"(
    (
      (switch v0 (:b :a))
      (:a 0)
      (:b 1)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 1, 0, 0, 2);
}

TEST_F(ReduceGotosTest, sparse_switch_reducible) {
  const auto* code_str = R"(
    (
      (switch v0 (:a :b :c))
      (:b 1)
      (return-void)

      (:a 0)
      (:c 16)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (switch v0 (:a :c))
      (return-void)

      (:c 16)
      (:a 0)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 1);
}

TEST_F(ReduceGotosTest, packed_switch_reducible) {
  const auto* code_str = R"(
    (
      (switch v0 (:a :b :c))
      (:a 0)
      (return-void)

      (:b 1)
      (:c 2)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (switch v0 (:b :c))
      (return-void)

      (:c 2)
      (:b 1)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 1);
}

TEST_F(ReduceGotosTest, trivial_irreducible_remaining_switch) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (load-param v2)
      (load-param v3)
      (load-param v4)
      (load-param v5)
      (load-param v6)
      (load-param v7)
      (load-param v8)
      (load-param v9)
      (load-param v10)
      (load-param v11)
      (load-param v12)
      (load-param v13)
      (load-param v14)
      (load-param v15)
      (switch v0 (:a :b :c))
      (:a 0)
      (:b 1)
      (return-void)

      (:c 32768)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (load-param v2)
      (load-param v3)
      (load-param v4)
      (load-param v5)
      (load-param v6)
      (load-param v7)
      (load-param v8)
      (load-param v9)
      (load-param v10)
      (load-param v11)
      (load-param v12)
      (load-param v13)
      (load-param v14)
      (load-param v15)
      (switch v0 (:c))
      (return-void)

      (:c 32768)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 1, 2);
}

TEST_F(ReduceGotosTest, trivial_replaced_switch_nop) {
  const auto* code_str = R"(
    (
      (switch v0 (:a :b :c))
      (:a 1)
      (:b 2)
      (return-void)

      (:c 0)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (if-eqz v0 :c)
      (return-void)

      (:c)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 2, 1);
}

TEST_F(ReduceGotosTest, trivial_replaced_switch_rsub_lit8) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (switch v0 (:a :b :c))
      (:a 0)
      (:b 1)
      (return-void)

      (:c 16)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (rsub-int/lit v0 v0 16)
      (if-eqz v0 :c)
      (return-void)

      (:c)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 2, 1);
}

TEST_F(ReduceGotosTest, trivial_replaced_switch_rsub) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (switch v0 (:a :b :c))
      (:a 0)
      (:b 1)
      (return-void)

      (:c 256)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (rsub-int/lit v0 v0 256)
      (if-eqz v0 :c)
      (return-void)

      (:c)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 2, 1);
}

TEST_F(ReduceGotosTest, trivial_replaced_switch_const) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (switch v0 (:a :b :c))
      (:a 0)
      (:b 1)
      (return-void)

      (:c 32768)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v1)
      (const v0 32768)
      (if-eq v0 v1 :c)
      (return-void)

      (:c)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0, 1, 0, 2, 1);
}

TEST_F(ReduceGotosTest, trivial) {
  const auto& code_str = R"(
    (
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, 0, 0);
}

TEST_F(ReduceGotosTest, basic) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)
      (return v1)

      (:true)
      (const v1 1)
      (return v1)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

TEST_F(ReduceGotosTest, move) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v2 0)
      (move v1 v2)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (if-eqz v0 :true)

      (const v2 0)
      (return v2)

      (:true)
      (const v1 1)
      (return v1)
    )
  )";
  test(code_str, expected_str, 2, 1, 0);
}

TEST_F(ReduceGotosTest, involved) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v2 0)
      (goto :end)

      (:true)
      (if-eqz v0 :true2)

      (const v2 1)
      (goto :end2)

      (:true2)
      (const v2 2)
      (:end2)

      (:end)
      (return v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (if-eqz v0 :true)

      (const v2 0)
      (return v2)

      (:true)
      (if-eqz v0 :true2)

      (const v2 1)
      (return v2)

      (:true2)
      (const v2 2)

      (:end)
      (return v2)
    )
  )";
  test(code_str, expected_str, 2, 0, 0);
}

TEST_F(ReduceGotosTest, invert) {
  const auto& code_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (:back_jump_target)

      (return v2)

      (:true)
      (const v2 1)
      (goto :back_jump_target)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v2 0)

      (if-nez v0 :true)

      (const v2 1)

      (:true)
      (return v2)
    )
  )";
  test(code_str, expected_str, 0, 0, 1);
}

TEST_F(ReduceGotosTest, move_throw) {
  const auto& code_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (goto :throw)

      (:true)
      (return v2)

      (:throw)
      (throw v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (throw v2)

      (:true)
      (return v2)
    )
  )";
  test(code_str, expected_str, 0, 0, 0);
}

TEST_F(ReduceGotosTest, duplicate_throw) {
  // Note: the duplicated "(const v2 0)" is necessary to not trigger branch
  // inversion.
  const auto& code_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (const v2 0)
      (goto :throw)

      (:true)

      (if-eqz v0 :true2)
      (const v2 0)
      (goto :throw)

      (:true2)
      (return v2)

      (:throw)
      (throw v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (const v2 0)
      (throw v2)

      (:true)

      (if-eqz v0 :true2)
      (const v2 0)
      (throw v2)

      (:true2)
      (return v2)
    )
  )";
  test(code_str, expected_str, 0, 0, 0);
}

TEST_F(ReduceGotosTest, no_join_throw) {
  const auto& code_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (.try_start a)
      (sget "LFoo;.b:I")
      (goto :throw)
      (.try_end a)

      (:true)
      (return v2)

      (:throw)
      (throw v2)

      (.catch (a))
      (return v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v2 0)

      (if-eqz v0 :true)
      (.try_start a)
      (sget "LFoo;.b:I")
      (.try_end a)
      (throw v2)

      (.catch (a))
      (return v2)

      (:true)
      (return v2)
    )
  )";
  test(code_str, expected_str, 0, 0, 0);
}

// The return block's only remaining predecessor never ran, in no trace, so
// neither did the return block.
TEST_F(ReduceGotosTest, replace_return_src_blk) {
  const auto& code_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (0 0))
      (const v2 0)
      (move v1 v2)
      (goto :end)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1 1))
      (const v2 1)
      
      (:end)
      (.src_block "LFoo;.bar:()V" 3 (1 1))
      (return v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (0 0))
      (const v2 0)
      (move v1 v2)
      (.src_block "LFoo;.bar:()V" 3 (0 0))
      (return v2)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1 1))
      (const v2 1)
      (return v2)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

// A return block reached ONLY by gotos (no fall-through) is inlined into its
// goto-predecessors, and the now-predecessor-less original is simplified away.
//
// NOTE: both goto-preds here have only GOTO successor edges, so both take the
// `insns_to_add` path -- this case does NOT reach the block-duplication path
// that copies the SourceBlock. The `.src_block 3` below is the original return
// block surviving as a fall-through, and the second `return` deliberately
// carries no SourceBlock. See `clone_return_block_carries_src_block` for the
// duplication path.
TEST_F(ReduceGotosTest, clone_return_keeps_src_block_per_goto_pred) {
  const auto& code_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (1 1))
      (const v2 0)
      (goto :end)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1 1))
      (const v2 1)
      (goto :end)

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (1 1))
      (return v2)
    )
  )";
  const auto& expected_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (1 1))
      (const v2 0)
      (.src_block "LFoo;.bar:()V" 3 (1 1))
      (return v2)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1 1))
      (const v2 1)
      (return v2)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

// The block-duplication path (`new_block`) only runs for a goto-predecessor
// that ALSO has a BRANCH or THROW successor edge; a pred whose only successor
// is the goto takes the cheaper `insns_to_add` path instead. Here the first
// goto-pred sits inside a try region, so it carries a THROW edge and the
// duplication path runs. Every resulting return block must carry a SourceBlock
// -- without the copy the duplicate comes out bare, leaving is_hot inconsistent
// with is_not_cold/maybe_hot.
TEST_F(ReduceGotosTest, clone_return_block_carries_src_block) {
  const auto& code_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (const v2 0)
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (1 1))
      (.try_start a)
      (sget "LFoo;.b:I")
      (goto :end)
      (.try_end a)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1 1))
      (const v2 1)
      (goto :end)

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (1 1))
      (return v2)

      (.catch (a))
      (.src_block "LFoo;.bar:()V" 4 (1 1))
      (return v2)
    )
  )";
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  ReduceGotosPass::process_code(code.get());

  auto& cfg = code->cfg();
  size_t return_blocks = 0;
  for (auto* b : cfg.blocks()) {
    auto last_it = b->get_last_insn();
    if (last_it == b->end() || !opcode::is_a_return(last_it->insn->opcode())) {
      continue;
    }
    return_blocks++;
    EXPECT_NE(source_blocks::get_first_source_block(b), nullptr)
        << "return block B" << b->id() << " has no SourceBlock:\n"
        << show(cfg);
  }
  // The duplication must actually have happened: the original single return
  // block became several.
  EXPECT_GE(return_blocks, 2u) << show(cfg);
}

// With `split_source_block_counts`, a duplicated return block must carry its
// predecessor's SHARE of the original's execution count rather than a verbatim
// copy: N clones each claiming the full count would multiply the block's
// execution mass. Here the return block runs 40 times, reached from the
// try-region predecessor (30) and the plain goto predecessor (10), so the clone
// created for the try-region pred must come out at 40 * 30/40 == 30.
// The apportionment reads each predecessor's LAST source block, so a
// predecessor whose count drops inside the block contributes only the flow
// that actually leaves it. The `:true` predecessor enters at 10 and exits at
// 4, so the try-region predecessor's share is 30/(30+4) rather than 30/(30+10)
// -- clone 40 * 30/34 == 35.29, not 40 * 30/40 == 30.
//
// n.b. the second source block has to sit in a NON-try predecessor: a
// `.src_block` placed between an instruction and the `goto` inside a
// `.try_start`/`.try_end` region is dropped during assembly, which would
// silently turn this back into a single-source-block fixture.
TEST_F(ReduceGotosTest, clone_return_block_uses_predecessor_exit_count) {
  const auto& code_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (40 100))
      (const v2 0)
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (30 100))
      (.try_start a)
      (sget "LFoo;.b:I")
      (goto :end)
      (.try_end a)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (10 100))
      (const v2 1)
      (.src_block "LFoo;.bar:()V" 6 (4 100))
      (goto :end)

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (40 100))
      (return v2)

      (.catch (a))
      (.src_block "LFoo;.bar:()V" 4 (0 100))
      (return v2)
    )
  )";
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  ReduceGotosPass::process_code(code.get(), /* for_performance */ false,
                                /* split_source_block_counts */ true);

  auto& cfg = code->cfg();
  bool found_clone = false;
  for (auto* b : cfg.blocks()) {
    auto last_it = b->get_last_insn();
    if (last_it == b->end() || !opcode::is_a_return(last_it->insn->opcode())) {
      continue;
    }
    auto* sb = source_blocks::get_first_source_block(b);
    ASSERT_NE(sb, nullptr) << show(cfg);
    if (sb->id != SourceBlock::kSyntheticId) {
      continue;
    }
    auto val = sb->get_val(0);
    ASSERT_TRUE(val.has_value()) << show(cfg);
    // 40 * 30/34. Reading the predecessor's ENTRY count would give 30.
    EXPECT_NEAR(*val, 35.2941f, 0.01f)
        << "clone did not apportion on the predecessor's exit count:\n"
        << show(cfg);
    found_clone = true;
  }
  EXPECT_TRUE(found_clone) << "no synthetic clone found:\n" << show(cfg);
}

TEST_F(ReduceGotosTest, clone_return_block_splits_src_block_counts) {
  const auto& code_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (40 100))
      (const v2 0)
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (30 100))
      (.try_start a)
      (sget "LFoo;.b:I")
      (goto :end)
      (.try_end a)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (10 100))
      (const v2 1)
      (goto :end)

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (40 100))
      (return v2)

      (.catch (a))
      (.src_block "LFoo;.bar:()V" 4 (0 100))
      (return v2)
    )
  )";
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  ReduceGotosPass::process_code(code.get(), /* for_performance */ false,
                                /* split_source_block_counts */ true);

  auto& cfg = code->cfg();
  bool found_split_clone = false;
  for (auto* b : cfg.blocks()) {
    auto last_it = b->get_last_insn();
    if (last_it == b->end() || !opcode::is_a_return(last_it->insn->opcode())) {
      continue;
    }
    auto* sb = source_blocks::get_first_source_block(b);
    ASSERT_NE(sb, nullptr) << "return block B" << b->id()
                           << " has no SourceBlock:\n"
                           << show(cfg);
    auto val = sb->get_val(0);
    ASSERT_TRUE(val.has_value()) << show(cfg);
    // No return block may still claim the undivided 40 -- that is the
    // mass-duplication bug this option fixes.
    EXPECT_LT(*val, 40.0f) << "return block B" << b->id()
                           << " kept the undivided count:\n"
                           << show(cfg);
    if (*val > 29.9f && *val < 30.1f) {
      found_split_clone = true;
    }
  }
  EXPECT_TRUE(found_split_clone)
      << "expected a clone carrying 40 * 30/40 == 30:\n"
      << show(cfg);
}

namespace {

// A hot predecessor in a try region, which gets its own copy of the return
// block, and a cold predecessor that falls through to the original return
// block (source block 4). Returns the code after ReduceGotos.
std::unique_ptr<IRCode> reduce_gotos_with_hot_try_and_cold_fallthrough() {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:()V" 0 (1 1))
      (const v2 0)
      (if-eqz v0 :hot)

      (.src_block "LFoo;.bar:()V" 1 (0 0))
      (const v2 1)
      (goto :end)

      (:hot)
      (.src_block "LFoo;.bar:()V" 3 (1 1))
      (.try_start a)
      (invoke-static () "LFoo;.mayThrow:()V")
      (goto :end)
      (.try_end a)

      (.catch (a))
      (.src_block "LFoo;.bar:()V" 5 (0 0))
      (return v2)

      (:end)
      (.src_block "LFoo;.bar:()V" 4 (1 1))
      (return v2)
    )
  )");
  code->build_cfg();
  auto stats = ReduceGotosPass::process_code(code.get());
  EXPECT_EQ(stats.replaced_gotos_with_returns, 1u);
  return code;
}

} // namespace

// In coverage mode, the original return block's profile must be updated once
// its hot goto predecessor has moved to a clone, even when no predecessor got
// an appended return. The original is left reachable only from the cold
// predecessor that falls through to it. A block whose only predecessor never
// ran did not run either.
TEST_F(ReduceGotosTest, clone_return_block_caps_original_in_coverage_mode) {
  auto code = reduce_gotos_with_hot_try_and_cold_fallthrough();
  auto& cfg = code->cfg();
  bool found_original = false;
  bool found_clone = false;
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb == nullptr) {
      continue;
    }
    auto val = sb->get_val(0);
    ASSERT_TRUE(val.has_value()) << show(cfg);
    if (sb->id == SourceBlock::kSyntheticId) {
      EXPECT_EQ(*val, 1.0f) << show(cfg);
      found_clone = true;
    } else if (sb->id == 4) {
      EXPECT_EQ(*val, 0.0f)
          << "original return block reached only from a cold block stayed "
             "hot:\n"
          << show(cfg);
      EXPECT_EQ(sb->get_appear100(0), std::optional<float>(0.0f)) << show(cfg);
      found_original = true;
    }
  }
  EXPECT_TRUE(found_clone) << show(cfg);
  EXPECT_TRUE(found_original) << show(cfg);
}

// With `disable_violation_fixes` set, the original return block keeps its
// values, as before.
TEST_F(ReduceGotosTest, clone_return_block_keeps_original_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto code = reduce_gotos_with_hot_try_and_cold_fallthrough();
  auto& cfg = code->cfg();
  bool found_original = false;
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb != nullptr && sb->id == 4) {
      EXPECT_EQ(sb->get_val(0), std::optional<float>(1.0f)) << show(cfg);
      EXPECT_EQ(sb->get_appear100(0), std::optional<float>(1.0f)) << show(cfg);
      found_original = true;
    }
  }
  EXPECT_TRUE(found_original) << show(cfg);
}

// In coverage mode, each copy of the return block is reached only from the
// predecessor it was made for, so it must not claim more than that
// predecessor: a copy made for a predecessor that never ran never runs either,
// although the original return block ran, and the copy made for the hot one
// appears in no more runs than it does. All three predecessors sit in a try
// region, so each gets a copy unless the layout lets it fall through to the
// original; at most one can, so at least one copy is made for a cold one.
TEST_F(ReduceGotosTest,
       clone_return_block_bounded_by_its_pred_in_coverage_mode) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (.src_block "LFoo;.bar:(II)I" 0 (1 100))
      (const v2 0)
      (if-eqz v0 :cold)

      (.src_block "LFoo;.bar:(II)I" 1 (1 30))
      (.try_start a)
      (invoke-static () "LFoo;.mayThrow:()V")
      (goto :end)
      (.try_end a)

      (:cold)
      (.src_block "LFoo;.bar:(II)I" 2 (0 0))
      (if-eqz v1 :cold2)

      (.src_block "LFoo;.bar:(II)I" 3 (0 0))
      (.try_start b)
      (invoke-static () "LFoo;.mayThrow:()V")
      (goto :end)
      (.try_end b)

      (:cold2)
      (.src_block "LFoo;.bar:(II)I" 7 (0 0))
      (.try_start c)
      (invoke-static () "LFoo;.mayThrow:()V")
      (goto :end)
      (.try_end c)

      (.catch (a))
      (.src_block "LFoo;.bar:(II)I" 5 (0 0))
      (return v2)

      (.catch (b))
      (.src_block "LFoo;.bar:(II)I" 6 (0 0))
      (return v2)

      (.catch (c))
      (.src_block "LFoo;.bar:(II)I" 8 (0 0))
      (return v2)

      (:end)
      (.src_block "LFoo;.bar:(II)I" 4 (1 100))
      (return v2)
    )
  )");
  code->build_cfg();
  auto stats = ReduceGotosPass::process_code(code.get());
  EXPECT_GE(stats.replaced_gotos_with_returns, 2u);

  auto& cfg = code->cfg();
  size_t copies_for_cold_preds = 0;
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb == nullptr || sb->id != SourceBlock::kSyntheticId) {
      continue;
    }
    ASSERT_EQ(b->preds().size(), 1u) << show(cfg);
    auto* pred_sb =
        source_blocks::get_last_source_block(b->preds().front()->src());
    ASSERT_NE(pred_sb, nullptr) << show(cfg);
    auto val = sb->get_at(0);
    ASSERT_TRUE(val) << show(cfg);
    if (pred_sb->id == 1) {
      EXPECT_EQ(val->val, 1) << show(cfg);
      EXPECT_EQ(val->appear100, 30) << show(cfg);
      continue;
    }
    copies_for_cold_preds++;
    EXPECT_EQ(val->val, 0)
        << "copy reached only from a block that never ran claims to run:\n"
        << show(cfg);
    EXPECT_EQ(val->appear100, 0) << show(cfg);
  }
  EXPECT_GE(copies_for_cold_preds, 1u) << show(cfg);
}

namespace {

struct TerminalCopy {
  // The id of the last source block of the copy's only predecessor.
  uint32_t pred_id;
  std::vector<SourceBlock::Val> vals;
};

// Each case `i` of a switch, with source block `10 + i` holding
// `case_vals[i]`, reaches one shared terminal block, a `return-void` or a
// `throw` with source block values `terminal_vals`, by a goto from a try
// region. So each case gets its own copy of the terminal block unless the
// layout lets it fall through to the original, which at most one case can.
// Returns the copies after ReduceGotos.
std::vector<TerminalCopy> terminal_copies_after_reduce_gotos(
    const std::vector<std::string>& case_vals,
    const std::string& terminal_vals,
    bool throw_terminal) {
  const std::string m = "\"LFoo;.bar:(ILjava/lang/Throwable;)V\"";
  std::string labels;
  std::string cases;
  std::string catches;
  for (size_t i = 0; i < case_vals.size(); ++i) {
    const auto n = std::to_string(i);
    labels += " :c" + n;
    cases += "(:c" + n + " " + n + ")\n(.src_block " + m + " " +
             std::to_string(10 + i) + " " + case_vals[i] + ")\n(.try_start t" +
             n + ")\n(invoke-static () \"LFoo;.mayThrow:()V\")\n(goto :end)\n" +
             "(.try_end t" + n + ")\n";
    catches += "(.catch (t" + n + "))\n(.src_block " + m + " " +
               std::to_string(30 + i) + " (0 0))\n(return-void)\n";
  }
  auto code = assembler::ircode_from_string(
      "((load-param v0)\n(load-param-object v1)\n(.src_block " + m +
      " 0 (1 100) (1 100))\n(switch v0 (" + labels + "))\n(.src_block " + m +
      " 1 (0 0) (0 0))\n(return-void)\n" + cases + catches + "(:end)\n" +
      "(.src_block " + m + " 99 " + terminal_vals + ")\n" +
      (throw_terminal ? "(throw v1)" : "(return-void)") + "\n)");
  code->build_cfg();
  ReduceGotosPass::process_code(code.get());

  auto& cfg = code->cfg();
  std::vector<TerminalCopy> copies;
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb == nullptr || sb->id != SourceBlock::kSyntheticId) {
      continue;
    }
    always_assert_log(b->preds().size() == 1, "%s", SHOW(cfg));
    auto* pred_sb =
        source_blocks::get_last_source_block(b->preds().front()->src());
    always_assert_log(pred_sb != nullptr, "%s", SHOW(cfg));
    TerminalCopy copy{pred_sb->id, {}};
    for (size_t i = 0; i != sb->vals_size; ++i) {
      copy.vals.push_back(sb->get_at(i));
    }
    copies.push_back(std::move(copy));
  }
  return copies;
}

// Counts the copies made for the cases in `pred_ids`, and expects each to hold
// `expected`.
size_t count_copies_holding(const std::vector<TerminalCopy>& copies,
                            const std::vector<uint32_t>& pred_ids,
                            const std::vector<SourceBlock::Val>& expected) {
  size_t count = 0;
  for (const auto& copy : copies) {
    if (std::find(pred_ids.begin(), pred_ids.end(), copy.pred_id) ==
        pred_ids.end()) {
      continue;
    }
    count++;
    EXPECT_EQ(copy.vals, expected)
        << "copy for case source block " << copy.pred_id;
  }
  return count;
}

} // namespace

// Each copy holds, per interaction, the smaller of the original's values and
// its predecessor's: cases 10 and 11 ran only in the first interaction, cases
// 12 and 13 only in the second. Two cases of each kind make sure at least one
// copy of each kind is checked, whichever case falls through.
TEST_F(ReduceGotosTest, clone_return_block_bounded_per_interaction) {
  auto copies = terminal_copies_after_reduce_gotos(
      {"(1 30) (0 0)", "(1 30) (0 0)", "(0 0) (1 40)", "(0 0) (1 40)"},
      "(1 100) (1 100)", /* throw_terminal */ false);
  EXPECT_GE(count_copies_holding(copies, {10, 11}, {{1, 30}, {0, 0}}), 1u);
  EXPECT_GE(count_copies_holding(copies, {12, 13}, {{0, 0}, {1, 40}}), 1u);
}

// The same holds for the copies of a block that throws.
TEST_F(ReduceGotosTest, clone_throw_block_bounded_per_interaction) {
  auto copies = terminal_copies_after_reduce_gotos(
      {"(1 30) (0 0)", "(1 30) (0 0)", "(0 0) (1 40)", "(0 0) (1 40)"},
      "(1 100) (1 100)", /* throw_terminal */ true);
  EXPECT_GE(count_copies_holding(copies, {10, 11}, {{1, 30}, {0, 0}}), 1u);
  EXPECT_GE(count_copies_holding(copies, {12, 13}, {{0, 0}, {1, 40}}), 1u);
}

// A predecessor that has no value in the second interaction, unknown (cases 10
// and 11) or past the end of its values (cases 12 and 13), does not bound the
// copy there: the copy keeps the original's value instead of becoming cold. A
// value the original does not know stays unknown in the copies.
TEST_F(ReduceGotosTest, clone_return_block_not_bounded_by_unknown) {
  auto copies = terminal_copies_after_reduce_gotos(
      {"(0 0) ()", "(0 0) ()", "(0 0)", "(0 0)"}, "(1 100) (1 100)",
      /* throw_terminal */ false);
  EXPECT_GE(count_copies_holding(copies, {10, 11}, {{0, 0}, {1, 100}}), 1u);
  EXPECT_GE(count_copies_holding(copies, {12, 13}, {{0, 0}, {1, 100}}), 1u);

  auto unknown_original = terminal_copies_after_reduce_gotos(
      {"(0 0) (0 0)", "(0 0) (0 0)"}, "(1 100) ()",
      /* throw_terminal */ false);
  EXPECT_GE(count_copies_holding(unknown_original, {10, 11},
                                 {{0, 0}, SourceBlock::Val::none()}),
            1u);
}

namespace {

// The hot predecessor in a try region gets its own copy of the return block.
// The original keeps two predecessors with the given profiles, one branching
// to it and one falling through, and their immediate dominator, the switch,
// ran. Returns the original's source block after ReduceGotos.
SourceBlock::Val original_after_cloning_for_hot_pred(const std::string& c1,
                                                     const std::string& c2,
                                                     const std::string& hot) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (.src_block "LFoo;.bar:(II)I" 0 (1 100))
      (const v2 0)
      (switch v0 (:c1 :c2 :hot))
      (.src_block "LFoo;.bar:(II)I" 1 (0 0))
      (return v2)

      (:c1 0)
      (.src_block "LFoo;.bar:(II)I" 2 )" + c1 +
                                            R"()
      (if-eqz v1 :end)
      (.src_block "LFoo;.bar:(II)I" 3 (0 0))
      (invoke-static () "LFoo;.c1:()V")
      (return v2)

      (:c2 1)
      (.src_block "LFoo;.bar:(II)I" 4 )" + c2 +
                                            R"()
      (invoke-static () "LFoo;.c2:()V")
      (goto :end)

      (:hot 2)
      (.src_block "LFoo;.bar:(II)I" 6 )" + hot +
                                            R"()
      (.try_start a)
      (invoke-static () "LFoo;.mayThrow:()V")
      (goto :end)
      (.try_end a)

      (.catch (a))
      (.src_block "LFoo;.bar:(II)I" 7 (0 0))
      (return v2)

      (:end)
      (.src_block "LFoo;.bar:(II)I" 8 (1 100))
      (return v2)
    )
  )");
  code->build_cfg();
  ReduceGotosPass::process_code(code.get());

  auto& cfg = code->cfg();
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb != nullptr && sb->id == 8) {
      always_assert_log(b->preds().size() == 2, "%s", SHOW(cfg));
      return sb->get_at(0);
    }
  }
  not_reached();
}

} // namespace

// Both remaining predecessors never ran, so neither did the original, although
// the switch that dominates it ran.
TEST_F(ReduceGotosTest, clone_return_block_bounded_by_remaining_cold_preds) {
  auto value = original_after_cloning_for_hot_pred("(0 0)", "(0 0)", "(1 100)");
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 0);
  EXPECT_EQ(value->appear100, 0);
}

// The remaining predecessors ran in 40% and in 30% of the traces, which may be
// disjoint, so the original can still appear in 70% of them.
TEST_F(ReduceGotosTest, clone_return_block_bounded_by_sum_of_remaining_preds) {
  auto value =
      original_after_cloning_for_hot_pred("(1 40)", "(1 30)", "(1 30)");
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 1);
  EXPECT_EQ(value->appear100, 70);
}
