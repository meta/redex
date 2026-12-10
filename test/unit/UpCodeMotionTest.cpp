/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "IRAssembler.h"
#include "IRCode.h"
#include "IROpcode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "UpCodeMotion.h"

class UpCodeMotionTest : public RedexTest {};

void test(const std::string& code_str,
          const std::string& expected_str,
          size_t expected_instructions_moved,
          size_t expected_branches_moved_over,
          size_t expected_inverted_conditional_branches,
          size_t expected_clobbered_registers,
          bool branch_hotness_check = true) {
  auto code = assembler::ircode_from_string(code_str);
  auto expected = assembler::ircode_from_string(expected_str);

  bool is_static = true;
  DexTypeList* args = DexTypeList::make_type_list({});
  DexType* declaring_type = nullptr;
  code->build_cfg();
  UpCodeMotionPass::Stats stats = UpCodeMotionPass::process_code(
      is_static, declaring_type, args, code.get(), branch_hotness_check);
  EXPECT_EQ(expected_instructions_moved, stats.instructions_moved);
  EXPECT_EQ(expected_branches_moved_over, stats.branches_moved_over);
  EXPECT_EQ(expected_inverted_conditional_branches,
            stats.inverted_conditional_branches);
  EXPECT_EQ(expected_clobbered_registers, stats.clobbered_registers);

  code->clear_cfg();
  printf("%s\n", assembler::to_string(code.get()).c_str());
  EXPECT_CODE_EQ(code.get(), expected.get());
};

TEST_F(UpCodeMotionTest, basic) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (const v1 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v1 1)
      (if-eqz v0 :end)

      (const v1 0)

      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str, 1, 1, 0, 0);
}

TEST_F(UpCodeMotionTest, move) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (move v1 v2)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (move v1 v2)
      (if-eqz v0 :end)

      (const v1 0)

      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str, 1, 1, 0, 0);
}

TEST_F(UpCodeMotionTest, add_ints) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (add-int v1 v3 v4)
      (add-int v2 v5 v6)

      (:end)
      (return v1)

      (:true)
      (const v1 0)
      (const v2 0)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v1 0)
      (const v2 0)
      (if-eqz v0 :end)

      (add-int v1 v3 v4)
      (add-int v2 v5 v6)

      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str, 2, 1, 0, 0);
}

TEST_F(UpCodeMotionTest, goto_source_overlaps_with_branch_dest) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (add-int v1 v2 v3)
      (const v2 0)

      (:end)
      (return v1)

      (:true)
      (xor-int v1 v2 v3)
      (const v2 0)
      (goto :end)
    )
  )";
  const auto& expected_str = code_str;
  test(code_str, expected_str, 0, 0, 0, 0);
}

TEST_F(UpCodeMotionTest, multiple_consts) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)
      (const v2 0)

      (:end)
      (return v1)

      (:true)
      (const v1 1)
      (const v2 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v1 1)
      (const v2 1)
      (if-eqz v0 :end)

      (const v1 0)
      (const v2 0)

      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str, 2, 1, 0, 0);
}

TEST_F(UpCodeMotionTest, basic_invert) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (const v1 1)
      (const-string "hello")
      (move-result-pseudo v2)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v1 0)
      (if-nez v0 :end)

      (const v1 1)
      (const-string "hello")
      (move-result-pseudo v2)

      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str, 1, 1, 1, 0);
}

TEST_F(UpCodeMotionTest, no_const_wides) {
  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const-wide v1 0)

      (:end)
      (return v1)

      (:true)
      (const-wide v1 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (if-eqz v0 :true)

      (const-wide v1 0)

      (:end)
      (return v1)

      (:true)
      (const-wide v1 1)
      (goto :end)
    )
  )";
  test(code_str, expected_str, 0, 0, 0, 0);
}

TEST_F(UpCodeMotionTest, clobbered_scalar) {
  const auto& code_str = R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v0 0)

      (:end)
      (return v0)

      (:true)
      (const v0 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const v0 0)
      (move v1 v0)
      (const v0 1)
      (if-eqz v1 :end)

      (const v0 0)

      (:end)
      (return v0)
    )
  )";
  test(code_str, expected_str, 1, 1, 0, 1);
}

TEST_F(UpCodeMotionTest, clobbered_reference) {
  const auto& code_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (if-eqz v0 :true)

      (const v0 0)

      (:end)
      (return v0)

      (:true)
      (const v0 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (const v0 1)
      (if-eqz v1 :end)

      (const v0 0)

      (:end)
      (return v0)
    )
  )";
  test(code_str, expected_str, 1, 1, 0, 1);
}

TEST_F(UpCodeMotionTest, clobbered_two_references) {
  const auto& code_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (const-string "hello2")
      (move-result-pseudo-object v1)
      (if-eq v0 v1 :true)

      (const v0 0)
      (const v1 0)

      (:end)
      (return v0)

      (:true)
      (const v0 1)
      (const v1 1)
      (goto :end)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (const-string "hello2")
      (move-result-pseudo-object v1)
      (move-object v2 v0)
      (move-object v3 v1)
      (const v0 1)
      (const v1 1)
      (if-eq v2 v3 :end)

      (const v0 0)
      (const v1 0)

      (:end)
      (return v0)
    )
  )";
  test(code_str, expected_str, 2, 1, 0, 2);
}

/*
 * Check if instructions are moved if the branching block is not hot
 * (should move)
 * */
TEST_F(UpCodeMotionTest, hot_branch) {
  const auto& code_str = R"(
  (
    (if-eqz v0 :L1)

    (const v1 0)
    (const v2 0)

    (:L0)
    (return v1)

    (:L1)
    (.src_block "LFoo;.m:()V" 2)
    (const v2 1)
    (goto :L0))

  )";

  const auto& expected_str = R"(
  (
    (const v2 1)
    (if-eqz v0 :L0)

    (const v1 0)
    (const v2 0)

    (:L0)
    (return v1)

    )
)";

  test(code_str, expected_str, 1, 1, 0, 0);
}

TEST_F(UpCodeMotionTest, hot_branch_2) {
  const auto& code_str = R"(
  (
      (.src_block "LFoo;.m:()V" 1 (0.1 0.2))
      (if-eqz v0 :true)

      (const v1 0)
      (const v2 0)
      (:end)
      (return v1)

      (:true)
      (.src_block "LFoo;.k:()V" 2 (0.0 0.0))
      (const v2 1)
      (goto :end))

  )";

  const auto& expected_str = R"(
  (
      (.src_block "LFoo;.m:()V" 1 (0.1 0.2))
      (if-eqz v0 :true)

      (const v1 0)
      (const v2 0)
      (:end)
      (return v1)

      (:true)
      (.src_block "LFoo;.k:()V" 2 (0.0 0.0))
      (const v2 1)
      (goto :end)
    )
)";

  test(code_str, expected_str, 0, 0, 0, 0);
}

/*
 * In instrumented builds, we should NOT remove blocks that contain source
 * blocks because this would lose profiling data and create violations.
 */
TEST_F(UpCodeMotionTest, skip_transformation_in_instrument_mode) {
  // Enable instrument mode
  g_redex->instrument_mode = true;

  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (.src_block "LFoo;.m:()V" 1 (0.5 0.5))
      (const v1 1)
      (goto :end)
    )
  )";

  // In instrument mode, the transformation should be skipped because
  // the branch block contains source blocks. The code should remain unchanged.
  const auto& expected_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (.src_block "LFoo;.m:()V" 1 (0.5 0.5))
      (const v1 1)
      (goto :end)
    )
  )";

  test(code_str, expected_str, 0, 0, 0, 0);

  // Reset instrument mode
  g_redex->instrument_mode = false;
}

/*
 * When NOT in instrument mode, the transformation should still proceed
 * normally even if source blocks are present.
 */
TEST_F(UpCodeMotionTest, transformation_proceeds_without_instrument_mode) {
  // Make sure instrument mode is off
  g_redex->instrument_mode = false;

  const auto& code_str = R"(
    (
      (if-eqz v0 :true)

      (const v1 0)

      (:end)
      (return v1)

      (:true)
      (.src_block "LFoo;.m:()V" 1 (0.5 0.5))
      (const v1 1)
      (goto :end)
    )
  )";

  // Without instrument mode, the transformation should proceed
  const auto& expected_str = R"(
    (
      (const v1 1)
      (if-eqz v0 :end)

      (const v1 0)

      (:end)
      (return v1)
    )
  )";

  test(code_str, expected_str, 1, 1, 0, 0);
}

// The entry block is also entered at the method's start, which no edge in
// `preds()` records. Moving its instructions before a branch to it and
// removing it would leave the method starting at its successor, which reads
// the moved register before any definition. Unlike `test`, this asserts the
// CFG shape first, so a fixture the assembler builds differently fails instead
// of passing without reaching the check, and compares the CFG itself, which
// does not depend on how linearization orders the blocks.
void expect_entry_block_kept(const std::string& code_str) {
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* entry = cfg.entry_block();
  ASSERT_EQ(opcode::BRANCH_GOTO, entry->branchingness());
  ASSERT_EQ(1u, entry->preds().size());
  ASSERT_EQ(opcode::BRANCH_IF, entry->preds().front()->src()->branchingness());
  ASSERT_NE(entry, entry->goes_to());
  const auto before = show(cfg);
  const auto stats = UpCodeMotionPass::process_code(
      /* is_static */ true, /* declaring_type */ nullptr,
      DexTypeList::make_type_list({}), code.get(),
      /* is_branch_hot_check */ false);
  EXPECT_EQ(0u, stats.branches_moved_over);
  EXPECT_EQ(before, show(cfg));
}

// The loop backedge to the entry block is the branch edge.
TEST_F(UpCodeMotionTest, entry_backedge_keeps_first_definition) {
  expect_entry_block_kept(R"(
    (
      (:entry)
      (const v0 7)
      (:header)
      (invoke-static (v0) "LFoo;.use:(I)Z")
      (move-result v1)
      (if-nez v1 :header)
      (invoke-static () "LFoo;.again:()Z")
      (move-result v0)
      (if-nez v0 :entry)
      (const v0 0)
      (return v0)
    )
  )");
}

// The loop backedge to the entry block is the goto edge, so the pass would
// invert the branch before moving.
TEST_F(UpCodeMotionTest, entry_backedge_on_goto_edge_keeps_first_definition) {
  expect_entry_block_kept(R"(
    (
      (:entry)
      (const v0 7)
      (:header)
      (invoke-static (v0) "LFoo;.use:(I)Z")
      (move-result v1)
      (if-nez v1 :header)
      (invoke-static () "LFoo;.again:()Z")
      (move-result v0)
      (if-eqz v0 :exit)
      (goto :entry)
      (:exit)
      (const v0 0)
      (return v0)
    )
  )");
}
