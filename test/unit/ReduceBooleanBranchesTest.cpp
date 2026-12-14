/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "ReduceBooleanBranches.h"

class ReduceBooleanBranchesTest : public RedexTest {};

void test(const std::string& code_str,
          const std::string& expected_str,
          size_t expected_boolean_branches_removed,
          size_t expected_object_branches_removed,
          size_t expected_xors_reduced) {
  auto code = assembler::ircode_from_string(code_str);
  auto expected = assembler::ircode_from_string(expected_str);

  code->build_cfg();
  reduce_boolean_branches_impl::ReduceBooleanBranches rbb(
      {}, /* is_static */ true, /* args */ nullptr, code.get());
  rbb.run();
  auto stats = rbb.get_stats();
  code->clear_cfg();
  EXPECT_EQ(expected_boolean_branches_removed, stats.boolean_branches_removed);
  EXPECT_EQ(expected_object_branches_removed, stats.object_branches_removed);
  EXPECT_EQ(expected_xors_reduced, stats.xors_reduced);

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected.get()))
      << "  " << assembler::to_s_expr(code.get()).str() << "\n---\n"
      << "  " << assembler::to_s_expr(expected.get()).str();
}

// Exercises L20: XOR with 1 negates the field only because it is 0 or 1.
TEST_F(ReduceBooleanBranchesTest, boolean_negation_diamond) {
  const auto* code_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (if-eqz v0 :a)
      (const v0 0)
      (goto :b)
      (:a)
      (const v0 1)
      (:b)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (xor-int/lit v0 v0 1)
      (return v0)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

// Exercises L20: the field already holds the 0 or 1 the branch returns.
TEST_F(ReduceBooleanBranchesTest, boolean_redundant_diamond) {
  const auto* code_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (if-nez v0 :a)
      (const v0 0)
      (goto :b)
      (:a)
      (const v0 1)
      (:b)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (move v0 v0)
      (return v0)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

// Exercises L20: the field already holds the 0 or 1 the branch returns.
TEST_F(ReduceBooleanBranchesTest, boolean_redundant_diamond2) {
  const auto* code_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (if-eqz v0 :a)
      (const v0 1)
      (goto :b)
      (:a)
      (const v0 0)
      (:b)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (move v0 v0)
      (return v0)
    )
  )";
  test(code_str, expected_str, 1, 0, 0);
}

TEST_F(ReduceBooleanBranchesTest, object_positive_diamond) {
  const auto* code_str = R"(
    (
      (sget-object "LFoo;.bar:LBar;")
      (move-result-pseudo-object v0)
      (if-nez v0 :a)
      (const v0 0)
      (goto :b)
      (:a)
      (const v0 1)
      (:b)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-object "LFoo;.bar:LBar;")
      (move-result-pseudo-object v0)
      (instance-of v0 "Ljava/lang/Object;")
      (move-result-pseudo v0)
      (return v0)
    )
  )";
  test(code_str, expected_str, 0, 1, 0);
}

TEST_F(ReduceBooleanBranchesTest, object_negative_diamond) {
  const auto* code_str = R"(
    (
      (sget-object "LFoo;.bar:LBar;")
      (move-result-pseudo-object v0)
      (if-eqz v0 :a)
      (const v0 0)
      (goto :b)
      (:a)
      (const v0 1)
      (:b)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-object "LFoo;.bar:LBar;")
      (move-result-pseudo-object v0)
      (instance-of v0 "Ljava/lang/Object;")
      (move-result-pseudo v0)
      (xor-int/lit v0 v0 1)
      (return v0)
    )
  )";
  test(code_str, expected_str, 0, 1, 0);
}

const auto* kObjectDiamondWithSourceBlocks = R"(
  (
    (sget-object "LFoo;.bar:LBar;")
    (move-result-pseudo-object v0)
    (.src_block "LFoo;.m:()Z" 0 (1.0 1.0))
    (if-nez v0 :a)
    (.src_block "LFoo;.m:()Z" 1 (0.0 0.0))
    (const v0 0)
    (:b)
    (.src_block "LFoo;.m:()Z" 3 (1.0 1.0))
    (return v0)
    (:a)
    (.src_block "LFoo;.m:()Z" 2 (1.0 1.0))
    (const v0 1)
    (goto :b)
  )
)";

TEST_F(ReduceBooleanBranchesTest,
       instrumented_build_keeps_arms_with_source_blocks) {
  g_redex->instrument_mode = true;
  test(kObjectDiamondWithSourceBlocks, kObjectDiamondWithSourceBlocks, 0, 0, 0);
  g_redex->instrument_mode = false;
}

const auto* kReducedObjectDiamond = R"(
  (
    (sget-object "LFoo;.bar:LBar;")
    (move-result-pseudo-object v0)
    (.src_block "LFoo;.m:()Z" 0 (1.0 1.0))
    (instance-of v0 "Ljava/lang/Object;")
    (move-result-pseudo v0)
    (.src_block "LFoo;.m:()Z" 4294967295 (1.0 1.0))
    (.src_block "LFoo;.m:()Z" 3 (1.0 1.0))
    (return v0)
  )
)";

TEST_F(ReduceBooleanBranchesTest,
       release_build_reduces_arms_with_source_blocks) {
  test(kObjectDiamondWithSourceBlocks, kReducedObjectDiamond, 0, 1, 0);
}

TEST_F(ReduceBooleanBranchesTest,
       instrumented_build_reduces_arms_with_only_synthetic_source_blocks) {
  const auto* code_str = R"(
    (
      (sget-object "LFoo;.bar:LBar;")
      (move-result-pseudo-object v0)
      (.src_block "LFoo;.m:()Z" 0 (1.0 1.0))
      (if-nez v0 :a)
      (.src_block "LFoo;.m:()Z" 4294967295 (0.0 0.0))
      (const v0 0)
      (:b)
      (.src_block "LFoo;.m:()Z" 3 (1.0 1.0))
      (return v0)
      (:a)
      (.src_block "LFoo;.m:()Z" 4294967295 (1.0 1.0))
      (const v0 1)
      (goto :b)
    )
  )";
  g_redex->instrument_mode = true;
  test(code_str, kReducedObjectDiamond, 0, 1, 0);
  g_redex->instrument_mode = false;
}

// Exercises L20: `(b ^ 1) == 0` equals `b != 0` only if b is 0 or 1.
TEST_F(ReduceBooleanBranchesTest, reduce_xor_conditional_branch) {
  const auto* code_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (xor-int/lit v0 v0 1)
      (if-eqz v0 :a)
      (const v0 42)
      (return v0)
      (:a)
      (const v0 23)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (move v1 v0)
      (xor-int/lit v0 v0 1)
      (if-nez v1 :a)
      (const v0 42)
      (return v0)
      (:a)
      (const v0 23)
      (return v0)
    )
  )";
  test(code_str, expected_str, 0, 0, 1);
}

TEST_F(ReduceBooleanBranchesTest, reduce_xor_xor) {
  const auto* code_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (xor-int/lit v0 v0 1)
      (xor-int/lit v0 v0 1)
      (return v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-boolean "LFoo;.bar:Z")
      (move-result-pseudo v0)
      (move v1 v0)
      (xor-int/lit v0 v0 1)
      (move v0 v1)
      (return v0)
    )
  )";
  test(code_str, expected_str, 0, 0, 1);
}
