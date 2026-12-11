/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ConstantPropagationTestUtil.h"
#include "IRAssembler.h"

namespace {

using KnownNonNullReturnsPrimitiveAnalyzer =
    InstructionAnalyzerCombiner<cp::KnownNonNullReturnsAnalyzer,
                                cp::PrimitiveAnalyzer>;

} // namespace

struct KnownNonNullReturnsPropagationTest : public ConstantPropagationTest {
  KnownNonNullReturnsPrimitiveAnalyzer m_analyzer{nullptr, nullptr};
};

// The return value of View.requireViewById is known non-null. A Kotlin null
// check on the result should be eliminated.
TEST_F(KnownNonNullReturnsPropagationTest, RequireViewByIdNullCheckEliminated) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 42)
      (invoke-virtual (v0 v1) "Landroid/view/View;.requireViewById:(I)Landroid/view/View;")
      (move-result-object v2)
      (invoke-static (v2) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullExpressionValue:(Ljava/lang/Object;Ljava/lang/String;)V")
      (return-object v2)
    )
  )");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 42)
      (invoke-virtual (v0 v1) "Landroid/view/View;.requireViewById:(I)Landroid/view/View;")
      (move-result-object v2)
      (return-object v2)
    )
  )");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// Without the KnownNonNullReturnsAnalyzer, the null check should NOT be
// eliminated, because the default PrimitiveAnalyzer does not know that
// requireViewById returns non-null.
TEST_F(KnownNonNullReturnsPropagationTest,
       RequireViewByIdNullCheckKeptWithoutAnalyzer) {
  const auto* code_str = R"(
    (
      (load-param-object v0)
      (const v1 42)
      (invoke-virtual (v0 v1) "Landroid/view/View;.requireViewById:(I)Landroid/view/View;")
      (move-result-object v2)
      (invoke-static (v2) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullExpressionValue:(Ljava/lang/Object;Ljava/lang/String;)V")
      (return-object v2)
    )
  )";

  auto code = assembler::ircode_from_string(code_str);
  // Use default ConstantPrimitiveAnalyzer (no KnownNonNullReturnsAnalyzer).
  do_const_prop(code.get(), cp::ConstantPrimitiveAnalyzer());

  auto expected_code = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A method not in the known-non-null list should not have its null check
// eliminated.
TEST_F(KnownNonNullReturnsPropagationTest, UnknownMethodNullCheckKept) {
  const auto* code_str = R"(
    (
      (load-param-object v0)
      (invoke-virtual (v0) "Landroid/view/View;.getTag:()Ljava/lang/Object;")
      (move-result-object v1)
      (invoke-static (v1) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullExpressionValue:(Ljava/lang/Object;Ljava/lang/String;)V")
      (return-object v1)
    )
  )";

  auto code = assembler::ircode_from_string(code_str);
  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// Test that NEZ propagates through moves: a null check on a copy of the result
// should also be eliminated.
TEST_F(KnownNonNullReturnsPropagationTest, NezPropagatesThroughMove) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 42)
      (invoke-virtual (v0 v1) "Landroid/view/View;.requireViewById:(I)Landroid/view/View;")
      (move-result-object v2)
      (move-object v3 v2)
      (invoke-static (v3) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullExpressionValue:(Ljava/lang/Object;Ljava/lang/String;)V")
      (return-object v3)
    )
  )");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 42)
      (invoke-virtual (v0 v1) "Landroid/view/View;.requireViewById:(I)Landroid/view/View;")
      (move-result-object v2)
      (move-object v3 v2)
      (return-object v3)
    )
  )");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// `Thread.currentThread()` can return null: ART returns null for it on a thread
// that has no `java.lang.Thread` object, and class loaders that apps define
// have run `findClass` on such threads, mostly on Android 7.0 and 7.1. So
// constant propagation must keep the `if-eqz` that d8 compiles from the null
// check in
//
//   Thread t = Thread.currentThread();
//   if (t != null) {
//     id |= t.getId() << 32;
//   }
TEST_F(KnownNonNullReturnsPropagationTest, CurrentThreadNullCheckKept) {
  const auto* code_str = R"(
    (
      (load-param-wide v3)
      (invoke-static () "Ljava/lang/Thread;.currentThread:()Ljava/lang/Thread;")
      (move-result-object v0)
      (if-eqz v0 :done)
      (invoke-virtual (v0) "Ljava/lang/Thread;.getId:()J")
      (move-result-wide v0)
      (const v2 32)
      (shl-long v0 v0 v2)
      (or-long v3 v3 v0)
      (:done)
      (return-wide v3)
    )
  )";

  auto code = assembler::ircode_from_string(code_str);
  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}
