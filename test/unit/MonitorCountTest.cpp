/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "IRAssembler.h"
#include "IRCode.h"
#include "MonitorCount.h"
#include "RedexTest.h"

using namespace monitor_count;

class MonitorCountTest : public RedexTest {};

TEST_F(MonitorCountTest, good1) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (monitor-enter v0)

      (.try_start a)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (.try_end a)

      (.catch (a))
      (monitor-exit v0)
      (return-void)
    )
  )");
  code->build_cfg();

  EXPECT_EQ(find_synchronized_throw_outside_catch_all(*code), nullptr);

  auto sketchy_insns = Analyzer(code->cfg()).get_sketchy_instructions();
  EXPECT_TRUE(sketchy_insns.empty());
}

TEST_F(MonitorCountTest, noCatch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (monitor-enter v0)

      (.try_start a)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (.try_end a)
      (check-cast v0 "LBar;")
      (move-result-pseudo-object v1)

      (.catch (a))
      (monitor-exit v0)
      (return-void)
    )
  )");
  code->build_cfg();

  auto* bad_insn = find_synchronized_throw_outside_catch_all(*code);
  ASSERT_NE(bad_insn, nullptr);
  EXPECT_EQ(bad_insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(bad_insn->get_type(), DexType::get_type("LBar;"));

  auto sketchy_insns = Analyzer(code->cfg()).get_sketchy_instructions();
  EXPECT_EQ(sketchy_insns.size(), 1);
  EXPECT_EQ(sketchy_insns.front()->insn, bad_insn);
}

TEST_F(MonitorCountTest, catchButNotCatchAll) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (monitor-enter v0)

      (.try_start a)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v1)
      (.try_end a)

      (.catch (a) "LMyThrowable;")
      (monitor-exit v0)
      (return-void)
    )
  )");
  code->build_cfg();

  auto* bad_insn = find_synchronized_throw_outside_catch_all(*code);
  ASSERT_NE(bad_insn, nullptr);
  EXPECT_EQ(bad_insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(bad_insn->get_type(), DexType::get_type("LFoo;"));

  auto sketchy_insns = Analyzer(code->cfg()).get_sketchy_instructions();
  EXPECT_EQ(sketchy_insns.size(), 1);
  EXPECT_EQ(sketchy_insns.front()->insn, bad_insn);
}

TEST_F(MonitorCountTest, monitorMismatchesBranchy) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (:l0)
      (monitor-enter v0)
      (goto :l0)
    )
  )");
  code->build_cfg();

  auto blocks = Analyzer(code->cfg()).get_monitor_mismatches();
  ASSERT_EQ(blocks.size(), 1);
}

TEST_F(MonitorCountTest, monitorMismatchesReturn) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (monitor-enter v0)
      (return-void)
    )
  )");
  code->build_cfg();

  auto blocks = Analyzer(code->cfg()).get_monitor_mismatches();
  ASSERT_EQ(blocks.size(), 1);
}

TEST_F(MonitorCountTest,
       cannotInlineTypedTryWhereCallerHoldsMonitorWithoutTry) {
  auto caller = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (monitor-enter v0)
      (invoke-static () "LFoo;.callee:()V")
      (monitor-exit v0)
      (return-void)
    )
  )");
  caller->build_cfg();
  auto callee = assembler::ircode_from_string(R"(
    (
      (.try_start a)
      (invoke-static () "LFoo;.f:()V")
      (.try_end a)
      (return-void)

      (.catch (a) "Ljava/io/IOException;")
      (return-void)
    )
  )");
  callee->build_cfg();
  const IRInstruction* invoke = nullptr;
  for (const auto& mie : cfg::InstructionIterable(caller->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      invoke = mie.insn;
    }
  }
  ASSERT_NE(invoke, nullptr);
  // After inlining, f() would be in a try region without a catch-all while
  // the monitor is held, which the verifier rejects.
  EXPECT_TRUE(cannot_inline_sketchy_code(caller->cfg(), callee->cfg(), invoke));
}

TEST_F(MonitorCountTest, cannotInlineMonitorWithoutTryIntoTypedTry) {
  auto caller = assembler::ircode_from_string(R"(
    (
      (.try_start a)
      (invoke-static () "LFoo;.callee:()V")
      (.try_end a)
      (return-void)

      (.catch (a) "Ljava/io/IOException;")
      (return-void)
    )
  )");
  caller->build_cfg();
  auto callee = assembler::ircode_from_string(R"(
    (
      (sget-object "LFoo;.lock:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (monitor-enter v0)
      (invoke-static () "LFoo;.f:()V")
      (monitor-exit v0)
      (return-void)
    )
  )");
  callee->build_cfg();
  const IRInstruction* invoke = nullptr;
  for (const auto& mie : cfg::InstructionIterable(caller->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      invoke = mie.insn;
    }
  }
  ASSERT_NE(invoke, nullptr);
  // After inlining, f() would be in a try region without a catch-all while
  // the monitor is held, which the verifier rejects.
  EXPECT_TRUE(cannot_inline_sketchy_code(caller->cfg(), callee->cfg(), invoke));
}

TEST_F(MonitorCountTest, cannotInlineMonitorWithoutTryIntoCatchAllTry) {
  auto caller = assembler::ircode_from_string(R"(
    (
      (load-param-object v1)
      (.try_start a)
      (invoke-static () "LFoo;.callee:()V")
      (.try_end a)
      (return-void)

      (.catch (a))
      (move-exception v0)
      (invoke-static (v1) "LFoo;.unlock:(Ljava/lang/Object;)V")
      (throw v0)
    )
  )");
  caller->build_cfg();
  auto callee = assembler::ircode_from_string(R"(
    (
      (sget-object "LFoo;.lock:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (monitor-enter v0)
      (invoke-static () "LFoo;.outlined:()V")
      (monitor-exit v0)
      (return-void)
    )
  )");
  callee->build_cfg();
  const IRInstruction* invoke = nullptr;
  for (const auto& mie : cfg::InstructionIterable(caller->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
        mie.insn->srcs_size() == 0) {
      invoke = mie.insn;
    }
  }
  ASSERT_NE(invoke, nullptr);
  // After inlining, the caller's handler would be entered both with and
  // without the callee's monitor, which the verifier rejects.
  EXPECT_TRUE(cannot_inline_sketchy_code(caller->cfg(), callee->cfg(), invoke));
}
