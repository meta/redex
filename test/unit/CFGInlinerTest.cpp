/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "CFGInliner.h"
#include "ControlFlow.h"
#include "CppUtil.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"

cfg::InstructionIterator get_invoke(cfg::ControlFlowGraph* cfg) {
  auto iterable = cfg::InstructionIterable(*cfg);
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (opcode::is_a_method_invoke(it->insn->opcode())) {
      return it;
    }
  }
  always_assert_log(false, "can't find invoke in %s", SHOW(*cfg));
}

void test_inliner(const std::string& caller_str,
                  const std::string& callee_str,
                  const std::string& expected_str,
                  DexType* needs_receiver_cast = nullptr,
                  DexType* needs_init_class = nullptr) {
  auto caller_code = assembler::ircode_from_string(caller_str);
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();

  auto callee_code = assembler::ircode_from_string(callee_str);
  callee_code->build_cfg();
  auto& callee = callee_code->cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              needs_receiver_cast,
                              needs_init_class,
                              callee,
                              caller.get_registers_size());

  auto expected_code = assembler::ircode_from_string(expected_str);

  const std::string& final_cfg = show(caller);
  caller_code->clear_cfg();
  EXPECT_EQ(assembler::to_string(expected_code.get()),
            assembler::to_string(caller_code.get()))
      << final_cfg;
}

class CFGInlinerTest : public RedexTest {};

// A position's `parent` must itself be a position present in this CFG --
// `ControlFlowGraph::no_dangling_dex_positions` asserts exactly that, and it
// runs on every `sanity_check`, so a parent that lives nowhere in the block
// list crashes any later pass that inlines this code.
//
// Inlining is where the invariant is easiest to break: every callee position
// without a parent is given one pointing at the callsite. Point it at a fresh
// copy instead of the callsite position itself and the copy is owned by
// nothing and reachable from nothing, which leaks it as well.
TEST_F(CFGInlinerTest, inlined_positions_parent_stays_in_the_cfg) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.pos:dbg_call "LFoo;.caller:()V" Foo.java 10)
      (const v0 0)
      (invoke-static () "LFoo;.callee:()V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();

  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.pos:dbg_leaf "LFoo;.callee:()V" Foo.java 20)
      (const v1 1)
      (return-void)
    )
  )");
  callee_code->build_cfg();
  auto& callee = callee_code->cfg();

  cfg::CFGInliner::inline_cfg(&caller, get_invoke(&caller), nullptr, nullptr,
                              callee, caller.get_registers_size());

  UnorderedSet<DexPosition*> present;
  for (auto* b : caller.blocks()) {
    for (auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        present.insert(mie.pos.get());
      }
    }
  }
  ASSERT_FALSE(present.empty()) << show(caller);

  size_t checked = 0;
  for (auto* b : caller.blocks()) {
    for (auto& mie : *b) {
      if (mie.type != MFLOW_POSITION || mie.pos->parent == nullptr) {
        continue;
      }
      checked++;
      EXPECT_EQ(present.count(mie.pos->parent), 1u)
          << "parent " << mie.pos->parent
          << " is not a position in this CFG: " << show(caller);
    }
  }
  // Without a parented position the loop above is vacuous, and the test would
  // pass against the very bug it exists for.
  EXPECT_GT(checked, 0u) << "no inlined position received a parent: "
                         << show(caller);
}

TEST_F(CFGInlinerTest, partial_inline_fallback_keeps_exact_callsite_position) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.pos:callsite "LFoo;.caller:()V" Foo.java 10)
      (invoke-static () "LFoo;.partial:()V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();

  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.pos:fallback "LFoo;.partial:()V" PartiallyInlinedSource 0)
      (invoke-static () "LFoo;.partial:()V")
      (return-void)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller, get_invoke(&caller), nullptr, nullptr,
                              callee_code->cfg(), caller.get_registers_size());

  auto instructions = cfg::InstructionIterable(caller);
  size_t fallback_invokes = 0;
  for (auto it = instructions.begin(); it != instructions.end(); ++it) {
    if (!opcode::is_a_method_invoke(it->insn->opcode())) {
      continue;
    }
    ++fallback_invokes;
    auto* position = caller.get_dbg_pos(it);
    ASSERT_NE(position, nullptr);
    EXPECT_EQ(position->file, DexString::make_string("Foo.java"));
    EXPECT_EQ(position->line, 10u);
    EXPECT_FALSE(position->is_synthetic());
    EXPECT_FALSE(position->is_unreliable());
  }
  EXPECT_EQ(fallback_invokes, 1u);
}

TEST_F(CFGInlinerTest, simple) {
  const auto* const caller_str = R"(
    (
      (invoke-static () "LCls;.foo:()V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, with_regs) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (invoke-static () "LCls;.foo:()V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (const v0 1)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (const v1 1)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, with_args) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "LCls;.foo:(I)V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (move v1 v0)
      (const v2 1)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, with_returns) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (invoke-static () "LCls;.foo:()I")
      (move-result v1)
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (const v0 1)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (const v2 1)
      (move v1 v2)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, with_args_and_returns) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "LCls;.foo:(I)I")
      (move-result v0)
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (add-int v0 v0 v1)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (move v1 v0)
      (const v2 1)
      (add-int v1 v1 v2)
      (move v0 v1)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, multi_return) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (const v1 10)
      (invoke-static (v0 v1) "LCls;.max:(II)I")
      (move-result v2)
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      ; max
      (load-param v0)
      (load-param v1)
      (if-ge v0 v1 :true)

      (return v1)

      (:true)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (const v1 10)
      (move v3 v0)
      (move v4 v1)
      (if-ge v3 v4 :true)

      (move v2 v4)

      (:exit)
      (return-void)

      (:true)
      (move v2 v3)
      (goto :exit)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, multi_return_wide) {
  const auto* const caller_str = R"(
    (
      (const-wide v0 0)
      (const-wide v2 10)
      (invoke-static (v0 v2) "LCls;.max:(JJ)J")
      (move-result-wide v0)
      (return-wide v0)
    )
  )";
  const auto* const callee_str = R"(
    (
      ; max
      (load-param-wide v0)
      (load-param-wide v2)
      (cmp-long v4 v0 v2)
      (if-gtz v4 :true)

      (return-wide v2)

      (:true)
      (return-wide v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const-wide v0 0)
      (const-wide v2 10)

      (move-wide v4 v0)
      (move-wide v6 v2)
      (cmp-long v8 v4 v6)
      (if-gtz v8 :true)

      (move-wide v0 v6)

      (:exit)
      (return-wide v0)

      (:true)
      (move-wide v0 v4)
      (goto :exit)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, multi_return_object) {
  const auto* const caller_str = R"(
    (
      (invoke-static () "LCls;.randObj:()Ljava/lang/Object;")
      (move-result v0)
      (return-object v0)
    )
  )";
  const auto* const callee_str = R"(
    (
      (new-instance "Ljava/util/Random;")
      (move-result-pseudo v0)
      (invoke-virtual (v0) "Ljava/util/Random;.nextBoolean:()Z")
      (move-result-pseudo v0)
      (if-nez v0 :true)

      (new-instance "LFoo;")
      (move-result-pseudo-object v0)
      (return-object v0)

      (:true)
      (new-instance "LBar;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (new-instance "Ljava/util/Random;")
      (move-result-pseudo v1)
      (invoke-virtual (v1) "Ljava/util/Random;.nextBoolean:()Z")
      (move-result-pseudo v1)
      (if-nez v1 :true)

      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (move-object v0 v1)

      (:exit)
      (return-object v0)

      (:true)
      (new-instance "LBar;")
      (move-result-pseudo-object v1)
      (move-object v0 v1)
      (goto :exit)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, both_multi_block) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (const v1 10)
      (if-nez v1 :true)
      (return-void)

      (:true)
      (invoke-static (v0 v1) "LCls;.max:(II)I")
      (move-result v2)
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      ; max
      (load-param v0)
      (load-param v1)
      (if-ge v0 v1 :true)

      (return v1)

      (:true)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (const v1 10)
      (if-nez v1 :outer_true)
      (return-void)

      (:outer_true)
      (move v3 v0)
      (move v4 v1)
      (if-ge v3 v4 :true)

      (move v2 v4)
      (:exit)
      (return-void)

      (:true)
      (move v2 v3)
      (goto :exit)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, callee_diamond_caller_loop) {
  const auto* const caller_str = R"(
    (
      (const v0 10)

      (:loop)
      (if-eqz v0 :end)
      (invoke-static (v0) "LCls;.foo:(I)I")
      (move-result v1)
      (add-int v0 v0 v1)
      (goto :loop)

      (:end)
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (if-nez v0 :true)
      (const v0 0)
      (goto :end)

      (:true)
      (const v0 -1)

      (:end)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 10)

      (:loop)
      (if-eqz v0 :end)

      ; callee starts here
      (move v2 v0)
      (if-nez v2 :true)
      (const v2 0)

      (:inner_end)
      (move v1 v2)
      (add-int v0 v0 v1)
      (goto :loop)

      (:true)
      (const v2 -1)
      (goto :inner_end)

      (:end)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_simple) {
  const auto* const caller_str = R"(
    (
      (.try_start a)
      (iget v0 "LCls;.bar:I")
      (invoke-static () "LCls;.foo:()V")
      (return v0)
      (.try_end a)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (const v0 0)
      (throw v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (.try_start a)
      (iget v0 "LCls;.bar:I")
      (const v2 0)
      (throw v2)
      (.try_end a)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_with_return_reg) {
  const auto* const caller_str = R"(
    (
      (.try_start a)
      (iget v0 "LCls;.bar:I")
      (invoke-static () "LCls;.foo:()I")
      (.try_end a)
      (move-result v0)
      (return v0)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (const v0 0)
      (throw v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (.try_start a)
      (iget v0 "LCls;.bar:I")
      (const v2 0)
      (throw v2)
      (.try_end a)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_with_arg_and_return_regs) {
  const auto* const caller_str = R"(
    (
      (.try_start a)
      (invoke-static (v0) "LCls;.foo:(I)I")
      (move-result v0)
      (return v0)
      (.try_end a)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :thr)
      (return v0)

      (:thr)
      (throw v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (move v2 v0)
      (if-eqz v2 :thr)
      (move v0 v2)
      (return v0)

      (.try_start a)
      (:thr)
      (throw v2)

      (.try_end a)

      (.catch (a))
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_caller_catch_chain) {
  const auto* const caller_str = R"(
    (
      (.try_start a)
      (invoke-static (v0) "LCls;.foo:(I)I")
      (move-result v0)
      (return v0)
      (.try_end a)

      (.catch (b))
      (return v0)

      (.catch (a b) "LExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :thr)
      (return v0)

      (:thr)
      (throw v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (move v2 v0)
      (if-eqz v2 :thr)
      (move v0 v2)
      (return v0)

      (.try_start a)
      (:thr)
      (throw v2)

      (.try_end a)

      (.catch (b))
      (return v0)

      (.catch (a b) "LExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_with_may_throws) {
  const auto* const caller_str = R"(
    (
      (.try_start outer)
      (invoke-static () "LCls;.foo:()I")
      (move-result v0)
      (return v0)
      (.try_end outer)

      (.catch (all))
      (return v0)

      (.catch (outer all) "LOuterExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (.try_start inner)

      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (if-eqz v0 :thr)
      (return v0)

      (:thr)
      (throw v0)

      (.try_end inner)
      (.catch (inner) "LInnerExcept")
      (const v0 0)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (.try_start inner)
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v2)
      (if-eqz v2 :thr)
      (move v0 v2)

      (:exit)
      (return v0)

      (:thr)
      (throw v2)
      (.try_end inner)

      (.catch (inner outer) "LInnerExcept")
      (const v2 0)
      (move v0 v2)
      (goto :exit)

      (.catch (all))
      (return v0)

      (.catch (outer all) "LOuterExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_with_only_may_throws) {
  const auto* const caller_str = R"(
    (
      (.try_start outer)
      (invoke-static () "LCls;.foo:()I")
      (move-result v0)
      (return v0)
      (.try_end outer)

      (.catch (all))
      (return v0)

      (.catch (outer all) "LOuterExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (.try_start outer)

      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v2)
      (move v0 v2)

      (return v0)
      (.try_end outer)

      (.catch (all))
      (return v0)

      (.catch (outer all) "LOuterExcept;")
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, try_catch_callee_has_chain) {
  const auto* const caller_str = R"(
    (
      (.try_start outer)
      (invoke-static () "LCls;.foo:()I")
      (move-result v0)
      (return v0)
      (.try_end outer)

      (.catch (outer))
      (const v1 1)
      (return v1)
    )
  )";
  const auto* const callee_str = R"(
    (
      (.try_start inner1)
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (return v0)
      (.try_end inner1)

      (.catch (inner2) "LExcept2;")
      (const v0 1)
      (return v0)

      (.catch (inner1 inner2) "LExcept1;")
      (const v0 0)
      (return v0)
    )
  )";
  const auto* const expected_str = R"(
    (
      (.try_start inner1)
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v2)
      (move v0 v2)

      (:end_callee)
      (return v0)
      (.try_end inner1)

      (.catch (inner2 outer) "LExcept2;")
      (const v2 1)
      (move v0 v2)
      (goto :end_callee)

      (.catch (inner1 inner2) "LExcept1;")
      (const v2 0)
      (move v0 v2)
      (goto :end_callee)

      (.catch (outer))
      (const v1 1)
      (return v1)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, inf_loop) {
  const auto* const caller_str = R"(
    (
      (:lbl)
      (invoke-static () "LCls;.foo:()I")
      (goto :lbl)
    )
  )";
  const auto* const callee_str = R"(
    (
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (:lbl)
      (goto :lbl)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, cleanup_debug) {
  const auto* const caller_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "LCls;.foo:(I)V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)
      (.dbg DBG_START_LOCAL_EXTENDED 4 "will_not_be_removed" "Ljava/lang/Objects;" "sig")
      (.dbg DBG_START_LOCAL 5 "will_not_be_removed" "Ljava/lang/Objects;")
      (const v1 1)
      (.dbg DBG_END_LOCAL 3)
      (.dbg DBG_END_LOCAL 4)
      (.dbg DBG_RESTART_LOCAL 6)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (const v0 0)
      (move v1 v0)
      (.dbg DBG_START_LOCAL_EXTENDED 4 "will_not_be_removed" "Ljava/lang/Objects;" "sig")
      (.dbg DBG_START_LOCAL 5 "will_not_be_removed" "Ljava/lang/Objects;")
      (const v2 1)
      (.dbg DBG_END_LOCAL 4)
      (return-void)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(CFGInlinerTest, needs_receiver_cast) {
  const auto* const caller_str = R"(
    (
      (invoke-static (v0) "LCls;.foo:(LCls;)V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (load-param-object v0)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (move-object v0 v0)
      (check-cast v0 "LCls;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )";
  DexType* needs_receiver_cast = DexType::make_type("LCls;");
  test_inliner(caller_str, callee_str, expected_str, needs_receiver_cast);
}

TEST_F(CFGInlinerTest, needs_init_class) {
  const auto* const caller_str = R"(
    (
      (invoke-static () "LCls;.foo:()V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (init-class "LCls;")
      (return-void)
    )
  )";
  DexType* needs_receiver_cast = nullptr;
  DexType* needs_init_class = DexType::make_type("LCls;");
  test_inliner(caller_str,
               callee_str,
               expected_str,
               needs_receiver_cast,
               needs_init_class);
}

// Inlined into a try region, a callee block is split after each instruction
// that can throw, so that each part can get the caller's throw edges. Each new
// part runs as often as the part before it, and carries a copy of the source
// block that covered it in the callee.
TEST_F(CFGInlinerTest, try_catch_split_callee_blocks_keep_source_blocks) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (4.0 1.0))
      (.try_start outer)
      (invoke-static () "LCls;.foo:()Ljava/lang/Object;")
      (move-result-object v0)
      (.src_block "LCaller;.m:()V" 1 (4.0 1.0))
      (invoke-static (v0) "LCls;.use:(Ljava/lang/Object;)V")
      (.src_block "LCaller;.m:()V" 2 (4.0 1.0))
      (.try_end outer)
      (return-void)
      (.catch (outer) "LOuterExcept;")
      (.src_block "LCaller;.m:()V" 3 (0.0 0.0))
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  for (auto* block : caller.blocks()) {
    ASSERT_TRUE(source_blocks::has_source_blocks(block)) << show(caller);
  }
  // Outside a try region, the callee's straight-line code is one block, with
  // one source block, although it can throw in several places.
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()Ljava/lang/Object;" 0 (1.0 1.0))
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LCls;.use:(Ljava/lang/Object;)V")
      (return-object v0)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(
      &caller,
      get_invoke(&caller),
      /* needs_receiver_cast */ nullptr,
      /* needs_init_class */ DexType::make_type("LCls;"),
      callee_code->cfg(),
      caller.get_registers_size());

  const auto* callee_src =
      DexString::make_string("LCls;.foo:()Ljava/lang/Object;");
  // The callee's own source block, as the inliner scaled it.
  std::optional<SourceBlock::Val> callee_val;
  for (auto* block : caller.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    if (sb != nullptr && sb->src == callee_src &&
        sb->id != SourceBlock::kSyntheticId) {
      callee_val = sb->get_at(0);
    }
  }
  ASSERT_TRUE(callee_val.has_value()) << show(caller);
  size_t original = 0;
  size_t synthetic = 0;
  for (auto* block : caller.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << " has no source block:\n"
                           << show(caller);
    if (sb->src != callee_src) {
      continue;
    }
    EXPECT_EQ(sb->get_at(0), *callee_val) << show(caller);
    if (sb->id == SourceBlock::kSyntheticId) {
      ++synthetic;
    } else {
      ++original;
    }
  }
  // The `init-class` prologue gets a copy ahead of it and the `sget` keeps the
  // original; the call and the return each start a new block with a copy.
  EXPECT_EQ(original, 1u) << show(caller);
  EXPECT_EQ(synthetic, 3u) << show(caller);
}

// The caller's code after the call site moves to a block of its own, which
// runs as often as the call site.
TEST_F(CFGInlinerTest, code_after_the_call_site_keeps_a_source_block) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (4.0 1.0))
      (invoke-static () "LCls;.foo:()Ljava/lang/Object;")
      (move-result-object v0)
      (invoke-static (v0) "LCls;.use:(Ljava/lang/Object;)V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()Ljava/lang/Object;" 0 (4.0 1.0))
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size());

  const auto* caller_src = DexString::make_string("LCaller;.m:()V");
  size_t synthetic = 0;
  for (auto* block : caller.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << " has no source block:\n"
                           << show(caller);
    ASSERT_EQ(sb->vals_size, 1u);
    EXPECT_EQ(sb->get_at(0), SourceBlock::Val(4, 1)) << show(caller);
    if (sb->src == caller_src && sb->id == SourceBlock::kSyntheticId) {
      ++synthetic;
    }
  }
  EXPECT_EQ(synthetic, 1u) << show(caller);
}

namespace {

// The synthetic source blocks of `src` in `cfg`.
size_t count_synthetic_source_blocks(const cfg::ControlFlowGraph& cfg,
                                     const DexString* src) {
  size_t n = 0;
  for (const auto* block : cfg.blocks()) {
    for (const auto& mie : *block) {
      n += mie.type == MFLOW_SOURCE_BLOCK && mie.src_block->src == src &&
                   mie.src_block->id == SourceBlock::kSyntheticId
               ? 1
               : 0;
    }
  }
  return n;
}

// Whether the last source block of `src` before an instruction calling
// `callee` has the given id.
bool call_covered_by(const cfg::ControlFlowGraph& cfg,
                     const DexMethodRef* callee,
                     uint32_t id) {
  for (const auto* block : cfg.blocks()) {
    const SourceBlock* last = nullptr;
    for (const auto& mie : *block) {
      if (mie.type == MFLOW_SOURCE_BLOCK) {
        last = mie.src_block.get();
      } else if (mie.type == MFLOW_OPCODE &&
                 opcode::is_an_invoke(mie.insn->opcode()) &&
                 mie.insn->get_method() == callee) {
        return last != nullptr && last->id == id;
      }
    }
  }
  return false;
}

} // namespace

// A call at the end of its block leaves only its move-result behind the split,
// which inlining removes; that block gets no copy, so the join after it keeps
// its own source block.
TEST_F(CFGInlinerTest, move_result_only_split_gets_no_source_block) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (.src_block "LCaller;.m:(I)V" 0 (4.0 1.0))
      (if-eqz v1 :join)
      (.src_block "LCaller;.m:(I)V" 1 (3.0 1.0))
      (invoke-static () "LCls;.foo:()Ljava/lang/Object;")
      (move-result-object v0)
      (:join)
      (.src_block "LCaller;.m:(I)V" 2 (4.0 1.0))
      (invoke-static () "LCls;.bar:()V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()Ljava/lang/Object;" 0 (3.0 1.0))
      (const v0 0)
      (return-object v0)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size());

  const auto* caller_src = DexString::make_string("LCaller;.m:(I)V");
  EXPECT_EQ(count_synthetic_source_blocks(caller, caller_src), 0u)
      << show(caller);
  caller.simplify();
  EXPECT_TRUE(
      call_covered_by(caller, DexMethod::get_method("LCls;.bar:()V"), 2))
      << show(caller);
}

// A void callee whose last instruction is a call is split after that call in
// a try region, and inlining then removes the callee's `return-void`: the
// block left empty gets no copy, so the caller's code after the call keeps its
// own source block.
TEST_F(CFGInlinerTest, split_before_removed_return_gets_no_source_block) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (4.0 1.0))
      (.try_start outer)
      (invoke-static () "LCls;.foo:()V")
      (.try_end outer)
      (.src_block "LCaller;.m:()V" 1 (4.0 1.0))
      (invoke-static () "LCls;.bar:()V")
      (return-void)
      (.catch (outer) "LOuterExcept;")
      (.src_block "LCaller;.m:()V" 2 (0.0 0.0))
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()V" 0 (4.0 1.0))
      (invoke-static () "LCls;.baz:()V")
      (return-void)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size());

  const auto* callee_src = DexString::make_string("LCls;.foo:()V");
  EXPECT_EQ(count_synthetic_source_blocks(caller, callee_src), 0u)
      << show(caller);
  caller.simplify();
  EXPECT_TRUE(
      call_covered_by(caller, DexMethod::get_method("LCls;.bar:()V"), 1))
      << show(caller);
}

// A callee block that keeps only the move-result of the throwing instruction
// before it gets a copy after that move-result.
TEST_F(CFGInlinerTest, move_result_only_callee_split_gets_source_block) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (.src_block "LCaller;.m:(I)V" 0 (4.0 1.0))
      (.try_start outer)
      (invoke-static (v1) "LCls;.foo:(I)Ljava/lang/Object;")
      (move-result-object v0)
      (.try_end outer)
      (.src_block "LCaller;.m:(I)V" 1 (4.0 1.0))
      (return-void)
      (.catch (outer) "LOuterExcept;")
      (.src_block "LCaller;.m:(I)V" 2 (0.0 0.0))
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LCls;.foo:(I)Ljava/lang/Object;" 0 (4.0 1.0))
      (if-eqz v0 :other)
      (.src_block "LCls;.foo:(I)Ljava/lang/Object;" 1 (3.0 1.0))
      (sget-object "LCls;.a:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (:join)
      (.src_block "LCls;.foo:(I)Ljava/lang/Object;" 2 (4.0 1.0))
      (return-object v1)
      (:other)
      (.src_block "LCls;.foo:(I)Ljava/lang/Object;" 3 (1.0 1.0))
      (sget-object "LCls;.b:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (goto :join)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size());

  // Each field read's move-result is left alone in a block of its own, with
  // the copy after it, carrying the count of the read's path.
  std::map<std::string, float> count_by_field;
  for (auto* block : caller.blocks()) {
    auto first = block->get_first_insn();
    if (first == block->end() ||
        first->insn->opcode() != IOPCODE_MOVE_RESULT_PSEUDO_OBJECT) {
      continue;
    }
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << show(caller);
    EXPECT_EQ(sb->id, SourceBlock::kSyntheticId) << show(caller);
    EXPECT_EQ(source_blocks::get_last_source_block_before(block, first),
              nullptr)
        << show(caller);
    ASSERT_EQ(block->preds().size(), 1u) << show(caller);
    auto* read = block->preds()[0]->src()->get_last_insn()->insn;
    ASSERT_EQ(read->opcode(), OPCODE_SGET_OBJECT) << show(caller);
    count_by_field[read->get_field()->get_name()->str_copy()] =
        sb->get_val(0).value_or(-1);
  }
  EXPECT_EQ(count_by_field,
            (std::map<std::string, float>{{"a", 3.0f}, {"b", 1.0f}}))
      << show(caller);
}

// A constructor fence goes before the caller's code after the call and gets a
// copy of that code's source block, which inlining gives it at the end.
TEST_F(CFGInlinerTest, constructor_fence_gets_source_block_of_continuation) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (4.0 1.0))
      (new-instance "LCls;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LCls;.<init>:()V")
      (const v1 0)
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LCls;.<init>:()V" 0 (4.0 1.0))
      (return-void)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size(),
                              /* rewrite_invoke_super_callee */ nullptr,
                              /* needs_constructor_fence */ true);

  auto ii = cfg::InstructionIterable(caller);
  auto it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == IOPCODE_WRITE_BARRIER;
  });
  ASSERT_FALSE(it.is_end()) << show(caller);
  auto* sb =
      source_blocks::get_last_source_block_before(it.block(), it.unwrap());
  ASSERT_NE(sb, nullptr) << show(caller);
  EXPECT_EQ(sb->id, SourceBlock::kSyntheticId) << show(caller);
  EXPECT_EQ(sb->get_val(0), std::optional<float>(4.0f)) << show(caller);
}

// When the inliner splits before the call site, it gives the block that
// starts at the call site no copy once the call site is gone and a source
// block of its own covers what follows.
TEST_F(CFGInlinerTest, split_before_removed_call_site_gets_no_source_block) {
  struct InlineBefore : public cfg::CFGInlinerPlugin {
    bool inline_after() override { return false; }
  };
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (5.0 1.0))
      (const v1 0)
      (invoke-static () "LCls;.foo:()V")
      (.src_block "LCaller;.m:()V" 1 (3.0 1.0))
      (invoke-static () "LCls;.bar:()V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()V" 0 (5.0 1.0))
      (const v0 0)
      (return-void)
    )
  )");
  callee_code->build_cfg();

  InlineBefore plugin;
  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size(),
                              plugin);
  caller.simplify();

  EXPECT_TRUE(
      call_covered_by(caller, DexMethod::get_method("LCls;.bar:()V"), 1))
      << show(caller);
}

// With `disable_violation_fixes`, that block gets no source block, as before.
TEST_F(CFGInlinerTest,
       code_after_the_call_site_has_no_source_block_without_fixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCaller;.m:()V" 0 (4.0 1.0))
      (invoke-static () "LCls;.foo:()Ljava/lang/Object;")
      (move-result-object v0)
      (invoke-static (v0) "LCls;.use:(Ljava/lang/Object;)V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  auto& caller = caller_code->cfg();
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCls;.foo:()Ljava/lang/Object;" 0 (4.0 1.0))
      (sget-object "LCls;.field:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
  callee_code->build_cfg();

  cfg::CFGInliner::inline_cfg(&caller,
                              get_invoke(&caller),
                              /* needs_receiver_cast */ nullptr,
                              /* needs_init_class */ nullptr,
                              callee_code->cfg(),
                              caller.get_registers_size());

  // The caller's code after the call, the call of `use`, has no source block.
  const auto* use = DexMethod::get_method("LCls;.use:(Ljava/lang/Object;)V");
  size_t without = 0;
  for (auto* block : caller.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    if (sb != nullptr) {
      EXPECT_NE(sb->id, SourceBlock::kSyntheticId) << show(caller);
      continue;
    }
    ++without;
    bool calls_use = false;
    for (const auto& mie : InstructionIterable(block)) {
      calls_use |= opcode::is_an_invoke(mie.insn->opcode()) &&
                   mie.insn->get_method() == use;
    }
    EXPECT_TRUE(calls_use) << "B" << block->id() << ":\n" << show(caller);
  }
  EXPECT_EQ(without, 1u) << show(caller);
}

// The prologue the inliner adds to a callee -- a receiver cast or a class
// initialization -- can throw. When the call site is in a try region, the
// inliner splits the callee after every throwing instruction, so a copy of the
// callee's entry source block must precede the prologue to cover it, while the
// original stays with the callee's code. The prologue runs at the call, before
// the callee's first statement, so it keeps the call site's position.
void test_prologue_covered_in_try(DexType* needs_receiver_cast,
                                  DexType* needs_init_class,
                                  IROpcode prologue_op) {
  auto caller_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LCaller;.m:(LCls;)V" 0 (4 1))
      (.try_start outer)
      (.src_block "LCaller;.m:(LCls;)V" 1 (4 1))
      (.pos:dbg_call "LCaller;.m:(LCls;)V" Caller.java 10)
      (invoke-static (v0) "LCls;.f:(LCls;)V")
      (.try_end outer)
      (.src_block "LCaller;.m:(LCls;)V" 2 (4 1))
      (return-void)
      (.catch (outer) "LOuterExcept;")
      (.src_block "LCaller;.m:(LCls;)V" 3 (0 0))
      (return-void)
    )
  )");
  auto callee_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.pos:dbg_f "LCls;.f:(LCls;)V" Cls.java 20)
      (.src_block "LCls;.f:(LCls;)V" 0 (4 1))
      (invoke-static (v0) "LCls;.use:(LCls;)V")
      (return-void)
    )
  )");
  caller_code->build_cfg();
  callee_code->build_cfg();
  auto& caller = caller_code->cfg();
  for (auto* block : caller.blocks()) {
    ASSERT_NE(source_blocks::get_first_source_block(block), nullptr)
        << show(caller);
  }

  cfg::CFGInliner::inline_cfg(&caller, get_invoke(&caller), needs_receiver_cast,
                              needs_init_class, callee_code->cfg(),
                              caller.get_registers_size());

  auto ii = cfg::InstructionIterable(caller);
  auto it = std::find_if(ii.begin(), ii.end(), [&](const auto& mie) {
    return mie.insn->opcode() == prologue_op;
  });
  ASSERT_FALSE(it.is_end()) << show(caller);
  ASSERT_NE(caller.get_succ_edge_of_type(it.block(), cfg::EDGE_THROW), nullptr)
      << show(caller);
  auto* sb =
      source_blocks::get_last_source_block_before(it.block(), it.unwrap());
  ASSERT_NE(sb, nullptr) << show(caller);
  EXPECT_EQ(sb->src, DexString::make_string("LCls;.f:(LCls;)V"))
      << show(caller);
  EXPECT_EQ(sb->id, SourceBlock::kSyntheticId) << show(caller);
  EXPECT_EQ(sb->get_at(0), SourceBlock::Val(4, 1)) << show(caller);
  auto use = std::find_if(ii.begin(), ii.end(), [&](const auto& mie) {
    return mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
           mie.insn->get_method() ==
               DexMethod::make_method("LCls;.use:(LCls;)V");
  });
  ASSERT_FALSE(use.is_end()) << show(caller);
  auto* use_sb =
      source_blocks::get_last_source_block_before(use.block(), use.unwrap());
  ASSERT_NE(use_sb, nullptr) << show(caller);
  EXPECT_EQ(use_sb->src, DexString::make_string("LCls;.f:(LCls;)V"))
      << show(caller);
  EXPECT_EQ(use_sb->id, 0u) << show(caller);
  auto* pos = caller.get_dbg_pos(it);
  ASSERT_NE(pos, nullptr) << show(caller);
  EXPECT_EQ(pos->method, DexString::make_string("LCaller;.m:(LCls;)V"))
      << show(caller);
  // Every block with code has a source block; the one the callee's removed
  // `return-void` leaves empty does not need one.
  for (auto* block : caller.blocks()) {
    if (block->get_first_insn() == block->end()) {
      continue;
    }
    EXPECT_NE(source_blocks::get_first_source_block(block), nullptr)
        << "B" << block->id() << " has no source block:\n"
        << show(caller);
  }
}

TEST_F(CFGInlinerTest, init_class_covered_by_entry_source_block_in_try) {
  test_prologue_covered_in_try(/* needs_receiver_cast */ nullptr,
                               DexType::make_type("LCls;"), IOPCODE_INIT_CLASS);
}

TEST_F(CFGInlinerTest, receiver_cast_covered_by_entry_source_block_in_try) {
  test_prologue_covered_in_try(DexType::make_type("LCls;"),
                               /* needs_init_class */ nullptr,
                               OPCODE_CHECK_CAST);
}

// d8 compiles `static void foo() { do { work(); } while (cond()); }` to code
// whose first instruction is the loop header, so the callee's entry block has
// a back edge. The class initialization check belongs before the loop; inside
// the loop, the check would run on every iteration.
TEST_F(CFGInlinerTest, needs_init_class_callee_starts_with_loop) {
  const auto* const caller_str = R"(
    (
      (invoke-static () "LCls;.foo:()V")
      (return-void)
    )
  )";
  const auto* const callee_str = R"(
    (
      (:loop)
      (invoke-static () "LCls;.work:()V")
      (invoke-static () "LCls;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (init-class "LCls;")
      (:loop)
      (invoke-static () "LCls;.work:()V")
      (invoke-static () "LCls;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )";
  DexType* needs_receiver_cast = nullptr;
  DexType* needs_init_class = DexType::make_type("LCls;");
  test_inliner(caller_str,
               callee_str,
               expected_str,
               needs_receiver_cast,
               needs_init_class);
}
