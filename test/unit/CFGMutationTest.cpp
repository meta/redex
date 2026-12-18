/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "CFGMutation.h"
#include "ControlFlow.h"
#include "DexAsm.h"
#include "IRAssembler.h"
#include "IRInstruction.h"
#include "RedexTest.h"

#include <functional>
#include <iterator>

using namespace cfg;
using namespace dex_asm;
using namespace opcode;

namespace {

/// \return an iterator to the nth instruction in the control flow graph,
///     assuming it exists.
InstructionIterator nth_insn(ControlFlowGraph& cfg, size_t nth) {
  auto ii = cfg::InstructionIterable(cfg);
  auto it = ii.begin();
  std::advance(it, nth);
  return it;
}

/// Test that the mutation to the control flow graph representation of \p actual
/// results in the \p expected IR.
///
/// \p m A function that mutates the CFG given to it.
/// \p actual The actual state of the IR before the mutation has been applied,
///     as an s-expression.
/// \p expected The expected state of the IR after the mutation has been
///     applied, as an s-expression.
void EXPECT_MUTATION(const std::function<void(ControlFlowGraph&)>& m,
                     const char* actual,
                     const char* expected) {
  auto actual_ir = assembler::ircode_from_string(actual);
  const auto expected_ir = assembler::ircode_from_string(expected);

  actual_ir->build_cfg();
  auto& cfg = actual_ir->cfg();

  // Run body of test (that performs the mutation).
  m(cfg);

  // The mutation may introduce more register uses, so recompute them.
  cfg.recompute_registers_size();

  actual_ir->clear_cfg();
  EXPECT_CODE_EQ(expected_ir.get(), actual_ir.get());
}

class CFGMutationTest : public RedexTest {};

TEST_F(CFGMutationTest, InsertBefore) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        m.insert_before(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertAfter) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, Replacing) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        m.replace(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, AdjacentChanges) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.insert_after(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {3_v, 3_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, Flush) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.flush();
        m.insert_after(nth_insn(cfg, 2), {dasm(OPCODE_CONST, {3_v, 3_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertReturn) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        auto const_1 = nth_insn(cfg, 2);
        EXPECT_EQ(const_1->insn->opcode(), OPCODE_CONST);
        EXPECT_EQ(const_1->insn->get_literal(), 1);

        auto const_2 = nth_insn(cfg, 4);
        EXPECT_EQ(const_2->insn->opcode(), OPCODE_CONST);
        EXPECT_EQ(const_2->insn->get_literal(), 2);

        m.insert_before(const_2, {dasm(OPCODE_CONST, {1_v, 1_L})});

        m.insert_before(const_1, {dasm(OPCODE_RETURN_VOID)});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (if-eqz v0 :l1)
        (const v1 1)
        (return-void)
        (:l1)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (if-eqz v0 :l1)
        (return-void)
        (:l1)
        (const v1 1)
        (const v2 2)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertMayThrow) {
  DexType* const Object = DexType::make_type("Ljava/lang/Object;");

  // Need a may_throw instruction to work with.
  ASSERT_TRUE(opcode::may_throw(OPCODE_INSTANCE_OF));

  EXPECT_MUTATION(
      [Object](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_after(nth_insn(cfg, 0),
                       {dasm(OPCODE_INSTANCE_OF, Object, {0_v}),
                        dasm(IOPCODE_MOVE_RESULT_PSEUDO, {1_v})});

        m.replace(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {2_v, 2_L})});

        m.insert_before(nth_insn(cfg, 2), {dasm(OPCODE_CONST, {3_v, 3_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v1 1)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (instance-of v0 "Ljava/lang/Object;")
        (move-result-pseudo v1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, ReplaceHasMovePseudo) {
  // When an instruction with an associated move-result-pseudo is replaced, the
  // move-result is also removed. The flushing logic needs to be mindful of this
  // detail.

  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.replace(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {1_v, 1_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (instance-of v0 "Ljava/lang/Object;")
        (move-result-pseudo v1)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, MultipleInsertsAfter) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {2_v, 2_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v3 3)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, MultipleInsertsBefore) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_before(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.insert_before(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {2_v, 2_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v3 3)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v1 1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, MultipleChanges) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {2_v, 2_L})});
        m.insert_before(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {3_v, 3_L})});
        m.replace(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v1 1)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, Positions) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        auto dbg_pos = std::make_unique<DexPosition>(
            DexString::make_string("RedexGenerated"), 1);
        dbg_pos->bind(DexString::make_string("method_name"));

        m.insert_after(nth_insn(cfg, 0), std::move(dbg_pos));

        dbg_pos = std::make_unique<DexPosition>(
            DexString::make_string("RedexGenerated"), 0);
        dbg_pos->bind(DexString::make_string("method_name"));
        m.insert_before(nth_insn(cfg, 0), std::move(dbg_pos));

        m.insert_before(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {2_v, 2_L})});
        m.replace(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (.pos:dbg_0 method_name RedexGenerated 0)
        (const v1 1)
        (.pos:dbg_1 method_name RedexGenerated 1)
        (const v2 2)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertBeforeInstanceOf) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_before(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {0_v, 0_L})});

        m.flush();
      },
      /* ACTUAL */ R"((
        (instance-of v0 "Ljava/lang/Object;")
        (move-result-pseudo v1)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (instance-of v0 "Ljava/lang/Object;")
        (move-result-pseudo v1)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, Clear) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        m.insert_after(nth_insn(cfg, 0), {dasm(OPCODE_CONST, {1_v, 1_L})});
        m.clear();

        m.insert_after(nth_insn(cfg, 1), {dasm(OPCODE_CONST, {3_v, 3_L})});
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (const v2 2)
        (const v3 3)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertBeforeVariant) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);

        std::vector<cfg::ControlFlowGraph::InsertVariant> tmp;

        const auto* mref = DexString::make_string("LFoo;.bar:()V");
        const auto* sref = DexString::make_string("foo");

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 1));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 0));

        tmp.emplace_back(dasm(OPCODE_CONST, {1_v, 1_L}));

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 2));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 1));

        tmp.emplace_back(dasm(OPCODE_CONST, {2_v, 2_L}));

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 3));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 2));

        m.insert_before_var(nth_insn(cfg, 1), std::move(tmp));
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (.pos:dbg_1 foo foo 1)
        (.src_block "LFoo;.bar:()V" 0)
        (const v1 1)
        (.pos:dbg_1 foo foo 2)
        (.src_block "LFoo;.bar:()V" 1)
        (const v2 2)
        (.pos:dbg_1 foo foo 3)
        (.src_block "LFoo;.bar:()V" 2)
        (const v2 2)
        (return-void)
      ))");
}

TEST_F(CFGMutationTest, InsertAfterVariant) {
  EXPECT_MUTATION(
      [](ControlFlowGraph& cfg) {
        CFGMutation m(cfg);
        std::vector<cfg::ControlFlowGraph::InsertVariant> tmp;

        const auto* mref = DexString::make_string("LFoo;.bar:()V");
        const auto* sref = DexString::make_string("foo");

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 1));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 0));

        tmp.emplace_back(dasm(OPCODE_CONST, {1_v, 1_L}));

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 2));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 1));

        tmp.emplace_back(dasm(OPCODE_CONST, {2_v, 2_L}));

        tmp.emplace_back(std::make_unique<DexPosition>(sref, sref, 3));
        tmp.emplace_back(std::make_unique<SourceBlock>(mref, 2));

        m.insert_after_var(nth_insn(cfg, 0), std::move(tmp));
        m.flush();
      },
      /* ACTUAL */ R"((
        (const v0 0)
        (const v2 2)
        (return-void)
      ))",
      /* EXPECTED */ R"((
        (const v0 0)
        (.pos:dbg_1 foo foo 1)
        (.src_block "LFoo;.bar:()V" 0)
        (const v1 1)
        (.pos:dbg_1 foo foo 2)
        (.src_block "LFoo;.bar:()V" 1)
        (const v2 2)
        (.pos:dbg_1 foo foo 3)
        (.src_block "LFoo;.bar:()V" 2)
        (const v2 2)
        (return-void)
      ))");
}

// The changes of a block apply in instruction order, whatever order they were
// added in. A change's effect can depend on the changes applied before it:
// when `ControlFlowGraph::insert` adds an instruction that may throw to a block
// without throw edges, the code after it can get a copy of the last source
// block before it, but not when another instruction that may throw comes
// between them.
// Each untouched `aput-object` stops that search, so each `check-cast` after
// the first gets a copy only from the replacement before it.
TEST_F(CFGMutationTest, ReplacesInInstructionOrder) {
  DexType* const Object = DexType::make_type("Ljava/lang/Object;");

  for (bool reverse : {false, true}) {
    EXPECT_MUTATION(
        [Object, reverse](ControlFlowGraph& cfg) {
          std::vector<InstructionIterator> aputs;
          auto ii = cfg::InstructionIterable(cfg);
          for (auto it = ii.begin(); it != ii.end(); ++it) {
            if (it->insn->opcode() == OPCODE_APUT_OBJECT) {
              aputs.push_back(it);
            }
          }
          ASSERT_EQ(aputs.size(), 6);

          CFGMutation m(cfg);
          for (size_t i = 0; i < aputs.size(); ++i) {
            size_t index = reverse ? aputs.size() - 1 - i : i;
            m.replace(aputs[index],
                      {dasm(OPCODE_CHECK_CAST, Object, {1_v}),
                       dasm(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT,
                            {{VREG, static_cast<int64_t>(10 + index)}})});
          }
          m.flush();
        },
        /* ACTUAL */ R"((
          (load-param-object v0)
          (load-param-object v1)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 1 (0.5 1.0))
          (const v2 0)
          (aput-object v1 v0 v2)
          (const v2 1)
          (aput-object v1 v0 v2)
          (const v2 2)
          (aput-object v1 v0 v2)
          (const v2 3)
          (aput-object v1 v0 v2)
          (const v2 4)
          (aput-object v1 v0 v2)
          (const v2 5)
          (aput-object v1 v0 v2)
          (return-void)
        ))",
        /* EXPECTED */ R"((
          (load-param-object v0)
          (load-param-object v1)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 1 (0.5 1.0))
          (const v2 0)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v10)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (const v2 1)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v11)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (const v2 2)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v12)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (const v2 3)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v13)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (const v2 4)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v14)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (const v2 5)
          (check-cast v1 "Ljava/lang/Object;")
          (move-result-pseudo-object v15)
          (.src_block "LFoo;.bar:([Ljava/lang/Object;Ljava/lang/Object;)V" 4294967295 (0.5 1.0))
          (return-void)
        ))");
  }
}

// Inserting both before and after an instruction replaces it with a copy.
// When the instruction may throw and its block has throw edges, the copy ends
// the block and splits it, and the other changes of the block still apply.
TEST_F(CFGMutationTest, InsertsAroundInstructionThatEndsBlock) {
  for (bool reverse : {false, true}) {
    EXPECT_MUTATION(
        [reverse](ControlFlowGraph& cfg) {
          auto first = nth_insn(cfg, 2);
          auto aput = nth_insn(cfg, 3);
          ASSERT_EQ(aput->insn->opcode(), OPCODE_APUT_OBJECT);
          CFGMutation m(cfg);
          if (reverse) {
            m.insert_before(first, {dasm(OPCODE_CONST, {3_v, 3_L})});
          }
          m.insert_before(aput, {dasm(OPCODE_CONST, {4_v, 4_L})});
          m.insert_after(aput, {dasm(OPCODE_CONST, {5_v, 5_L})});
          if (!reverse) {
            m.insert_before(first, {dasm(OPCODE_CONST, {3_v, 3_L})});
          }
          m.flush();
        },
        /* ACTUAL */ R"((
          (load-param-object v0)
          (load-param-object v1)
          (.try_start a)
          (const v2 0)
          (aput-object v1 v0 v2)
          (.try_end a)
          (return-void)
          (.catch (a))
          (return-void)
        ))",
        /* EXPECTED */ R"((
          (load-param-object v0)
          (load-param-object v1)
          (.try_start a)
          (const v3 3)
          (const v2 0)
          (const v4 4)
          (aput-object v1 v0 v2)
          (goto :after)
          (.try_end a)
          (.catch (a))
          (return-void)
          (:after)
          (const v5 5)
          (return-void)
        ))");
  }
}

} // namespace
