/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <functional>
#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <memory>
#include <regex>
#include <sstream>

#include "ControlFlow.h"
#include "CppUtil.h"
#include "Debug.h"
#include "DexAsm.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRTemplate.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "Trace.h"

namespace cfg {

std::ostream& operator<<(std::ostream& os, const Block* b) {
  return os << b->id();
}

} // namespace cfg

using namespace cfg;
using namespace dex_asm;

class ControlFlowTest : public RedexTest {
 public:
  InstructionEquality m_equal = std::equal_to<const IRInstruction&>();
};

TEST_F(ControlFlowTest, findExitBlocks) {
  {
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b0})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b0);
  }
  {
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b1})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b1);
  }
  {
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b0, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b0})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b0);
  }
  {
    //   +---------+
    //   v         |
    // +---+     +---+     +---+
    // | 0 | --> | 1 | --> | 2 |
    // +---+     +---+     +---+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b0, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b2})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b2);
  }
  {
    //             +---------+
    //             v         |
    // +---+     +---+     +---+
    // | 0 | --> | 1 | --> | 2 |
    // +---+     +---+     +---+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.add_edge(b2, b1, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b1})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b1);
  }
  {
    //             +---------+
    //             v         |
    // +---+     +---+     +---+
    // | 0 | --> | 1 | --> | 2 |
    // +---+     +---+     +---+
    //   |
    //   |
    //   v
    // +---+
    // | 3 |
    // +---+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    auto* b3 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.add_edge(b2, b1, EDGE_GOTO);
    cfg.add_edge(b0, b3, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_THAT(cfg.real_exit_blocks(/* include_infinite_loops */ true),
                ::testing::UnorderedElementsAre(b1, b3))
        << show(cfg);
    EXPECT_EQ(cfg.exit_block()->id(), 4);
  }
  {
    //             +---------+
    //             v         |
    // +---+     +---+     +---+     +---+
    // | 0 | --> | 1 | --> | 2 | --> | 3 |
    // +---+     +---+     +---+     +---+
    //   ^                             |
    //   +-----------------------------+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    auto* b3 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.add_edge(b2, b1, EDGE_GOTO);
    cfg.add_edge(b2, b3, EDGE_GOTO);
    cfg.add_edge(b3, b0, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b0})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b0);
  }
  {
    //                 +---------+
    //                 v         |
    //     +---+     +---+     +---+
    //  +- | 0 | --> | 1 | --> | 2 |
    //  |  +---+     +---+     +---+
    //  |
    //  |    +---------+
    //  |    v         |
    //  |  +---+     +---+
    //  +> | 3 | --> | 4 |
    //     +---+     +---+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    auto* b3 = cfg.create_block();
    auto* b4 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.add_edge(b2, b1, EDGE_GOTO);
    cfg.add_edge(b0, b3, EDGE_GOTO);
    cfg.add_edge(b3, b4, EDGE_GOTO);
    cfg.add_edge(b4, b3, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_THAT(cfg.real_exit_blocks(/* include_infinite_loops */ true),
                ::testing::UnorderedElementsAre(b1, b3))
        << show(cfg);
    EXPECT_EQ(cfg.exit_block()->id(), 5);
  }
  {
    //                 +---------+
    //                 v         |
    //     +---+     +---+     +---+     +---+
    //  +- | 0 | --> | 1 | --> | 2 | --> | 5 |
    //  |  +---+     +---+     +---+     +---+
    //  |                                  ^
    //  |    +---------+                   |
    //  |    v         |                   |
    //  |  +---+     +---+                 |
    //  +> | 3 | --> | 4 | ----------------+
    //     +---+     +---+
    ControlFlowGraph cfg;
    auto* b0 = cfg.create_block();
    auto* b1 = cfg.create_block();
    auto* b2 = cfg.create_block();
    auto* b3 = cfg.create_block();
    auto* b4 = cfg.create_block();
    auto* b5 = cfg.create_block();
    cfg.set_entry_block(b0);
    cfg.add_edge(b0, b1, EDGE_GOTO);
    cfg.add_edge(b1, b2, EDGE_GOTO);
    cfg.add_edge(b2, b1, EDGE_GOTO);
    cfg.add_edge(b0, b3, EDGE_GOTO);
    cfg.add_edge(b3, b4, EDGE_GOTO);
    cfg.add_edge(b4, b3, EDGE_GOTO);
    cfg.add_edge(b4, b5, EDGE_GOTO);
    cfg.add_edge(b2, b5, EDGE_GOTO);
    cfg.calculate_exit_block();
    EXPECT_EQ(cfg.real_exit_blocks(/* include_infinite_loops */ true),
              std::vector<Block*>{b5})
        << show(cfg);
    EXPECT_EQ(cfg.exit_block(), b5);
  }
}

TEST_F(ControlFlowTest, iterate1) {
  auto code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");
  code->build_cfg();
  for (Block* b : code->cfg().blocks()) {
    EXPECT_NE(nullptr, b);
  }
  for (const auto& mie : cfg::InstructionIterable(code->cfg())) {
    EXPECT_EQ(OPCODE_RETURN_VOID, mie.insn->opcode());
  }
}

TEST_F(ControlFlowTest, iterate2) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)

     (:loop)
     (const v1 0)
     (if-gez v0 :if-true-label)
     (goto :loop) ; this goto is removed

     (:if-true-label)
     (return-void)
    )
)");
  code->build_cfg();
  for (Block* b : code->cfg().blocks()) {
    EXPECT_NE(nullptr, b);
  }

  // iterate within a block in the correct order
  // but visit the blocks in any order
  std::unordered_map<IRInstruction*, size_t> times_encountered;
  auto iterable = cfg::InstructionIterable(code->cfg());
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    EXPECT_FALSE(it.is_end());
    auto* insn = it->insn;
    auto op = insn->opcode();
    if (op == OPCODE_CONST) {
      EXPECT_EQ(OPCODE_IF_GEZ, std::next(it)->insn->opcode());
    }
    times_encountered[insn] += 1;
  }
  EXPECT_TRUE(iterable.end().is_end());
  EXPECT_EQ(4, times_encountered.size());
  for (const auto& entry : times_encountered) {
    EXPECT_EQ(1, entry.second);
  }
  TRACE(CFG, 1, "%s", SHOW(code->cfg()));
}

TEST_F(ControlFlowTest, iterate3) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)

     (:loop)
     (const v1 0)
     (if-gez v0 :if-true-label)
     (goto :loop) ; this goto is removed

     (:if-true-label)
     (return-void)
    )
)");
  code->build_cfg();
  // Check that ++ and -- agree
  auto iterable = cfg::InstructionIterable(code->cfg());
  std::stack<cfg::InstructionIterator> iterators;
  for (auto it = iterable.end(); it != iterable.begin(); --it) {
    iterators.push(it);
  }
  iterators.push(iterable.begin());
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    EXPECT_EQ(it, iterators.top());
    iterators.pop();
  }
  EXPECT_EQ(iterable.end(), iterators.top());
  iterators.pop();
  EXPECT_TRUE(iterators.empty());
}

// C++14 Null Forward Iterators
// Make sure the default constructed InstructionIterator compares equal
// to other default constructed InstructionIterator
//
// boost.org/doc/libs/1_58_0/doc/html/container/Cpp11_conformance.html
TEST_F(ControlFlowTest, nullForwardIterators) {
  auto code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  for (int i = 0; i < 100; i++) {
    auto* a = new cfg::InstructionIterable(cfg);
    EXPECT_TRUE(a->end() == cfg::InstructionIterable(cfg).end());
    delete a;
  }

  IRList::iterator a;
  IRList::iterator b;
  EXPECT_EQ(a, b);
  for (int i = 0; i < 100; i++) {
    auto* iterable = new cfg::InstructionIterable(cfg);
    EXPECT_EQ(a, iterable->end().unwrap());
    EXPECT_EQ(b, iterable->end().unwrap());
    delete iterable;
  }

  for (int i = 0; i < 100; i++) {
    auto* iterator = new ir_list::InstructionIterator();
    EXPECT_EQ(ir_list::InstructionIterator(), *iterator);
    delete iterator;
  }

  auto iterable = cfg::InstructionIterable(cfg);
  EXPECT_TRUE(iterable.end().is_end());
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    EXPECT_FALSE(it.is_end());
  }
}

TEST_F(ControlFlowTest, copyConstructibleIterator) {
  auto code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");
  code->build_cfg();
  ControlFlowGraph& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  std::optional<cfg::InstructionIterator> opt;
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    opt = it;
  }
}

TEST_F(ControlFlowTest, buildAndLinearizeNoChange) {
  const auto* str = R"(
    (
      (const v0 0)
      (const v1 1)
      (move v3 v0)
      (return v3)
    )
  )";
  auto input_code = assembler::ircode_from_string(str);
  auto expected_code = assembler::ircode_from_string(str);

  input_code->build_cfg();
  input_code->clear_cfg();

  EXPECT_CODE_EQ(expected_code.get(), input_code.get());
}

TEST_F(ControlFlowTest, infinite) {
  const auto* str = R"(
    (
      (:lbl)
      (goto :lbl)
    )
  )";
  auto input_code = assembler::ircode_from_string(str);
  auto expected_code = assembler::ircode_from_string(str);

  TRACE(CFG, 1, "%s", SHOW(input_code));
  input_code->build_cfg();
  TRACE(CFG, 1, "%s", SHOW(input_code->cfg()));
  input_code->clear_cfg();

  EXPECT_CODE_EQ(expected_code.get(), input_code.get());
}

TEST_F(ControlFlowTest, infinite2) {
  const auto* str = R"(
    (
      (:lbl)
      (const v0 0)
      (goto :lbl)
    )
  )";
  auto input_code = assembler::ircode_from_string(str);
  auto expected_code = assembler::ircode_from_string(str);

  input_code->build_cfg();
  TRACE(CFG, 1, "%s", SHOW(input_code->cfg()));
  input_code->clear_cfg();

  EXPECT_CODE_EQ(expected_code.get(), input_code.get());
}

TEST_F(ControlFlowTest, unreachable) {
  auto input_code = assembler::ircode_from_string(R"(
    (
      (:lbl)
      (return-void)

      (goto :lbl)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      ; cfg simplification removes the unreachable empty block
      (return-void)
    )
  )");

  input_code->build_cfg();
  TRACE(CFG, 1, "%s", SHOW(input_code->cfg()));
  input_code->clear_cfg();

  EXPECT_CODE_EQ(expected_code.get(), input_code.get());
}

TEST_F(ControlFlowTest, unreachable2) {
  auto input_code = assembler::ircode_from_string(R"(
    (
      (:lbl)
      (return-void)

      (const v0 0)
      (goto :lbl)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      ; cfg simplification removes the unreachable block
      (return-void)
    )
  )");

  input_code->build_cfg();
  TRACE(CFG, 1, "%s", SHOW(input_code->cfg()));
  input_code->clear_cfg();

  EXPECT_CODE_EQ(expected_code.get(), input_code.get());
}

TEST_F(ControlFlowTest, remove_non_branch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const-wide v2 1)
      (move v1 v0)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto iterable = cfg::InstructionIterable(cfg);
  std::vector<cfg::InstructionIterator> to_delete;
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST_WIDE) {
      to_delete.push_back(it);
    }
  }

  for (auto& it : to_delete) {
    cfg.remove_insn(it);
  }
  cfg.recompute_registers_size();

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (move v1 v0)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

void delete_if(ControlFlowGraph& cfg,
               const std::function<bool(IROpcode)>& predicate) {
  auto iterable = cfg::InstructionIterable(cfg);
  std::vector<cfg::InstructionIterator> to_delete;
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (predicate(it->insn->opcode())) {
      to_delete.push_back(it);
    }
  }

  for (auto& it : to_delete) {
    cfg.remove_insn(it);
  }
  cfg.recompute_registers_size();
}

TEST_F(ControlFlowTest, remove_non_branch_with_loop) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     ; implicit goto (:loop)

     (:loop)
     (const v1 0)
     (if-gez v0 :if-true-label)
     (goto :loop)

     (:if-true-label)
     (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op == OPCODE_CONST; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     ; implicit goto :loop

     (:loop)
     (if-gez v0 :if-true-label)
     (goto :loop)

     (:if-true-label)
     (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_branch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :lbl)
      (const v1 1)

      (:lbl)
      (return-void)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op == OPCODE_IF_EQZ; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_branch_with_loop) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)

     (:loop)
     (const v1 0)
     (if-gez v0 :loop)

     (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op == OPCODE_IF_GEZ; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (const v1 0)
     (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_all_but_return) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)

     (:loop)
     (const v1 0)
     (if-gez v0 :loop)

     (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op != OPCODE_RETURN_VOID; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_switch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (switch v0 (:a :b))

      (:exit)
      (return-void)

      (:a 0)
      (const v0 0)
      (goto :exit)

      (:b 1)
      (const v1 1)
      (goto :exit)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op == OPCODE_SWITCH; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_switch2) {
  auto code = assembler::ircode_from_string(R"(
    (
      (switch v0 (:a :b))
      (goto :exit)

      (:a 0)
      (const v0 0)
      (goto :exit)

      (:b 1)
      (const v1 1)
      (goto :exit)

      (:exit)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  delete_if(cfg, [](IROpcode op) { return op == OPCODE_SWITCH; });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_pred_edge_if) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:a 0)
      (const v0 1)
      (if-eqz v0 :end)

      (switch v0 (:a :b))

      (:b 1)
      (const v0 2)
      (if-eqz v0 :end)

      (const v0 3)

      (:end)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.delete_pred_edge_if(cfg.entry_block(), [](const cfg::Edge* e) {
    return e->type() == EDGE_BRANCH;
  });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (if-eqz v0 :end)

      (switch v0 (:b))

      (:b 1)
      (const v0 2)
      (if-eqz v0 :end)

      (const v0 3)

      (:end)
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, cleanup_after_deleting_branch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (if-eqz v0 :true)

      (const v0 0)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.delete_succ_edge_if(cfg.entry_block(), [](const cfg::Edge* e) {
    return e->type() == EDGE_BRANCH;
  });
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, cleanup_after_deleting_goto) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (if-eqz v0 :true)

      (const v0 0)

      (:true)
      (const v1 1)
      (return-void)
    )
)");

  code->build_cfg();

  auto& cfg = code->cfg();
  cfg.delete_succ_edge_if(cfg.entry_block(), [](const cfg::Edge* e) {
    return e->type() == EDGE_GOTO;
  });

  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (const v1 1)
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, remove_sget) {

  auto code = assembler::ircode_from_string(R"(
    (
      (sget Lcom/Foo.bar:I)
      (move-result-pseudo v0)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  auto iterable = cfg::InstructionIterable(cfg);
  std::vector<cfg::InstructionIterator> to_delete;
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (it->insn->opcode() == OPCODE_SGET) {
      to_delete.push_back(it);
    }
  }

  for (auto& it : to_delete) {
    cfg.remove_insn(it);
  }
  cfg.recompute_registers_size();

  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
)");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(ControlFlowTest, branchingness) {

  auto code = assembler::ircode_from_string(R"(
    (
      (const-string "one")
      (move-result-pseudo v0)
      (if-eqz v0 :a)

      (const-string "two")
      (move-result-pseudo v0)
      (goto :end)

      (:a)
      (const-string "three")
      (move-result-pseudo v0)

      (:end)
      (const-string "four")
      (move-result-pseudo v0)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  uint16_t blocks_checked = 0;
  for (Block* b : cfg.blocks()) {
    const auto str = b->get_first_insn()->insn->get_string()->str();
    if (str == "one") {
      EXPECT_EQ(opcode::BRANCH_IF, b->branchingness());
      ++blocks_checked;
    }
    if (str == "two" || str == "three") {
      EXPECT_EQ(opcode::BRANCH_GOTO, b->branchingness());
      ++blocks_checked;
    }
    if (str == "four") {
      EXPECT_EQ(opcode::BRANCH_RETURN, b->branchingness());
      ++blocks_checked;
    }
  }
  EXPECT_EQ(4, blocks_checked);
}

TEST_F(ControlFlowTest, empty_first_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (goto :exit)

      (add-int/lit v0 v0 1)

      (:exit)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();

  auto iterable = cfg::InstructionIterable(cfg);
  std::vector<cfg::InstructionIterator> to_delete;
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST) {
      // make the first block empty
      to_delete.push_back(it);
    }
  }
  for (const auto& it : to_delete) {
    cfg.remove_insn(it);
  }
  cfg.recompute_registers_size();

  for (const auto& mie : cfg::ConstInstructionIterable(code->cfg())) {
    std::cout << show(mie) << "\n";
  }
}

TEST_F(ControlFlowTest, exit_blocks) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :thr)
      (return-void)
      (:thr)
      (throw v0)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  EXPECT_EQ(2, cfg.real_exit_blocks().size());
  code->clear_cfg();
}

TEST_F(ControlFlowTest, exit_blocks_change) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :thr)
      (return-void)
      (:thr)
      (throw v0)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(2, cfg.real_exit_blocks().size());

  auto iterable = cfg::InstructionIterable(cfg);
  std::vector<cfg::Block*> to_delete;
  for (auto it = iterable.begin(); it != iterable.end(); ++it) {
    if (it->insn->opcode() == OPCODE_THROW) {
      to_delete.push_back(it.block());
    }
  }
  cfg.remove_blocks(to_delete);
  cfg.recompute_registers_size();

  EXPECT_EQ(1, cfg.real_exit_blocks().size());
  code->clear_cfg();
}

TEST_F(ControlFlowTest, remove_ghost_exit_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :thr)
      (return-void)
      (:thr)
      (throw v0)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(cfg.num_blocks(), 3);
  EXPECT_EQ(cfg.exit_block(), nullptr);
  cfg.calculate_exit_block();
  EXPECT_EQ(cfg.num_blocks(), 4);
  EXPECT_NE(cfg.exit_block(), nullptr);
  cfg.remove_block(cfg.exit_block());
  EXPECT_EQ(cfg.num_blocks(), 3);
  EXPECT_EQ(cfg.exit_block(), nullptr);
  code->clear_cfg();
}

TEST_F(ControlFlowTest, remove_real_exit_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (goto :next)
      (:next)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(cfg.num_blocks(), 2);
  EXPECT_EQ(cfg.exit_block(), nullptr);
  cfg.calculate_exit_block();
  EXPECT_EQ(cfg.num_blocks(), 2);
  EXPECT_NE(cfg.exit_block(), nullptr);
  cfg.remove_block(cfg.exit_block());
  EXPECT_EQ(cfg.num_blocks(), 1);
  EXPECT_EQ(cfg.exit_block(), nullptr);
  code->clear_cfg();
}

TEST_F(ControlFlowTest, replace_entry_block) {
  // The leading goto makes the entry block (:start) have a higher id than the
  // identical :other block.
  auto code = assembler::ircode_from_string(R"(
    (
      (goto :start)
      (:other)
      (const v0 1)
      (goto :join)
      (:start)
      (const v0 1)
      (:join)
      (invoke-static (v0) "LFoo;.use:(I)Z")
      (move-result v1)
      (if-eqz v1 :other)
      (return-void)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  auto* entry = cfg.entry_block();
  auto* join = entry->goes_to();
  ASSERT_NE(join, nullptr);
  auto* other = join->preds()[0]->src() == entry ? join->preds()[1]->src()
                                                 : join->preds()[0]->src();
  ASSERT_LT(other->id(), entry->id());

  cfg.replace_block(entry, other);
  EXPECT_EQ(cfg.entry_block(), other);
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (:other)
      (const v0 1)
      (invoke-static (v0) "LFoo;.use:(I)Z")
      (move-result v1)
      (if-eqz v1 :other)
      (return-void)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

TEST_F(ControlFlowTest, deep_copy1) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :thr)
      (return-void)
      (:thr)
      (throw v0)
    )
)");

  code->build_cfg();
  auto& orig = code->cfg();

  cfg::ControlFlowGraph copy;
  orig.deep_copy(&copy);
  EXPECT_TRUE(orig.structural_equals(copy));
  auto orig_list = orig.linearize();
  auto copy_list = copy.linearize();

  EXPECT_TRUE(orig_list->structural_equals(*copy_list, m_equal));
}

TEST_F(ControlFlowTest, structural_equals_switch_case_keys) {
  // The case keys live on the CFG edges, not on the switch instruction.
  constexpr const char* kSwitch = R"(
    (
      (load-param v0)
      (switch v0 (:a :b))
      (return-void)
      (:a $KEY_A)
      (const v1 10)
      (return-void)
      (:b $KEY_B)
      (const v1 20)
      (return-void)
    )
  )";
  auto make_code = [&](const std::string& key_a, const std::string& key_b) {
    return assembler::ircode_from_string(
        ir(kSwitch, {{"$KEY_A", key_a}, {"$KEY_B", key_b}}));
  };
  auto keys_0_1 = make_code("0", "1");
  auto keys_0_1_copy = make_code("0", "1");
  auto keys_1_2 = make_code("1", "2");
  EXPECT_FALSE(keys_0_1->structural_equals(*keys_1_2));

  keys_0_1->build_cfg();
  keys_0_1_copy->build_cfg();
  keys_1_2->build_cfg();
  EXPECT_TRUE(keys_0_1->cfg().structural_equals(keys_0_1_copy->cfg()));
  EXPECT_FALSE(keys_0_1->cfg().structural_equals(keys_1_2->cfg()));
}

TEST_F(ControlFlowTest, structural_equals_ignores_exit_block_cache) {
  // One exit: the exit block is the returning block itself.
  constexpr const char* kOneExit = R"(
    (
      (load-param v0)
      (return v0)
    )
  )";
  // Two exits: calculate_exit_block() adds a ghost exit block.
  constexpr const char* kTwoExits = R"(
    (
      (load-param v0)
      (if-eqz v0 :zero)
      (return v0)
      (:zero)
      (const v0 1)
      (return v0)
    )
  )";
  for (const auto* code_str : {kOneExit, kTwoExits}) {
    auto computed = assembler::ircode_from_string(code_str);
    auto lazy = assembler::ircode_from_string(code_str);
    computed->build_cfg();
    lazy->build_cfg();
    computed->cfg().calculate_exit_block();
    ASSERT_NE(computed->cfg().exit_block(), nullptr);
    ASSERT_EQ(lazy->cfg().exit_block(), nullptr);
    EXPECT_TRUE(lazy->cfg().structural_equals(computed->cfg())) << code_str;
    EXPECT_TRUE(computed->cfg().structural_equals(lazy->cfg())) << code_str;
  }
}

TEST_F(ControlFlowTest, structural_equals_block_pairing) {
  constexpr const char* kSwitch = R"(
    (
      (load-param v0)
      (switch v0 (:a :b))
      (return-void)
      (:a 0)
      (const v1 10)
      (return-void)
      (:b 1)
      (const v1 20)
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(kSwitch);
  auto copy = assembler::ircode_from_string(kSwitch);
  code->build_cfg();
  copy->build_cfg();
  const auto& cfg = code->cfg();
  auto pairing = cfg.structural_block_pairing(copy->cfg());
  ASSERT_TRUE(pairing);

  EXPECT_EQ(pairing->size(), cfg.num_blocks());
  EXPECT_EQ(pairing->at(cfg.entry_block()), copy->cfg().entry_block());
  for (const auto* block : cfg.blocks()) {
    const auto* paired = pairing->at(block);
    ASSERT_NE(paired, nullptr);
    EXPECT_TRUE(block->structural_equals(paired));
  }
}

TEST_F(ControlFlowTest, structural_equals_catch_types) {
  // The catch type lives on the CFG throw edge, not on any instruction. An
  // IllegalArgumentException thrown by bar() is caught by the RuntimeException
  // handler but not by the IllegalStateException one.
  constexpr const char* kCatch = R"(
    (
      (.try_start a)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end a)
      (const v0 0)
      (return v0)
      (.catch (a) "$CATCH_TYPE")
      (const v0 1)
      (return v0)
    )
  )";
  auto make_code = [&](const std::string& catch_type) {
    return assembler::ircode_from_string(
        ir(kCatch, {{"$CATCH_TYPE", catch_type}}));
  };
  auto ise = make_code("Ljava/lang/IllegalStateException;");
  auto ise_copy = make_code("Ljava/lang/IllegalStateException;");
  auto rte = make_code("Ljava/lang/RuntimeException;");
  EXPECT_FALSE(ise->structural_equals(*rte));

  ise->build_cfg();
  ise_copy->build_cfg();
  rte->build_cfg();
  EXPECT_TRUE(ise->cfg().structural_equals(ise_copy->cfg()));
  EXPECT_FALSE(ise->cfg().structural_equals(rte->cfg()));
}

TEST_F(ControlFlowTest, structural_equals_chained_catches) {
  // try { bar(); } catch (E1 e) { x(); } catch (E2 e) { y(); }
  constexpr const char* kTwoCatches = R"(
    (
      (.try_start a)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end a)
      (return-void)
      (.catch (a b) "LE1;")
      (invoke-static () "LFoo;.x:()V")
      (return-void)
      (.catch (b) "LE2;")
      (invoke-static () "LFoo;.y:()V")
      (return-void)
    )
  )";
  auto two = assembler::ircode_from_string(kTwoCatches);
  auto two_copy = assembler::ircode_from_string(kTwoCatches);
  EXPECT_TRUE(two->structural_equals(*two_copy));

  // A chain can link back to a handler that appears earlier. After catch LE1
  // (calls x()), region t tries the LE2 handler of region w (calls y()) or of
  // region u (calls z()), so an LE2 thrown by bar() calls y() or z().
  constexpr const char* kChain = R"(
    (
      (.try_start w)
      (invoke-static () "LFoo;.baz:()V")
      (.try_end w)
      (.try_start u)
      (invoke-static () "LFoo;.qux:()V")
      (.try_end u)
      (.try_start t)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end t)
      (return-void)
      (.catch (w) "LE2;")
      (invoke-static () "LFoo;.y:()V")
      (return-void)
      (.catch (u) "LE2;")
      (invoke-static () "LFoo;.z:()V")
      (return-void)
      (.catch (t $NEXT) "LE1;")
      (invoke-static () "LFoo;.x:()V")
      (return-void)
    )
  )";
  auto make_code = [&](const std::string& next) {
    return assembler::ircode_from_string(ir(kChain, {{"$NEXT", next}}));
  };
  auto to_y = make_code("w");
  auto to_y_copy = make_code("w");
  auto to_z = make_code("u");
  EXPECT_TRUE(to_y->structural_equals(*to_y_copy));
  EXPECT_FALSE(to_y->structural_equals(*to_z));

  to_y->build_cfg();
  to_y_copy->build_cfg();
  to_z->build_cfg();
  EXPECT_TRUE(to_y->cfg().structural_equals(to_y_copy->cfg()));
  EXPECT_FALSE(to_y->cfg().structural_equals(to_z->cfg()));
}

TEST_F(ControlFlowTest, structural_equals_inconsistent_block_pairing) {
  // Four switch arms reach two identical join blocks, X and Y. In `a` arms
  // 0,1 go to X and 2,3 to Y; in `b` arms 0,2 go to X and 1,3 to Y. X leads
  // to T and Y to U. T and U hold the same two instructions, in the same order
  // in `a` and in swapped order in `b`, so for v0 = 1, `a` returns
  // ((11 + 1) + 1) * 2 = 26 and `b` returns (11 + 1) * 2 + 1 = 25.
  constexpr const char* kJoins = R"(
    (
      (load-param v0)
      (const v1 0)
      (switch v0 (:p :q :r :s))
      (return v1)
      (:p 0)
      (const v1 10)
      (goto :x)
      (:q 1)
      (const v1 11)
      (goto $Q_TARGET)
      (:r 2)
      (const v1 12)
      (goto $R_TARGET)
      (:s 3)
      (const v1 13)
      (goto :y)
      (:x)
      (add-int/lit v1 v1 1)
      (goto :t)
      (:y)
      (add-int/lit v1 v1 1)
      (goto :u)
      (:t)
      (add-int/lit v1 v1 1)
      (mul-int/lit v1 v1 2)
      (return v1)
      (:u)
      $U_BODY
      (return v1)
    )
  )";
  auto make_code = [&](const std::string& q_target,
                       const std::string& r_target,
                       const std::string& u_body) {
    return assembler::ircode_from_string(ir(kJoins,
                                            {{"$Q_TARGET", q_target},
                                             {"$R_TARGET", r_target},
                                             {"$U_BODY", u_body}}));
  };
  const std::string add_then_mul =
      "(add-int/lit v1 v1 1) (mul-int/lit v1 v1 2)";
  const std::string mul_then_add =
      "(mul-int/lit v1 v1 2) (add-int/lit v1 v1 1)";
  auto a = make_code(":x", ":y", add_then_mul);
  auto a_copy = make_code(":x", ":y", add_then_mul);
  auto b = make_code(":y", ":x", mul_then_add);
  EXPECT_FALSE(a->structural_equals(*b));

  a->build_cfg();
  a_copy->build_cfg();
  b->build_cfg();
  EXPECT_TRUE(a->cfg().structural_equals(a_copy->cfg()));
  EXPECT_FALSE(a->cfg().structural_equals(b->cfg()));
  EXPECT_FALSE(b->cfg().structural_equals(a->cfg()));
}

TEST_F(ControlFlowTest, deep_copy2) {

  auto code = assembler::ircode_from_string(R"(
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
)");

  code->build_cfg();
  auto& orig = code->cfg();

  cfg::ControlFlowGraph copy;
  orig.deep_copy(&copy);
  EXPECT_TRUE(orig.structural_equals(copy));
  auto orig_list = orig.linearize();
  auto copy_list = copy.linearize();

  EXPECT_TRUE(orig_list->structural_equals(*copy_list, m_equal));
}

TEST_F(ControlFlowTest, deep_copy3) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 10)

      (:loop)
      (if-eqz v0 :end)

      (move v2 v0)
      (if-nez v2 :true)
      (const v2 0)
      (goto :inner_end)

      (:true)
      (const v2 -1)

      (:inner_end)
      (move v1 v2)

      (add-int v0 v0 v1)
      (goto :loop)

      (:end)
      (return-void)
    )
)");

  code->build_cfg();
  auto& orig = code->cfg();

  cfg::ControlFlowGraph copy;
  orig.deep_copy(&copy);
  EXPECT_TRUE(orig.structural_equals(copy));
  auto orig_list = orig.linearize();
  auto copy_list = copy.linearize();

  EXPECT_TRUE(orig_list->structural_equals(*copy_list, m_equal));
}

TEST_F(ControlFlowTest, deep_copy_into_existing_cfg) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :thr)
      (return-void)
      (:thr)
      (throw v0)
    )
)");

  auto copy_code = assembler::ircode_from_string(R"(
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
)");

  code->build_cfg();
  auto& orig = code->cfg();

  copy_code->build_cfg();
  auto& copy = copy_code->cfg();

  orig.deep_copy(&copy);

  code->clear_cfg();
  copy_code->clear_cfg();

  EXPECT_CODE_EQ(code.get(), copy_code.get());
}

TEST_F(ControlFlowTest, line_numbers) {

  [[maybe_unused]] DexMethod* m =
      DexMethod::make_method("LFoo;.m:()V")
          ->make_concrete(ACC_PUBLIC, /* is_virtual */ false);

  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (if-eqz v0 :true)

      (const v1 1)
      (goto :exit)

      (:true)
      (const v2 2)

      (:exit)
      (.pos "LFoo;.m:()V" "Foo.java" 2)
      (return-void)
    )
  )");

  code->build_cfg();
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (.pos "LFoo;.m:()V" "Foo.java" 2)
      (return-void)

      (:true)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (const v2 2)
      (goto :exit)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, simple_push_back) {
  ControlFlowGraph cfg{};
  Block* entry = cfg.create_block();
  cfg.set_entry_block(entry);
  entry->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  cfg.sanity_check();
  for (Block* b : cfg.blocks()) {
    for (const auto& mie : ir_list::InstructionIterable(*b)) {
      always_assert(mie.insn->opcode() == OPCODE_RETURN_VOID);
    }
  }
}

TEST_F(ControlFlowTest, simple_push_back_it) {
  ControlFlowGraph cfg{};
  Block* entry = cfg.create_block();
  cfg.set_entry_block(entry);

  std::deque<IRInstruction*> to_insert;
  for (int i = 0; i < 5; i++) {
    auto* insn = new IRInstruction(OPCODE_CONST);
    insn->set_literal(i);
    insn->set_dest(cfg.allocate_temp());
    to_insert.push_back(insn);
  }
  entry->push_back(to_insert.begin(), to_insert.end());
  cfg.sanity_check();
  for (Block* b : cfg.blocks()) {
    for (const auto& mie : ir_list::InstructionIterable(*b)) {
      always_assert(mie.insn->opcode() == OPCODE_CONST);
    }
  }
}

TEST_F(ControlFlowTest, simple_push_front) {
  ControlFlowGraph cfg{};
  Block* entry = cfg.create_block();
  cfg.set_entry_block(entry);
  entry->push_front(new IRInstruction(OPCODE_RETURN_VOID));
  cfg.sanity_check();
  for (Block* b : cfg.blocks()) {
    for (const auto& mie : ir_list::InstructionIterable(*b)) {
      always_assert(mie.insn->opcode() == OPCODE_RETURN_VOID);
    }
  }
}

TEST_F(ControlFlowTest, simple_push_front_it) {
  ControlFlowGraph cfg{};
  Block* entry = cfg.create_block();
  cfg.set_entry_block(entry);

  std::deque<IRInstruction*> to_insert;
  for (int i = 0; i < 5; i++) {
    auto* insn = new IRInstruction(OPCODE_CONST);
    insn->set_literal(i);
    insn->set_dest(cfg.allocate_temp());
    to_insert.push_back(insn);
  }
  entry->push_front(to_insert.begin(), to_insert.end());
  cfg.sanity_check();
  for (Block* b : cfg.blocks()) {
    for (const auto& mie : ir_list::InstructionIterable(*b)) {
      always_assert(mie.insn->opcode() == OPCODE_CONST);
    }
  }
}

TEST_F(ControlFlowTest, insertion) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (goto :exit)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  IRInstruction add{OPCODE_ADD_INT_LIT};
  add.set_literal(1);
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_a_const(insn->opcode())) {
      auto* new_insn = new IRInstruction(add);
      new_insn->set_src(0, insn->dest());
      new_insn->set_dest(insn->dest());
      cfg.insert_after(it, new_insn);
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (add-int/lit v0 v0 1)
      (if-eqz v0 :true)

      (const v1 1)
      (add-int/lit v1 v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (add-int/lit v2 v2 1)
      (goto :exit)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_it) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (goto :exit)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  IRInstruction add{OPCODE_ADD_INT_LIT};
  add.set_literal(1);
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_a_const(insn->opcode())) {
      auto* new_insn = new IRInstruction(add);
      new_insn->set_src(0, insn->dest());
      new_insn->set_dest(insn->dest());

      std::vector<IRInstruction*> to_add{new IRInstruction(*new_insn),
                                         new IRInstruction(*new_insn)};

      cfg.insert_after(it, to_add.begin(), to_add.end());
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (add-int/lit v0 v0 1)
      (add-int/lit v0 v0 1)
      (if-eqz v0 :true)

      (const v1 1)
      (add-int/lit v1 v1 1)
      (add-int/lit v1 v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (add-int/lit v2 v2 1)
      (add-int/lit v2 v2 1)
      (goto :exit)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_it_var) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (goto :exit)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  IRInstruction add{OPCODE_ADD_INT_LIT};
  add.set_literal(1);
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_a_const(insn->opcode())) {
      auto* new_insn = new IRInstruction(add);
      new_insn->set_src(0, insn->dest());
      new_insn->set_dest(insn->dest());

      std::vector<cfg::ControlFlowGraph::InsertVariant> to_add;
      to_add.emplace_back(new IRInstruction(*new_insn));

      const auto* mref = DexString::make_string("LFoo;.bar:()V");
      to_add.emplace_back(std::make_unique<SourceBlock>(mref, 0));
      to_add.emplace_back(new IRInstruction(*new_insn));

      cfg.insert_after(it, to_add.begin(), to_add.end());
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (add-int/lit v0 v0 1)
      (.src_block "LFoo;.bar:()V" 0)
      (add-int/lit v0 v0 1)
      (if-eqz v0 :true)

      (const v1 1)
      (add-int/lit v1 v1 1)
      (.src_block "LFoo;.bar:()V" 0)
      (add-int/lit v1 v1 1)

      (:exit)
      (return-void)

      (:true)
      (const v2 2)
      (add-int/lit v2 v2 1)
      (.src_block "LFoo;.bar:()V" 0)
      (add-int/lit v2 v2 1)
      (goto :exit)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_after_may_throw) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)

      (.try_start foo)
      (aput-object v0 v1 v2)
      (return v1)
      (.try_end foo)

      (.catch (foo))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_an_aput(insn->opcode())) {
      auto* new_insn = new IRInstruction(*insn);
      cfg.insert_after(it, new_insn);
      break;
    }
  }
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)

      (.try_start foo)
      (aput-object v0 v1 v2)
      (aput-object v0 v1 v2)
      (return v1)
      (.try_end foo)

      (.catch (foo))
      (const v1 0)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_after_may_throw_with_move_result) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)

      (.try_start foo)
      (aput-object v0 v1 v2)
      (return v1)
      (.try_end foo)

      (.catch (foo))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_an_aput(insn->opcode())) {
      std::vector<IRInstruction*> new_insns;
      auto* new_insn = new IRInstruction(OPCODE_DIV_INT);
      new_insn->set_srcs_size(2);
      new_insn->set_src(0, 2);
      new_insn->set_src(1, 2);
      new_insns.push_back(new_insn);
      new_insn = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      new_insn->set_dest(2);
      new_insns.push_back(new_insn);
      cfg.insert_after(it, new_insns);
      break;
    }
  }
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)

      (.try_start foo)
      (aput-object v0 v1 v2)
      (div-int v2 v2)
      (move-result-pseudo v2)
      (return v1)
      (.try_end foo)

      (.catch (foo))
      (const v1 0)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_with_source_blocks) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:main)
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (.try_start foo)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (aput-object v0 v1 v2)
      (goto :return)
      (.try_end foo)

      (:return)
      (return v1)

      (:catch)
      (.catch (foo))
      (.src_block "LFoo;.bar:()V" 3 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_an_aput(insn->opcode())) {
      std::vector<IRInstruction*> new_insns;
      auto* new_insn = new IRInstruction(OPCODE_DIV_INT);
      new_insn->set_srcs_size(2);
      new_insn->set_src(0, 2);
      new_insn->set_src(1, 2);
      new_insns.push_back(new_insn);
      new_insn = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      new_insn->set_dest(2);
      new_insns.push_back(new_insn);
      cfg.insert_after(it, new_insns);
      break;
    }
  }
  code->clear_cfg();
  code->build_cfg();
  auto& cfg2 = code->cfg();
  for (auto* block : cfg2.blocks()) {
    always_assert(source_blocks::has_source_blocks(block));
  }
}

TEST_F(ControlFlowTest, insertion_with_source_blocks_middle) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:main)
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (.try_start foo)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (add-int v1 v1 v1)
      (aput-object v0 v1 v2)
      (goto :return)
      (.try_end foo)

      (:return)
      (.src_block "LFoo;.bar:()V" 4 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (return v1)

      (:catch)
      (.catch (foo))
      (.src_block "LFoo;.bar:()V" 3 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (insn->opcode() == OPCODE_ADD_INT) {
      std::vector<IRInstruction*> new_insns;
      auto* new_insn = new IRInstruction(OPCODE_DIV_INT);
      new_insn->set_srcs_size(2);
      new_insn->set_src(0, 2);
      new_insn->set_src(1, 2);
      new_insns.push_back(new_insn);
      new_insn = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      new_insn->set_dest(2);
      new_insns.push_back(new_insn);
      cfg.insert_after(it, new_insns);
      break;
    }
  }
  code->clear_cfg();
  code->build_cfg();
  auto& cfg2 = code->cfg();
  for (auto* block : cfg2.blocks()) {
    always_assert(source_blocks::has_source_blocks(block));
  }
}

// A split in the middle of an insertion starts its new block with a copy of
// the latest source block before the insertion point. Here that is the second
// one, even though non-throwing code is inserted before the split and the
// third source block lies after the insertion point.
TEST_F(ControlFlowTest, insertion_split_copies_source_block_before_position) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:main)
      (.src_block "LFoo;.bar:()V" 1 (0.1 1.0) (0.1 1.0) (0.1 1.0))
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (.try_start foo)
      (.src_block "LFoo;.bar:()V" 2 (0.2 1.0) (0.2 1.0) (0.2 1.0))
      (add-int v1 v1 v1)
      (.src_block "LFoo;.bar:()V" 3 (0.3 1.0) (0.3 1.0) (0.3 1.0))
      (aput-object v0 v1 v2)
      (goto :return)
      (.try_end foo)

      (:return)
      (return v1)

      (:catch)
      (.catch (foo))
      (.src_block "LFoo;.bar:()V" 4 (0.4 1.0) (0.4 1.0) (0.4 1.0))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* const_before_split = new IRInstruction(OPCODE_CONST);
  const_before_split->set_dest(3)->set_literal(0);
  auto* div = new IRInstruction(OPCODE_DIV_INT);
  div->set_srcs_size(2);
  div->set_src(0, 2);
  div->set_src(1, 2);
  auto* move_result = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
  move_result->set_dest(2);
  auto* const_after_split = new IRInstruction(OPCODE_CONST);
  const_after_split->set_dest(4)->set_literal(1);
  auto ii = cfg::InstructionIterable(cfg);
  auto add_it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == OPCODE_ADD_INT;
  });
  ASSERT_FALSE(add_it.is_end());
  cfg.insert_before(add_it, std::vector<IRInstruction*>{const_before_split, div,
                                                        move_result,
                                                        const_after_split});

  auto* split_block = cfg.find_insn(const_after_split).block();
  EXPECT_NE(split_block, cfg.find_insn(div).block());
  auto* copied = source_blocks::get_first_source_block(split_block);
  ASSERT_NE(copied, nullptr);
  EXPECT_EQ(copied->id, SourceBlock::kSyntheticId);
  EXPECT_EQ(copied->get_val(0), std::optional<float>(0.2f));
}

// A source block inserted ahead of the split is the latest one before the
// split: the new block starts with a copy of it, not of the one that was in the
// block before the insertion point.
TEST_F(ControlFlowTest, insertion_split_copies_inserted_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:main)
      (.src_block "LFoo;.bar:()V" 1 (0.1 1.0) (0.1 1.0) (0.1 1.0))
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (.try_start foo)
      (.src_block "LFoo;.bar:()V" 2 (0.2 1.0) (0.2 1.0) (0.2 1.0))
      (add-int v1 v1 v1)
      (aput-object v0 v1 v2)
      (goto :return)
      (.try_end foo)

      (:return)
      (return v1)

      (:catch)
      (.catch (foo))
      (.src_block "LFoo;.bar:()V" 3 (0.3 1.0) (0.3 1.0) (0.3 1.0))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  auto add_it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == OPCODE_ADD_INT;
  });
  ASSERT_FALSE(add_it.is_end());
  auto* existing = source_blocks::get_first_source_block(add_it.block());
  ASSERT_NE(existing, nullptr);
  auto* div = new IRInstruction(OPCODE_DIV_INT);
  div->set_srcs_size(2);
  div->set_src(0, 2);
  div->set_src(1, 2);
  auto* move_result = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
  move_result->set_dest(2);
  auto* const_after_split = new IRInstruction(OPCODE_CONST);
  const_after_split->set_dest(4)->set_literal(1);
  std::vector<cfg::ControlFlowGraph::InsertVariant> to_insert;
  to_insert.emplace_back(source_blocks::clone_as_synthetic(
      existing, nullptr, SourceBlock::Val(0.5f, 1.0f)));
  to_insert.emplace_back(div);
  to_insert.emplace_back(move_result);
  to_insert.emplace_back(const_after_split);
  cfg.insert_before(add_it, to_insert.begin(), to_insert.end());

  auto* split_block = cfg.find_insn(const_after_split).block();
  EXPECT_NE(split_block, cfg.find_insn(div).block());
  auto* copied = source_blocks::get_first_source_block(split_block);
  ASSERT_NE(copied, nullptr);
  EXPECT_EQ(copied->get_val(0), std::optional<float>(0.5f));
}

// With chained source blocks, the latest source block before the insertion
// point is the last one of the chain, not its head.
TEST_F(ControlFlowTest, insertion_split_copies_last_source_block_of_chain) {
  auto check = [&](float expected) {
    auto saved_style = IRList::CONSECUTIVE_STYLE;
    IRList::CONSECUTIVE_STYLE = IRList::ConsecutiveStyle::kChain;
    auto code = assembler::ircode_from_string(R"(
      (
        (:main)
        (.src_block "LFoo;.bar:()V" 1 (0.1 1.0) (0.1 1.0) (0.1 1.0))
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (.try_start foo)
        (.src_block "LFoo;.bar:()V" 2 (100.0 1.0) (100.0 1.0) (100.0 1.0))
        (.src_block "LFoo;.bar:()V" 3 (2.0 1.0) (2.0 1.0) (2.0 1.0))
        (add-int v1 v1 v1)
        (aput-object v0 v1 v2)
        (goto :return)
        (.try_end foo)

        (:return)
        (return v1)

        (:catch)
        (.catch (foo))
        (.src_block "LFoo;.bar:()V" 4 (0.4 1.0) (0.4 1.0) (0.4 1.0))
        (const v1 0)
        (return v1)
      )
    )");
    code->build_cfg();
    auto& cfg = code->cfg();
    cfg.simplify();
    IRList::CONSECUTIVE_STYLE = saved_style;

    auto ii = cfg::InstructionIterable(cfg);
    auto add_it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
      return mie.insn->opcode() == OPCODE_ADD_INT;
    });
    ASSERT_FALSE(add_it.is_end());
    auto* head = source_blocks::get_first_source_block(add_it.block());
    ASSERT_NE(head, nullptr);
    ASSERT_NE(head->next, nullptr);
    ASSERT_EQ(head->next->next, nullptr);

    auto* div = new IRInstruction(OPCODE_DIV_INT);
    div->set_srcs_size(2);
    div->set_src(0, 2);
    div->set_src(1, 2);
    auto* move_result = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
    move_result->set_dest(2);
    auto* const_after_split = new IRInstruction(OPCODE_CONST);
    const_after_split->set_dest(4)->set_literal(1);
    cfg.insert_before(add_it, std::vector<IRInstruction*>{div, move_result,
                                                          const_after_split});

    auto* split_block = cfg.find_insn(const_after_split).block();
    EXPECT_NE(split_block, cfg.find_insn(div).block());
    auto* copied = source_blocks::get_first_source_block(split_block);
    ASSERT_NE(copied, nullptr);
    EXPECT_EQ(copied->id, SourceBlock::kSyntheticId);
    EXPECT_EQ(copied->get_val(0), std::optional<float>(expected));
  };
  check(2.0f);

  // With `disable_violation_fixes`, the copy is of the head of the chain, as
  // before.
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  check(100.0f);
}

// An inserted source block may itself be a chain: the new block starts with a
// copy of the last source block of that chain.
TEST_F(ControlFlowTest, insertion_split_copies_last_of_inserted_chain) {
  auto check = [&](float expected) {
    auto code = assembler::ircode_from_string(R"(
      (
        (:main)
        (.src_block "LFoo;.bar:()V" 1 (0.1 1.0) (0.1 1.0) (0.1 1.0))
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (.try_start foo)
        (.src_block "LFoo;.bar:()V" 2 (0.2 1.0) (0.2 1.0) (0.2 1.0))
        (add-int v1 v1 v1)
        (aput-object v0 v1 v2)
        (goto :return)
        (.try_end foo)

        (:return)
        (return v1)

        (:catch)
        (.catch (foo))
        (.src_block "LFoo;.bar:()V" 3 (0.3 1.0) (0.3 1.0) (0.3 1.0))
        (const v1 0)
        (return v1)
      )
    )");
    code->build_cfg();
    auto& cfg = code->cfg();
    auto ii = cfg::InstructionIterable(cfg);
    auto add_it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
      return mie.insn->opcode() == OPCODE_ADD_INT;
    });
    ASSERT_FALSE(add_it.is_end());
    auto* existing = source_blocks::get_first_source_block(add_it.block());
    ASSERT_NE(existing, nullptr);
    auto chain = source_blocks::clone_as_synthetic(
        existing, nullptr, SourceBlock::Val(0.5f, 1.0f));
    chain->append(source_blocks::clone_as_synthetic(
        existing, nullptr, SourceBlock::Val(0.7f, 1.0f)));
    auto* div = new IRInstruction(OPCODE_DIV_INT);
    div->set_srcs_size(2);
    div->set_src(0, 2);
    div->set_src(1, 2);
    auto* move_result = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
    move_result->set_dest(2);
    auto* const_after_split = new IRInstruction(OPCODE_CONST);
    const_after_split->set_dest(4)->set_literal(1);
    std::vector<cfg::ControlFlowGraph::InsertVariant> to_insert;
    to_insert.emplace_back(std::move(chain));
    to_insert.emplace_back(div);
    to_insert.emplace_back(move_result);
    to_insert.emplace_back(const_after_split);
    cfg.insert_before(add_it, to_insert.begin(), to_insert.end());

    auto* split_block = cfg.find_insn(const_after_split).block();
    EXPECT_NE(split_block, cfg.find_insn(div).block());
    auto* copied = source_blocks::get_first_source_block(split_block);
    ASSERT_NE(copied, nullptr);
    EXPECT_EQ(copied->get_val(0), std::optional<float>(expected));
  };
  check(0.7f);

  // With `disable_violation_fixes`, the copy is of the head of the inserted
  // chain, as before.
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  check(0.5f);
}

namespace {

IRInstruction* make_array_length(reg_t src) {
  auto* insn = new IRInstruction(OPCODE_ARRAY_LENGTH);
  insn->set_src(0, src);
  return insn;
}

IRInstruction* make_move_result_pseudo(reg_t dest) {
  auto* insn = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
  insn->set_dest(dest);
  return insn;
}

cfg::InstructionIterator find_first(cfg::ControlFlowGraph& cfg, IROpcode op) {
  auto ii = cfg::InstructionIterable(cfg);
  return std::find_if(ii.begin(), ii.end(), [op](const auto& mie) {
    return mie.insn->opcode() == op;
  });
}

} // namespace

// Without throw edges, an inserted instruction that may throw splits no block,
// but the code after it is a throw-delineated segment of its own. That segment
// starts with a copy of the source block of the instruction's segment.
TEST_F(ControlFlowTest, insertion_without_throw_edges_copies_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_before(
      find_first(cfg, OPCODE_CONST),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v2)
      (.src_block "LFoo;.bar:([I)V" 4294967295 (0.5 1.0))
      (const v1 1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

// A source block before an earlier throwing instruction belongs to another
// segment, so there is none to copy.
// The block's only source block comes after the insertion point, so it covers
// the code before the inserted instruction too, which a copy of it now starts.
TEST_F(ControlFlowTest,
       insertion_without_throw_edges_copies_later_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 1)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_before(
      find_first(cfg, OPCODE_CONST),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 4294967295 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v2)
      (const v1 1)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, insertion_without_throw_edges_copies_no_other_segment) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v1)
      (const v1 1)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_before(
      find_first(cfg, OPCODE_CONST),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v1)
      (array-length v0)
      (move-result-pseudo v2)
      (const v1 1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

namespace {

// A method whose `const v1 1` and call of `qux` sit in a try region, with
// source block 1 (0.5) before the `const` and source block 2 (0.25) before the
// call.
constexpr const char* kTwoSourceBlocksInTry = R"(
    (
      (load-param-object v0)
      (.try_start a)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (invoke-static () "LFoo;.qux:()V")
      (.try_end a)
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.bar:([I)V" 3 (0.0 0.0))
      (return-void)
    )
  )";

// The id and count of the source block that covers the first instruction with
// opcode `op` after `cfg.simplify()`, which merges consecutive source blocks.
std::pair<uint32_t, std::optional<float>> source_block_covering(
    cfg::ControlFlowGraph& cfg, IROpcode op) {
  cfg.simplify();
  for (auto* block : cfg.blocks()) {
    const SourceBlock* last = nullptr;
    for (auto& mie : *block) {
      if (mie.type == MFLOW_SOURCE_BLOCK) {
        last = mie.src_block.get();
      } else if (mie.type == MFLOW_OPCODE && mie.insn->opcode() == op &&
                 last != nullptr) {
        return {last->id, last->get_val(0)};
      }
    }
  }
  return {0, std::nullopt};
}

} // namespace

// In a block with throw edges, an inserted instruction that may throw ends the
// block. When the rest already starts with a source block of its own, it keeps
// that one: a copy of the earlier source block in front of it would merge with
// it and take over its identity and values.
TEST_F(ControlFlowTest, insertion_with_throw_edges_keeps_next_source_block) {
  auto run = [&]() {
    auto code = assembler::ircode_from_string(kTwoSourceBlocksInTry);
    code->build_cfg();
    auto& cfg = code->cfg();
    cfg.insert_after(find_first(cfg, OPCODE_CONST),
                     std::vector<IRInstruction*>{
                         make_array_length(0),
                         make_move_result_pseudo(cfg.allocate_temp())});
    return source_block_covering(cfg, OPCODE_INVOKE_STATIC);
  };
  EXPECT_EQ(run(), std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));

  // With `disable_violation_fixes`, the copy goes in front and the two merge,
  // as before.
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  EXPECT_EQ(
      run(),
      std::make_pair(SourceBlock::kSyntheticId, std::optional<float>(0.5f)));
}

// The same holds when a debug position ends the inserted code.
TEST_F(ControlFlowTest,
       insertion_with_throw_edges_and_position_keeps_next_source_block) {
  auto code = assembler::ircode_from_string(kTwoSourceBlocksInTry);
  code->build_cfg();
  auto& cfg = code->cfg();
  std::vector<cfg::ControlFlowGraph::InsertVariant> to_insert;
  to_insert.emplace_back(make_array_length(0));
  to_insert.emplace_back(make_move_result_pseudo(cfg.allocate_temp()));
  to_insert.emplace_back(
      std::make_unique<DexPosition>(DexString::make_string("LFoo;.bar:([I)V"),
                                    DexString::make_string("Foo.java"), 7));
  cfg.insert_after(find_first(cfg, OPCODE_CONST), to_insert.begin(),
                   to_insert.end());
  EXPECT_EQ(source_block_covering(cfg, OPCODE_INVOKE_STATIC),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// And when the inserted instruction replaces the one before that source block:
// the replaced instruction goes, so it needs no cover.
TEST_F(ControlFlowTest, replacement_with_throw_edges_keeps_next_source_block) {
  auto code = assembler::ircode_from_string(kTwoSourceBlocksInTry);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.replace_insns(
      find_first(cfg, OPCODE_CONST),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  EXPECT_EQ(source_block_covering(cfg, OPCODE_INVOKE_STATIC),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// Replacing the last instruction of a block with throw edges leaves only the
// replaced instruction after the split, which then goes: that block gets no
// copy, so none ends up in front of the next block's own source block.
TEST_F(ControlFlowTest,
       replacing_last_instruction_with_throw_edges_adds_no_copy) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (invoke-static () "LFoo;.qux:()V")
      (.try_end a)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.bar:([I)V" 3 (0.0 0.0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* call = new IRInstruction(OPCODE_INVOKE_STATIC);
  call->set_method(DexMethod::make_method("LFoo;.quux:()V"));
  cfg.replace_insns(find_first(cfg, OPCODE_INVOKE_STATIC),
                    std::vector<IRInstruction*>{call});
  EXPECT_EQ(source_block_covering(cfg, OPCODE_RETURN_VOID),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// A source block inserted after a debug position takes the place of the copy,
// instead of merging with a copy in front of the position.
TEST_F(ControlFlowTest, insertion_with_throw_edges_position_then_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (const v2 2)
      (invoke-static () "LFoo;.qux:()V")
      (.try_end a)
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.bar:([I)V" 3 (0.0 0.0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* sb1 = source_blocks::get_first_source_block(
      find_first(cfg, OPCODE_CONST).block());
  std::vector<cfg::ControlFlowGraph::InsertVariant> to_insert;
  to_insert.emplace_back(make_array_length(0));
  to_insert.emplace_back(make_move_result_pseudo(cfg.allocate_temp()));
  to_insert.emplace_back(
      std::make_unique<DexPosition>(DexString::make_string("LFoo;.bar:([I)V"),
                                    DexString::make_string("Foo.java"), 7));
  to_insert.emplace_back(std::make_unique<SourceBlock>(
      sb1->src, 7, std::vector<SourceBlock::Val>{SourceBlock::Val(0.25, 1)}));
  cfg.insert_after(find_first(cfg, OPCODE_CONST), to_insert.begin(),
                   to_insert.end());
  EXPECT_EQ(source_block_covering(cfg, OPCODE_INVOKE_STATIC),
            std::make_pair(uint32_t{7}, std::optional<float>(0.25f)));
}

// An instruction inserted after a debug position gets the copy in front of it,
// and the rest keeps its own source block.
TEST_F(ControlFlowTest, insertion_with_throw_edges_position_then_instruction) {
  auto code = assembler::ircode_from_string(kTwoSourceBlocksInTry);
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* inserted_const = new IRInstruction(OPCODE_CONST);
  inserted_const->set_dest(cfg.allocate_temp())->set_literal(3);
  std::vector<cfg::ControlFlowGraph::InsertVariant> to_insert;
  to_insert.emplace_back(make_array_length(0));
  to_insert.emplace_back(make_move_result_pseudo(cfg.allocate_temp()));
  to_insert.emplace_back(
      std::make_unique<DexPosition>(DexString::make_string("LFoo;.bar:([I)V"),
                                    DexString::make_string("Foo.java"), 7));
  to_insert.emplace_back(inserted_const);
  cfg.insert_after(find_first(cfg, OPCODE_CONST), to_insert.begin(),
                   to_insert.end());
  // The copy sits right before the `const`, after the position.
  auto it = cfg.find_insn(inserted_const);
  auto prev = std::prev(it.unwrap());
  ASSERT_EQ(prev->type, MFLOW_SOURCE_BLOCK) << show(cfg);
  EXPECT_EQ(prev->src_block->id, SourceBlock::kSyntheticId) << show(cfg);
  EXPECT_EQ(prev->src_block->get_val(0), std::optional<float>(0.5f))
      << show(cfg);
  EXPECT_EQ(std::prev(prev)->type, MFLOW_POSITION) << show(cfg);
  EXPECT_EQ(source_block_covering(cfg, OPCODE_INVOKE_STATIC),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// A throwing instruction without a move-result inserted at the end of a block
// with throw edges splits off an empty block, which gets no copy, so none ends
// up in front of the next block's own source block.
TEST_F(ControlFlowTest, insertion_at_end_with_throw_edges_adds_no_copy) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (sput v1 "LFoo;.f:I")
      (.try_end a)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.bar:([I)V" 3 (0.0 0.0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_after(
      find_first(cfg, OPCODE_SPUT),
      std::vector<IRInstruction*>{(new IRInstruction(IOPCODE_INIT_CLASS))
                                      ->set_type(DexType::make_type("LFoo;"))});
  EXPECT_EQ(source_block_covering(cfg, OPCODE_RETURN_VOID),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// When the rest of the block starts with an instruction, a later source block
// does not cover that instruction, so it gets a copy of the earlier one.
TEST_F(ControlFlowTest, insertion_with_throw_edges_covers_next_instruction) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.try_start a)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (const v1 1)
      (move v2 v1)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (invoke-static () "LFoo;.qux:()V")
      (.try_end a)
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.bar:([I)V" 3 (0.0 0.0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_after(
      find_first(cfg, OPCODE_CONST),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  EXPECT_EQ(
      source_block_covering(cfg, OPCODE_MOVE),
      std::make_pair(SourceBlock::kSyntheticId, std::optional<float>(0.5f)));
  EXPECT_EQ(source_block_covering(cfg, OPCODE_INVOKE_STATIC),
            std::make_pair(uint32_t{2}, std::optional<float>(0.25f)));
}

// A throwing instruction that replaces a throwing one ends the same segment,
// and the code after it keeps its own source block: a copy in front of it
// would claim a count the code after the instruction does not have.
TEST_F(ControlFlowTest,
       replacing_throwing_instruction_keeps_next_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v1)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (const v1 1)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.replace_insns(
      find_first(cfg, OPCODE_ARRAY_LENGTH),
      std::vector<IRInstruction*>{
          make_array_length(0), make_move_result_pseudo(cfg.allocate_temp())});
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:([I)V" 1 (0.5 1.0))
      (array-length v0)
      (move-result-pseudo v2)
      (.src_block "LFoo;.bar:([I)V" 2 (0.25 1.0))
      (const v1 1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

// Code that may not throw, inserted after a throwing instruction at the end of
// its block, starts a segment of its own, which takes a copy of the throwing
// instruction's source block.
TEST_F(ControlFlowTest,
       insertion_without_throw_edges_covers_code_after_a_throw) {
  auto run = [&]() {
    auto code = assembler::ircode_from_string(R"(
      (
        (load-param-object v1)
        (.src_block "LFoo;.bar:()V" 1 (0.5 1.0))
        (const v0 1)
        (iput v0 v1 "LFoo;.f:I")
        (return-void)
      )
    )");
    code->build_cfg();
    auto& cfg = code->cfg();
    auto* move = new IRInstruction(OPCODE_MOVE);
    move->set_dest(cfg.allocate_temp())->set_src(0, 0);
    cfg.insert_after(find_first(cfg, OPCODE_IPUT), move);
    code->clear_cfg();
    return assembler::to_s_expr(code.get());
  };
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v1)
      (.src_block "LFoo;.bar:()V" 1 (0.5 1.0))
      (const v0 1)
      (iput v0 v1 "LFoo;.f:I")
      (.src_block "LFoo;.bar:()V" 4294967295 (0.5 1.0))
      (move v2 v0)
      (return-void)
    )
  )");
  EXPECT_EQ(assembler::to_s_expr(expected.get()), run());

  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto unchanged = assembler::ircode_from_string(R"(
    (
      (load-param-object v1)
      (.src_block "LFoo;.bar:()V" 1 (0.5 1.0))
      (const v0 1)
      (iput v0 v1 "LFoo;.f:I")
      (move v2 v0)
      (return-void)
    )
  )");
  EXPECT_EQ(assembler::to_s_expr(unchanged.get()), run());
}

// An invoke inserted last may still get its move-result in a later insert, and
// nothing may come between the two. The move-result completes the invoke, and
// the code after it gets the copy then.
TEST_F(ControlFlowTest,
       insertion_without_throw_edges_keeps_invoke_move_result) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (0.5 1.0))
      (const v0 1)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* invoke = new IRInstruction(OPCODE_INVOKE_STATIC);
  invoke->set_method(DexMethod::make_method("LFoo;.baz:()I"))->set_srcs_size(0);
  cfg.insert_before(find_first(cfg, OPCODE_CONST), invoke);
  auto* move_result = new IRInstruction(OPCODE_MOVE_RESULT);
  move_result->set_dest(cfg.allocate_temp());
  cfg.insert_after(cfg.find_insn(invoke), move_result);
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (0.5 1.0))
      (invoke-static () "LFoo;.baz:()I")
      (move-result v1)
      (.src_block "LFoo;.bar:()V" 4294967295 (0.5 1.0))
      (const v0 1)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_sget) {

  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (sput v1 "LFoo;.field:I")
      (return-void)

      (:true)
      (const v1 2)
      (goto :exit)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_a_conditional_branch(insn->opcode())) {
      IRInstruction* sget = new IRInstruction(OPCODE_SGET);
      sget->set_field(DexField::make_field("LFoo;.field:I"));
      IRInstruction* move_res = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      move_res->set_dest(insn->src(0));
      cfg.insert_before(it, {sget, move_res});
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (sget "LFoo;.field:I")
      (move-result-pseudo v0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (sput v1 "LFoo;.field:I")
      (return-void)

      (:true)
      (const v1 2)
      (goto :exit)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_return) {

  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (sput v1 "LFoo;.field:I")
      (return-void)

      (:true)
      (const v1 2)
      (goto :exit)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_a_conditional_branch(insn->opcode())) {
      auto* ret = new IRInstruction(OPCODE_RETURN_VOID);
      cfg.insert_before(it, ret);
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_throw) {

  auto code = assembler::ircode_from_string(R"(
    (
      (.try_start foo)
      (const v0 0)
      (sget "LFoo;.field:I")
      (move-result-pseudo v0)
      (if-eqz v0 :true)

      (const v1 1)

      (:exit)
      (return v1)

      (:true)
      (const v1 2)
      (return v1)

      (.try_end foo)

      (.catch (foo))
      (const v1 3)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (opcode::is_an_sget(insn->opcode())) {
      auto* thr = new IRInstruction(OPCODE_THROW);
      cfg.insert_before(it, thr);
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (.try_start foo)
      (const v0 0)
      (throw v0)
      (.try_end foo)

      (.catch (foo))
      (const v1 3)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_branch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* entry_block = cfg.entry_block();
  auto load_param =
      entry_block->to_cfg_instruction_iterator(*entry_block->begin());
  cfg.split_block(load_param);
  IRInstruction ret(OPCODE_RETURN);
  ret.set_src(0, 0);
  auto* fls = cfg.create_block();
  {
    auto* load_zero = new IRInstruction(OPCODE_CONST);
    load_zero->set_dest(0);
    load_zero->set_literal(0);
    fls->push_back({load_zero, new IRInstruction(ret)});
  }
  auto* tru = cfg.create_block();
  {
    auto* load_one = new IRInstruction(OPCODE_CONST);
    load_one->set_dest(0);
    load_one->set_literal(1);
    tru->push_back({load_one, new IRInstruction(ret)});
  }
  auto* if_eqz = new IRInstruction(OPCODE_IF_EQZ);
  if_eqz->set_src(0, 0);
  cfg.create_branch(entry_block, if_eqz, fls, tru);
  cfg.recompute_registers_size();
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :tru)

      (const v0 0)
      (return v0)

      (:tru)
      (const v0 1)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

/**
 * Construct new code but keeping param loading instructions.
 */
TEST_F(ControlFlowTest, test_first_non_param_loading_insn) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 1)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* entry_block = cfg.entry_block();

  auto it = entry_block->get_first_non_param_loading_insn();
  auto non_param = entry_block->to_cfg_instruction_iterator(it);
  entry_block->insert_before(non_param, dasm(OPCODE_RETURN, {0_v}));
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

Block* create_ret_const_block(ControlFlowGraph& cfg, uint64_t lit) {
  auto* b = cfg.create_block();
  auto* c = new IRInstruction(OPCODE_CONST);
  auto reg = cfg.allocate_temp();
  c->set_dest(reg);
  c->set_literal(lit);
  auto* r = new IRInstruction(OPCODE_RETURN);
  r->set_src(0, reg);
  b->push_back({c, r});
  return b;
}

TEST_F(ControlFlowTest, add_branch_null_goto_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :tru)

      (const v1 10)
      (goto :exit)

      (:tru)
      (const v1 20)

      (:exit)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto* new_block = create_ret_const_block(cfg, 30);

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST && it->insn->get_literal() == 10) {
      auto* br = new IRInstruction(OPCODE_IF_LEZ);
      br->set_src(0, 0);
      cfg.create_branch(it.block(), br, nullptr, new_block);
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :tru)

      (const v1 10)
      (if-lez v0 :new_exit)

      (:exit)
      (return v1)

      (:tru)
      (const v1 20)
      (goto :exit)

      (:new_exit)
      (const v2 30)
      (return v2)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_branch_redirect_goto_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :tru)

      (const v1 10)
      (goto :exit)

      (:tru)
      (const v1 20)

      (:exit)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto* thirty = create_ret_const_block(cfg, 30);
  auto* forty = create_ret_const_block(cfg, 40);

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST && it->insn->get_literal() == 10) {
      auto* br = new IRInstruction(OPCODE_IF_LEZ);
      br->set_src(0, 0);
      cfg.create_branch(it.block(), br, thirty, forty);
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :tru)

      (const v1 10)
      (if-lez v0 :forty)

      (const v2 30)
      (return v2)

      (:forty)
      (const v3 40)
      (return v3)

      (:tru)
      (const v1 20)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, add_switch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto* ten = create_ret_const_block(cfg, 10);
  auto* twenty = create_ret_const_block(cfg, 20);
  auto* thirty = create_ret_const_block(cfg, 30);
  auto* forty = create_ret_const_block(cfg, 40);

  auto* entry = cfg.entry_block();
  auto* exit_block =
      cfg.split_block(entry->to_cfg_instruction_iterator(*entry->begin()));
  auto* sw = new IRInstruction(OPCODE_SWITCH);
  sw->set_src(0, 0);
  cfg.create_branch(cfg.entry_block(),
                    sw,
                    exit_block,
                    {{0, ten}, {1, twenty}, {2, thirty}, {3, forty}});
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (switch v0 (:ten :twenty :thirty :forty))
      (return v0)

      (:forty 3)
      (const v4 40)
      (return v4)

      (:thirty 2)
      (const v3 30)
      (return v3)

      (:twenty 1)
      (const v2 20)
      (return v2)

      (:ten 0)
      (const v1 10)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_insn_basic) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v0 0)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST) {
      auto* new_const = new IRInstruction(OPCODE_CONST);
      new_const->set_literal(1);
      new_const->set_dest(0);
      auto* new_const2 = new IRInstruction(OPCODE_CONST);
      new_const2->set_literal(2);
      new_const2->set_dest(0);
      cfg.replace_insns(it, {new_const, new_const2});
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v0 1)
      (const v0 2)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_insn_may_throw) {

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (const v0 0)
      (sget "LFoo;.a:I")
      (move-result-pseudo v0)
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST) {
      auto* sget = new IRInstruction(OPCODE_SGET);
      sget->set_field(DexField::make_field("LFoo;.b:I"));
      auto* move_res = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      move_res->set_dest(0);
      cfg.replace_insns(it, {sget, move_res});
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (sget "LFoo;.b:I")
      (move-result-pseudo v0)
      (sget "LFoo;.a:I")
      (move-result-pseudo v0)
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_insn_may_throw2) {

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (sput v0 "LFoo;.a:I")
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_SPUT) {
      auto* sget = new IRInstruction(OPCODE_SGET);
      sget->set_field(DexField::make_field("LFoo;.a:I"));
      auto* move_res = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      move_res->set_dest(0);
      cfg.replace_insns(it, {sget, move_res});
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (sget "LFoo;.a:I")
      (move-result-pseudo v0)
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_insn_may_throw3) {

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (sget "LFoo;.a:I")
      (move-result-pseudo v0)
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_SGET) {
      auto* sget = new IRInstruction(OPCODE_SGET);
      sget->set_field(DexField::make_field("LFoo;.b:I"));
      auto* move_res = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
      auto temp = cfg.allocate_temp();
      move_res->set_dest(temp);

      auto* sput = new IRInstruction(OPCODE_SPUT);
      sput->set_field(DexField::make_field("LFoo;.a:I"));
      sput->set_src(0, temp);
      cfg.replace_insns(it, {sget, move_res, sput});
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start a)
      (sget "LFoo;.b:I")
      (move-result-pseudo v1)
      (sput v1 "LFoo;.a:I")
      (return v0)
      (.try_end a)

      (.catch (a))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_insn_invoke) {

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (invoke-virtual (v0) "LFoo;.bar:()I")
      (move-result v0)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      cfg.replace_insn(it, dasm(OPCODE_NOP));
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (nop)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, replace_if_with_return) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-gtz v0 :tru)

      (const v1 1)
      (return v1)

      (:tru)
      (const v2 2)
      (return v2)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (opcode::is_a_conditional_branch(it->insn->opcode())) {
      auto* ret = new IRInstruction(OPCODE_RETURN);
      ret->set_src(0, 0);
      cfg.replace_insn(it, ret);
      break;
    }
  }
  code->clear_cfg();

  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, split_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)
      (return v1)

      (:true)
      (const v1 2)
      (add-int v1 v1 v1)
      (return v1)
    )
  )");
  code->build_cfg();

  auto& cfg = code->cfg();

  EXPECT_EQ(cfg.num_blocks(), 3);

  // Simple split
  Block* s_block = cfg.blocks().back();
  EXPECT_EQ(s_block->succs().size(), 0);

  cfg.split_block(s_block->to_cfg_instruction_iterator(*s_block->begin()));

  EXPECT_EQ(cfg.num_blocks(), 4);
  EXPECT_EQ(s_block->succs().size(), 1);
  EXPECT_EQ(s_block->preds().size(), 1);
  EXPECT_EQ(s_block->preds()[0]->src()->begin()->insn->opcode(), OPCODE_CONST);

  // Test split at the end
  s_block = cfg.blocks().back();
  cfg.split_block(
      s_block->to_cfg_instruction_iterator(*std::prev(s_block->end())));
  EXPECT_EQ(cfg.num_blocks(), 5);

  EXPECT_EQ(s_block->succs().size(), 1);
  EXPECT_EQ(s_block->begin()->insn->opcode(), OPCODE_ADD_INT);
  EXPECT_EQ(std::prev(s_block->end())->insn->opcode(), OPCODE_RETURN);

  // Test split_block() throws an instruction when splitting past the last
  // instruction
  EXPECT_THROW(
      cfg.split_block(s_block->to_cfg_instruction_iterator(*s_block->end())),
      RedexException);
}

TEST_F(ControlFlowTest, split_block_before_in_entry_block) {
  const auto* src = R"(
    (
      (load-param v0)
      (const v1 1)
      (add-int v0 v0 v1)
      (return v0)
    )
  )";
  auto code = assembler::ircode_from_string(src);
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* old_entry = cfg.entry_block();
  auto add_it = std::find_if(
      old_entry->begin(), old_entry->end(), [](const MethodItemEntry& mie) {
        return mie.type == MFLOW_OPCODE && mie.insn->opcode() == OPCODE_ADD_INT;
      });

  auto* head = cfg.split_block_before(old_entry, add_it);

  EXPECT_EQ(cfg.entry_block(), head);
  EXPECT_TRUE(head->preds().empty());
  EXPECT_EQ(head->begin()->insn->opcode(), IOPCODE_LOAD_PARAM);
  EXPECT_EQ(old_entry->preds().size(), 1);
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(src);
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, split_block_before_first_insn_of_entry_block) {
  const auto* src = R"(
    (
      (const v0 0)
      (return v0)
    )
  )";
  auto code = assembler::ircode_from_string(src);
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* old_entry = cfg.entry_block();

  auto* head = cfg.split_block_before(
      old_entry->to_cfg_instruction_iterator(old_entry->get_first_insn()));

  EXPECT_EQ(cfg.entry_block(), head);
  EXPECT_TRUE(head->preds().empty());
  EXPECT_EQ(head->num_opcodes(), 0);
  EXPECT_EQ(old_entry->preds().size(), 1);
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(src);
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, split_block_before_in_entry_loop_header) {
  // The entry block of a static method without parameters can be a loop
  // header; its back edge moves to the new first part with the entry.
  const auto* src = R"(
    (
      (:loop)
      (const v0 0)
      (const v1 1)
      (if-eqz v0 :loop)
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(src);
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* old_entry = cfg.entry_block();
  ASSERT_EQ(old_entry->preds().size(), 1);
  auto const1_it = std::next(old_entry->get_first_insn());

  auto* head = cfg.split_block_before(old_entry, const1_it);

  EXPECT_EQ(cfg.entry_block(), head);
  ASSERT_EQ(head->preds().size(), 1);
  EXPECT_EQ(head->preds()[0]->src(), old_entry);
  ASSERT_EQ(old_entry->preds().size(), 1);
  EXPECT_EQ(old_entry->preds()[0]->src(), head);
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(src);
  EXPECT_CODE_EQ(expected.get(), code.get());
}

TEST_F(ControlFlowTest, split_block_before_load_param_of_entry_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (add-int v0 v0 v1)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* entry = cfg.entry_block();
  auto second_param_it = std::next(entry->get_first_insn());

  EXPECT_THROW(cfg.split_block_before(entry, second_param_it), RedexException);
}

TEST_F(ControlFlowTest, block_begins_with) {
  auto full_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)
      (const-string "one")
      (move-result-pseudo v0)
      (return v0)
    )
  )");

  auto partial_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)
      (const-string "one")
      (move-result-pseudo v0)
    )
  )");

  full_code->build_cfg();
  partial_code->build_cfg();

  auto& full_cfg = full_code->cfg();
  auto& partial_cfg = partial_code->cfg();

  EXPECT_TRUE(full_cfg.entry_block()->begins_with(partial_cfg.entry_block()));
  EXPECT_FALSE(partial_cfg.entry_block()->begins_with(full_cfg.entry_block()));
}

TEST_F(ControlFlowTest, get_param_instructions_basic) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const-string "one")
      (move-result-pseudo v0)
      (return v0)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();

  MethodItemEntry* param_insn = &*cfg.entry_block()->begin();
  auto param_insns_range = cfg.get_param_instructions();
  EXPECT_FALSE(param_insns_range.empty());
  EXPECT_EQ(&*param_insns_range.begin(), param_insn);
  EXPECT_EQ(&*param_insns_range.end(), &*std::next(cfg.entry_block()->begin()));
}

TEST_F(ControlFlowTest, get_param_instructions_empty) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.dbg DBG_SET_PROLOGUE_END)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();

  EXPECT_TRUE(cfg.get_param_instructions().empty());
}

TEST_F(ControlFlowTest, get_first_param_instruction) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (return-void)
    )
  )");
  auto* first_param = code->begin()->insn;

  code->build_cfg();
  EXPECT_EQ(code->cfg().get_first_param_instruction(), first_param);
}

// Removing an instruction from linear code leaves an MFLOW_FALLTHROUGH entry
// in its place, which building the CFG keeps at the start of the parameters.
TEST_F(ControlFlowTest, get_first_param_instruction_after_fallthrough) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param-object v1)
      (return-void)
    )
  )");
  auto* second_param = std::next(code->begin())->insn;
  code->remove_opcode(code->begin());

  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(cfg.get_param_instructions().begin()->type, MFLOW_FALLTHROUGH);
  EXPECT_EQ(cfg.get_first_param_instruction(), second_param);
}

TEST_F(ControlFlowTest, get_first_param_instruction_without_params) {
  auto code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");

  code->build_cfg();
  EXPECT_EQ(code->cfg().get_first_param_instruction(), nullptr);
}

TEST_F(ControlFlowTest, no_crash_on_remove_insn) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (invoke-virtual (v0) "LFoo;.bar:()V")
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  auto it = InstructionIterator{cfg, /*is_begin=*/true};
  for (; !it.is_end(); ++it) {
    if (it->insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      break;
    }
  }
  ASSERT_FALSE(it.is_end());

  cfg.remove_insn(it); // Should not crash.
}

TEST_F(ControlFlowTest, move_result_chain) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)

      (.try_start foo)
      (add-int v0 v0 v1)
      (invoke-static (v0) "LCls;.foo:(I)I")

      (move-result v1)
      (return v1)
      (.try_end foo)

      (.catch (foo))
      (const v1 0)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  // Find the add, break that block.
  {
    auto ii = cfg::InstructionIterable(cfg);
    auto add_it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
      return mie.insn->opcode() == OPCODE_ADD_INT;
    });
    ASSERT_FALSE(add_it.is_end());

    cfg.split_block(add_it);
  }

  code->clear_cfg();

  // Ensure that the move-result is in the right location.
  auto invoke_it =
      std::find_if(code->begin(), code->end(), [](const auto& mie) {
        return mie.type == MFLOW_OPCODE &&
               mie.insn->opcode() == OPCODE_INVOKE_STATIC;
      });
  ASSERT_TRUE(invoke_it != code->end()) << show(code);
  auto next_it = std::next(invoke_it);
  ASSERT_TRUE(next_it != code->end()) << show(code);
  ASSERT_EQ(next_it->type, MFLOW_OPCODE) << show(code);
  EXPECT_EQ(next_it->insn->opcode(), OPCODE_MOVE_RESULT) << show(code);
}

namespace {

std::string sanitize(const std::string& s) {
  return std::regex_replace(
      std::regex_replace(std::regex_replace(s, std::regex("0x[0-9a-f]+"), ""),
                         std::regex(R"((^|\n)\[\] +)"),
                         "$1"),
      std::regex(R"( +($|\n))"), "$1");
}

} // namespace

// The entry block always starts the first chain. Ensure that chains are created
// correctly when the entry block is not the first block in id order.
TEST_F(ControlFlowTest, entry_not_first_block_order_first) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->set_entry_block(cfg->blocks().at(2));
    cfg->simplify();
    EXPECT_EQ(cfg->order().at(0), cfg->entry_block()) << show(*cfg);
  }
}

TEST_F(ControlFlowTest, entry_not_first_block_order_first_linearization) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  EXPECT_EQ(sanitize(show(code.get())), R"(TARGET: SIMPLE
OPCODE: IF_EQZ v0
OPCODE: RETURN_VOID
TARGET: SIMPLE
OPCODE: ADD_INT_LIT v0, v0, 1
OPCODE: GOTO
)");
}

TEST_F(ControlFlowTest, empty_block_move_pos) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  EXPECT_EQ(sanitize(show(code.get())), R"(TARGET: SIMPLE
POSITION: LFoo;.m:()V(Foo.java:1)
OPCODE: IF_EQZ v0
OPCODE: RETURN_VOID
TARGET: SIMPLE
OPCODE: ADD_INT_LIT v0, v0, 1
OPCODE: GOTO
)");
}

TEST_F(ControlFlowTest, empty_block_do_not_move_into_block_with_pos) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (goto :next)

      (:next)
      (.pos "LFoo;.m:()V" "Foo.java" 2)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  EXPECT_EQ(sanitize(show(code.get())), R"(POSITION: LFoo;.m:()V(Foo.java:2)
OPCODE: RETURN_VOID
)");
}

TEST_F(ControlFlowTest, empty_block_do_not_move_into_block_with_pos_complex) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (.pos "LFoo;.m:()V" "Foo.java" 2)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  // TODO: This is really a weird case. It is not clear why this is shifted
  //       there.

  EXPECT_EQ(sanitize(show(code.get())), R"(TARGET: SIMPLE
POSITION: LFoo;.m:()V(Foo.java:2)
OPCODE: IF_EQZ v0
OPCODE: RETURN_VOID
TARGET: SIMPLE
POSITION: LFoo;.m:()V(Foo.java:1)
OPCODE: ADD_INT_LIT v0, v0, 1
OPCODE: GOTO
)");
}

TEST_F(ControlFlowTest, empty_block_not_move_source_blocks_complex) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.m:()V" 1)
      (const v0 0)
      (.src_block "LFoo;.m:()V" 2)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (.src_block "LFoo;.m:()V" 3)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  EXPECT_EQ(sanitize(show(code.get())), R"(TARGET: SIMPLE
SOURCE-BLOCKS: LFoo;.m:()V@3()
OPCODE: IF_EQZ v0
OPCODE: RETURN_VOID
TARGET: SIMPLE
OPCODE: ADD_INT_LIT v0, v0, 1
OPCODE: GOTO
)");
}

// Remarks follow the source-block policy in remove_empty_blocks: when the
// emptied block's successor is reached only via it, the remarks move onto the
// successor's head, preserving their original order.
TEST_F(ControlFlowTest, empty_block_moves_remark_to_single_pred_succ) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (.remark "P" "s" 1)
      (.remark "P" "s" 2)
      (goto :next)

      (:next)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  std::vector<int64_t> remarks;
  for (const auto& mie : *code) {
    if (mie.type == MFLOW_REMARK) {
      remarks.push_back(mie.remark->val_int);
    }
  }
  // Both remarks survive on the merged block, in original order (not reversed).
  EXPECT_EQ(remarks, (std::vector<int64_t>{1, 2}));
}

// The drop-guard mirror of empty_block_not_move_source_blocks_complex: the loop
// block has two predecessors, so the emptied entry block's remarks (1, 2) must
// be dropped rather than mis-attributed; only the loop block's own remark (3)
// remains.
TEST_F(ControlFlowTest, empty_block_does_not_move_remark_into_multi_pred_succ) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.remark "P" "s" 1)
      (const v0 0)
      (.remark "P" "s" 2)
      (goto :loop)

      (:true)
      (add-int/lit v0 v0 1)

      (:loop)
      (.remark "P" "s" 3)
      (if-eqz v0 :true)

      (:exit)
      (return-void)
    )
  )");

  {
    ScopedCFG cfg(code.get());
    cfg->entry_block()->remove_insn(cfg->entry_block()->get_first_insn());
  }

  std::vector<int64_t> remarks;
  for (const auto& mie : *code) {
    if (mie.type == MFLOW_REMARK) {
      remarks.push_back(mie.remark->val_int);
    }
  }
  EXPECT_EQ(remarks, (std::vector<int64_t>{3}));
}

TEST_F(ControlFlowTest, non_cfg_case_keys) {
  auto code = assembler::ircode_from_string(R"(
    (
      (switch v0 (:a :b))

      (:exit)
      (return-void)

      (:a 0)
      (const v0 0)
      (goto :exit)

      (:b 1)
      (const v1 1)
      (goto :exit)
    )
)");

  code->build_cfg();
  auto& cfg = code->cfg();
  std::vector<int32_t> case_keys;
  auto* switch_block = cfg.entry_block();
  auto switch_insn = switch_block->get_first_insn();
  EXPECT_NE(switch_insn, switch_block->end());
  EXPECT_EQ(switch_insn->insn->opcode(), OPCODE_SWITCH);
  for (auto* edge : switch_block->succs()) {
    if (edge->type() == cfg::EDGE_GOTO) {
      continue;
    }
    EXPECT_EQ((uint8_t)edge->type(), (uint8_t)cfg::EDGE_BRANCH);
    EXPECT_TRUE(edge->case_key());
    case_keys.push_back(*edge->case_key());
  }
  code->clear_cfg();
  EXPECT_EQ(case_keys.size(), 2);
  std::sort(case_keys.begin(), case_keys.end());
  EXPECT_EQ(case_keys.at(0), 0);
  EXPECT_EQ(case_keys.at(1), 1);
}

TEST_F(ControlFlowTest, insert_block_if) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)

      (const v1 1)
      (return v1)

      (:true)
      (const v1 2)
      (add-int v1 v1 v1)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(cfg.num_blocks(), 3);

  auto* nb0 = cfg.create_block();
  auto* nb1 = cfg.create_block();

  // Now the cfg should be:
  // entry_block --(GOTO)--> goto_block
  //      |
  //      ----(BRANCH) --> branch_block
  auto* entry_block = cfg.entry_block();
  EXPECT_TRUE(entry_block->succs().size() == 2);
  auto* goto_block = entry_block->goes_to();
  EXPECT_TRUE(goto_block);
  auto* branch_edge = cfg.get_succ_edge_of_type(entry_block, cfg::EDGE_BRANCH);
  EXPECT_TRUE(branch_edge);
  auto* branch_block = branch_edge->target();

  cfg.insert_block(entry_block, goto_block, nb0);
  cfg.insert_block(entry_block, branch_block, nb1);

  // Now the cfg should be:
  // entry_block --(GOTO)--> nb0 --(GOTO)-->goto_block
  //      |
  //      ----(BRANCH) --> nb1 -- (GOTO) --> branch_block
  EXPECT_EQ(cfg.num_blocks(), 5);
  EXPECT_TRUE(entry_block->succs().size() == 2);
  EXPECT_TRUE(entry_block->goes_to() != nullptr &&
              entry_block->goes_to() == nb0);
  EXPECT_TRUE(nb0->goes_to() != nullptr && nb0->goes_to() == goto_block);

  auto* new_branch_edge =
      cfg.get_succ_edge_of_type(entry_block, cfg::EDGE_BRANCH);
  EXPECT_TRUE(new_branch_edge);
  EXPECT_TRUE(new_branch_edge->target() == nb1);
  EXPECT_TRUE(nb1->goes_to() != nullptr && nb1->goes_to() == branch_block);
}

TEST_F(ControlFlowTest, insert_block_switch) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (switch v0 (:b :c :d))

     (const v1 100)
     (return v1)

     (:b 1)
     (:c 2)
     (:d 3)
     (const v1 300)
     (return v1)
    )
  )");

  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(cfg.num_blocks(), 3);

  // Now the cfg should be:
  // switch_block --(GOTO)--> default_block
  //    |   |  |
  //    |   |   ----(BRANCH case_key 1) --> branch_block
  //    |   --------(BRANCH case_key 2) -------^  ^
  //    ------------(BRANCH case_key 3)-----------|
  auto* switch_block = cfg.entry_block();
  auto* goto_edge = cfg.get_succ_edge_of_type(switch_block, cfg::EDGE_GOTO);
  EXPECT_TRUE(goto_edge);
  auto branch_edges =
      cfg.get_succ_edges_of_type(switch_block, cfg::EDGE_BRANCH);
  EXPECT_EQ(branch_edges.size(), 3);
  auto* branch_block = branch_edges[0]->target();
  EXPECT_TRUE(branch_block);
  EXPECT_TRUE(branch_edges[1]->target() == branch_block &&
              branch_edges[2]->target() == branch_block);

  auto* nb0 = cfg.create_block();
  cfg.insert_block(switch_block, branch_block, nb0);

  // After insertion the cfg should be:
  // switch_block --(GOTO)--> default_block
  //    |   |  |
  //    |   |   ----(BRANCH case_key 1) -->       nb0 --(GOTO)-->branch_block
  //    |   --------(BRANCH case_key 2) -------^  ^
  //    ------------(BRANCH case_key 3)-----------|
  EXPECT_EQ(cfg.num_blocks(), 4);
  auto new_branch_edges =
      cfg.get_succ_edges_of_type(switch_block, cfg::EDGE_BRANCH);
  EXPECT_EQ(new_branch_edges.size(), 3);
  EXPECT_TRUE(branch_edges[0]->target() == nb0);
  EXPECT_TRUE(branch_edges[1]->target() == nb0);
  EXPECT_TRUE(branch_edges[2]->target() == nb0);
  EXPECT_TRUE(nb0->goes_to() != nullptr && nb0->goes_to() == branch_block);
}

TEST_F(ControlFlowTest, blockUnconditionallyThrowsDirectThrow) {
  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_TRUE(cfg::block_eventually_throws(cfg.entry_block()))
      << "Entry block that directly throws should be flagged";
}

TEST_F(ControlFlowTest, blockUnconditionallyThrowsReturnNotFlagged) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_FALSE(cfg::block_eventually_throws(cfg.entry_block()))
      << "Entry block that returns should NOT be flagged";
}

TEST_F(ControlFlowTest, blockUnconditionallyThrowsConditionalNotFlagged) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :throw)
      (const v1 1)
      (return v1)
      (:throw)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v2)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_FALSE(cfg::block_eventually_throws(cfg.entry_block()))
      << "Entry block with conditional path should NOT be flagged";
}

TEST_F(ControlFlowTest, blockUnconditionallyThrowsInfiniteLoopNotFlagged) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:loop)
      (goto :loop)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_FALSE(cfg::block_eventually_throws(cfg.entry_block()))
      << "Infinite loop should NOT be flagged as unconditionally throwing";
}

namespace {

// One branch, one switch, a typed and a catch-all handler, and (after
// `calculate_exit_block`) ghost edges into a synthetic exit block: every kind
// of edge the graph formats label.
std::unique_ptr<IRCode> code_with_every_edge_type() {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (if-eqz v0 :null)
      (switch v1 (:a :b))
      (.try_start t)
      (invoke-static () "LFoo;.bar:()V")
      (.try_end t)
      (return-object v0)
      (:a 1)
      (const v2 1)
      (return-object v2)
      (:b 7)
      (const v2 7)
      (return-object v2)
      (.catch (t all) "Ljava/lang/IllegalStateException;")
      (const v2 2)
      (return-object v2)
      (.catch (all))
      (const v2 3)
      (return-object v2)
      (:null)
      (new-instance "LFoo;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "LFoo;.<init>:()V")
      (throw v2)
    )
  )");
  code->build_cfg();
  code->cfg().calculate_exit_block();
  return code;
}

} // namespace

TEST_F(ControlFlowTest, blocksReachingReturn) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :throw)
      (const v1 1)
      (return v1)
      (:throw)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v2)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto reaching = cfg.blocks_reaching_return();
  for (auto* block : cfg.blocks()) {
    bool throws = block->branchingness() == opcode::BRANCH_THROW;
    EXPECT_EQ(reaching.count(block), throws ? 0u : 1u) << show(block);
  }
  EXPECT_EQ(reaching.count(cfg.entry_block()), 1u);
}

TEST_F(ControlFlowTest, blocksReachingReturnOfAMethodThatAlwaysThrows) {
  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v0)
    )
  )");
  code->build_cfg();
  EXPECT_TRUE(code->cfg().blocks_reaching_return().empty());
}

TEST_F(ControlFlowTest, blocksReachingABlock) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :other)
      (const v1 1)
      (goto :join)
      (:other)
      (const v1 2)
      (:join)
      (const v2 3)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg::Block* join = nullptr;
  for (auto* block : cfg.blocks()) {
    if (block->branchingness() == opcode::BRANCH_RETURN) {
      join = block;
    }
  }
  ASSERT_NE(join, nullptr);
  // Every block but the join reaches it.
  const auto reaching = cfg::ControlFlowGraph::blocks_reaching({join});
  EXPECT_EQ(reaching.count(join), 0u);
  EXPECT_EQ(reaching.count(cfg.entry_block()), 1u);
  EXPECT_EQ(reaching.size(), cfg.num_blocks() - 1);
  // Walking only through the entry block, nothing reaches the join, whose
  // predecessors are the two branches; the entry reaches the branches.
  const UnorderedSet<cfg::Block*> within{cfg.entry_block()};
  const auto entry_only =
      cfg::ControlFlowGraph::blocks_reaching({join}, &within);
  EXPECT_EQ(entry_only.size(), 0u);
  std::vector<cfg::Block*> branches;
  for (const auto* edge : join->preds()) {
    branches.push_back(edge->src());
  }
  EXPECT_EQ(cfg::ControlFlowGraph::blocks_reaching(branches, &within).size(),
            1u);
}

TEST_F(ControlFlowTest, blockInALoopReachesItself) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (:loop)
      (add-int/lit v0 v0 -1)
      (if-nez v0 :loop)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg::Block* loop = nullptr;
  for (auto* block : cfg.blocks()) {
    if (block->branchingness() == opcode::BRANCH_IF) {
      loop = block;
    }
  }
  ASSERT_NE(loop, nullptr);
  EXPECT_EQ(cfg::ControlFlowGraph::blocks_reaching({loop}).count(loop), 1u);
}

TEST_F(ControlFlowTest, write_mermaid_format) {
  auto code = code_with_every_edge_type();
  std::ostringstream out;
  code->cfg().write_mermaid_format(out);
  EXPECT_EQ(out.str(), R"MERMAID(flowchart TD
  B0["B0 (entry)<br/>OPCODE: IOPCODE_LOAD_PARAM_OBJECT v0<br/>OPCODE: IOPCODE_LOAD_PARAM v1<br/>OPCODE: IF_EQZ v0"]
  B1["B1<br/>OPCODE: SWITCH v1"]
  B2["B2<br/>OPCODE: INVOKE_STATIC LFoo;.bar:()V"]
  B4["B4<br/>OPCODE: RETURN_OBJECT v0"]
  B5["B5<br/>OPCODE: CONST v2, 1<br/>OPCODE: RETURN_OBJECT v2"]
  B6["B6<br/>OPCODE: CONST v2, 7<br/>OPCODE: RETURN_OBJECT v2"]
  B7["B7<br/>OPCODE: CONST v2, 2<br/>OPCODE: RETURN_OBJECT v2"]
  B8["B8<br/>OPCODE: CONST v2, 3<br/>OPCODE: RETURN_OBJECT v2"]
  B9["B9<br/>OPCODE: NEW_INSTANCE LFoo;<br/>OPCODE: IOPCODE_MOVE_RESULT_PSEUDO_OBJECT v2<br/>OPCODE: INVOKE_DIRECT v2, LFoo;.#lt;init#gt;:()V<br/>OPCODE: THROW v2"]
  B10["B10 (exit)"]
  B0 -->|"br"| B9
  B0 --> B1
  B1 -->|"br 1"| B5
  B1 -->|"br 7"| B6
  B1 --> B2
  B2 -.->|"th Ljava/lang/IllegalStateException;"| B7
  B2 -.->|"th A"| B8
  B2 --> B4
  B4 -.->|"gh"| B10
  B5 -.->|"gh"| B10
  B6 -.->|"gh"| B10
  B7 -.->|"gh"| B10
  B8 -.->|"gh"| B10
  B9 -.->|"gh"| B10
)MERMAID");
}

TEST_F(ControlFlowTest, write_mermaid_format_escapes_labels) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const-string "say \"hi\" #1 <&>")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
  code->build_cfg();
  std::ostringstream out;
  code->cfg().write_mermaid_format(out);
  EXPECT_EQ(out.str(), R"MERMAID(flowchart TD
  B0["B0 (entry)<br/>OPCODE: CONST_STRING #quot;say \#quot;hi\#quot; #35;1 #lt;#amp;#gt;#quot;<br/>OPCODE: IOPCODE_MOVE_RESULT_PSEUDO_OBJECT v0<br/>OPCODE: RETURN_OBJECT v0"]
)MERMAID");
}

TEST_F(ControlFlowTest, write_dot_format) {
  auto code = code_with_every_edge_type();
  std::ostringstream out;
  code->cfg().write_dot_format(out);
  // Entries are shown with their addresses, which change from run to run.
  auto dot =
      std::regex_replace(out.str(), std::regex(R"(\[0x[0-9a-f]+\] )"), "");
  EXPECT_EQ(dot, R"DOT(digraph {
node [shape=box];
B0 [label="B0 (entry)\lOPCODE: IOPCODE_LOAD_PARAM_OBJECT v0\lOPCODE: IOPCODE_LOAD_PARAM v1\lOPCODE: IF_EQZ v0\l"];
B1 [label="B1\lOPCODE: SWITCH v1\l"];
B2 [label="B2\lOPCODE: INVOKE_STATIC LFoo;.bar:()V\l"];
B4 [label="B4\lOPCODE: RETURN_OBJECT v0\l"];
B5 [label="B5\lOPCODE: CONST v2, 1\lOPCODE: RETURN_OBJECT v2\l"];
B6 [label="B6\lOPCODE: CONST v2, 7\lOPCODE: RETURN_OBJECT v2\l"];
B7 [label="B7\lOPCODE: CONST v2, 2\lOPCODE: RETURN_OBJECT v2\l"];
B8 [label="B8\lOPCODE: CONST v2, 3\lOPCODE: RETURN_OBJECT v2\l"];
B9 [label="B9\lOPCODE: NEW_INSTANCE LFoo;\lOPCODE: IOPCODE_MOVE_RESULT_PSEUDO_OBJECT v2\lOPCODE: INVOKE_DIRECT v2, LFoo;.<init>:()V\lOPCODE: THROW v2\l"];
B10 [label="B10 (exit)\l"];
B0 -> B9 [label="br"];
B0 -> B1;
B1 -> B5 [label="br 1"];
B1 -> B6 [label="br 7"];
B1 -> B2;
B2 -> B7 [label="th Ljava/lang/IllegalStateException;"];
B2 -> B8 [label="th A"];
B2 -> B4;
B4 -> B10 [label="gh"];
B5 -> B10 [label="gh"];
B6 -> B10 [label="gh"];
B7 -> B10 [label="gh"];
B8 -> B10 [label="gh"];
B9 -> B10 [label="gh"];
}
)DOT");
}

TEST_F(ControlFlowTest, ensure_entry_block_without_preds) {
  auto straight = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (return v0)
    )
  )");
  straight->build_cfg();
  auto& straight_cfg = straight->cfg();
  auto* straight_entry = straight_cfg.entry_block();
  EXPECT_EQ(straight_cfg.ensure_entry_block_without_preds(), straight_entry);
  EXPECT_EQ(straight_cfg.num_blocks(), 1);
  straight->clear_cfg();

  // d8 compiles `static void f() { do { use(); } while (cond()); }` to code
  // whose first instruction is the loop header.
  auto loop = assembler::ircode_from_string(R"(
    (
      (:loop)
      (invoke-static () "LFoo;.use:()V")
      (invoke-static () "LFoo;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )");
  loop->build_cfg();
  auto& loop_cfg = loop->cfg();
  auto* loop_header = loop_cfg.entry_block();
  ASSERT_FALSE(loop_header->preds().empty());
  auto* loop_entry = loop_cfg.ensure_entry_block_without_preds();
  EXPECT_EQ(loop_entry, loop_cfg.entry_block());
  EXPECT_NE(loop_entry, loop_header);
  EXPECT_TRUE(loop_entry->preds().empty());
  EXPECT_EQ(loop_entry->goes_to(), loop_header);
  loop_cfg.push_front(loop_entry,
                      (new IRInstruction(OPCODE_CONST))
                          ->set_dest(loop_cfg.allocate_temp())
                          ->set_literal(7));
  loop->clear_cfg();
  auto expected_loop = assembler::ircode_from_string(R"(
    (
      (const v1 7)
      (:loop)
      (invoke-static () "LFoo;.use:()V")
      (invoke-static () "LFoo;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(loop.get(), expected_loop.get());

  // The new entry block carries a synthetic copy of the loop header's first
  // source block, so that the method's entry still tells how hot it is.
  auto profiled_loop = assembler::ircode_from_string(R"(
    (
      (:loop)
      (.src_block "LFoo;.f:()V" 0 (0.5 1.0))
      (invoke-static () "LFoo;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )");
  profiled_loop->build_cfg();
  auto& profiled_cfg = profiled_loop->cfg();
  auto* profiled_header = profiled_cfg.entry_block();
  auto* profiled_entry = profiled_cfg.ensure_entry_block_without_preds();
  ASSERT_NE(profiled_entry, profiled_header);
  auto* header_sb = source_blocks::get_first_source_block(profiled_header);
  auto* entry_sb = source_blocks::get_first_source_block(profiled_entry);
  ASSERT_NE(header_sb, nullptr);
  ASSERT_NE(entry_sb, nullptr);
  EXPECT_EQ(entry_sb->id, SourceBlock::kSyntheticId);
  EXPECT_EQ(entry_sb->src, header_sb->src);
  EXPECT_EQ(entry_sb->get_val(0), header_sb->get_val(0));
  EXPECT_EQ(header_sb->id, 0);
  EXPECT_EQ(profiled_entry->get_first_insn(), profiled_entry->end());
  profiled_loop->clear_cfg();
}

TEST_F(ControlFlowTest, insert_after_param_loads) {
  auto with_params = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (return v0)
    )
  )");
  with_params->build_cfg();
  auto& with_params_cfg = with_params->cfg();
  with_params_cfg.insert_after_param_loads(
      {(new IRInstruction(OPCODE_CONST))
           ->set_dest(with_params_cfg.allocate_temp())
           ->set_literal(7)});
  with_params->clear_cfg();
  auto expected_with_params = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (const v2 7)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(with_params.get(), expected_with_params.get());

  auto without_params = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (return v0)
    )
  )");
  without_params->build_cfg();
  auto& without_params_cfg = without_params->cfg();
  without_params_cfg.insert_after_param_loads(
      {(new IRInstruction(OPCODE_CONST))
           ->set_dest(without_params_cfg.allocate_temp())
           ->set_literal(7)});
  without_params->clear_cfg();
  auto expected_without_params = assembler::ircode_from_string(R"(
    (
      (const v1 7)
      (const v0 1)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(without_params.get(), expected_without_params.get());

  // The inserted code precedes the position of the first statement, to which
  // it does not belong, and follows a synthetic copy of the source block that
  // covers the first instruction, which stays in place.
  auto with_source_block = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.pos:dbg_0 "LFoo;.bar:(I)I" Foo.java 10)
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (return v0)
    )
  )");
  with_source_block->build_cfg();
  auto& with_source_block_cfg = with_source_block->cfg();
  with_source_block_cfg.insert_after_param_loads(
      {(new IRInstruction(IOPCODE_INIT_CLASS))
           ->set_type(DexType::make_type("LFoo;"))});
  with_source_block->clear_cfg();
  auto expected_with_source_block = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 4294967295 (4 1))
      (init-class "LFoo;")
      (.pos:dbg_0 "LFoo;.bar:(I)I" Foo.java 10)
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(with_source_block.get(), expected_with_source_block.get());

  auto no_params_with_source_block = assembler::ircode_from_string(R"(
    (
      (.pos:dbg_0 "LFoo;.baz:()V" Foo.java 20)
      (.src_block "LFoo;.baz:()V" 0 (4 1))
      (return-void)
    )
  )");
  no_params_with_source_block->build_cfg();
  no_params_with_source_block->cfg().insert_after_param_loads(
      {(new IRInstruction(IOPCODE_INIT_CLASS))
           ->set_type(DexType::make_type("LFoo;"))});
  no_params_with_source_block->clear_cfg();
  auto expected_no_params_with_source_block = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.baz:()V" 4294967295 (4 1))
      (init-class "LFoo;")
      (.pos:dbg_0 "LFoo;.baz:()V" Foo.java 20)
      (.src_block "LFoo;.baz:()V" 0 (4 1))
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(no_params_with_source_block.get(),
                 expected_no_params_with_source_block.get());
}

// Inserting nothing changes nothing.
TEST_F(ControlFlowTest, insert_after_param_loads_nothing) {
  const char* body = R"(
    (
      (load-param v0)
      (.pos:dbg_0 "LFoo;.bar:(I)I" Foo.java 10)
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (return v0)
    )
  )";
  auto code = assembler::ircode_from_string(body);
  code->build_cfg();
  code->cfg().insert_after_param_loads({});
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(body);
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// When the method's first instruction is in a try region, the inserted
// `init-class` ends the entry block, and the rest of the method keeps its own
// entry source block, not a second copy in front of it.
TEST_F(ControlFlowTest,
       insert_after_param_loads_in_try_keeps_entry_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.try_start a)
      (.pos:dbg_0 "LFoo;.baz:()V" Foo.java 20)
      (.src_block "LFoo;.baz:()V" 0 (4 1))
      (invoke-static () "LFoo;.qux:()V")
      (.try_end a)
      (return-void)
      (.catch (a) "LBar;")
      (.src_block "LFoo;.baz:()V" 1 (0 0))
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.insert_after_param_loads({(new IRInstruction(IOPCODE_INIT_CLASS))
                                    ->set_type(DexType::make_type("LFoo;"))});

  size_t synthetic = 0;
  const SourceBlock* covering_call = nullptr;
  for (auto* block : cfg.blocks()) {
    const SourceBlock* last = nullptr;
    for (auto& mie : *block) {
      if (mie.type == MFLOW_SOURCE_BLOCK) {
        last = mie.src_block.get();
        synthetic += last->id == SourceBlock::kSyntheticId ? 1 : 0;
      } else if (mie.type == MFLOW_OPCODE &&
                 mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
        covering_call = last;
      }
    }
  }
  EXPECT_EQ(synthetic, 1u) << show(cfg);
  ASSERT_NE(covering_call, nullptr) << show(cfg);
  EXPECT_EQ(covering_call->id, 0u) << show(cfg);
}

// A source block ahead of the load-param instructions already covers the
// inserted code, so it gets no copy in front of it; the code after the
// `init-class`, a segment of its own, gets the usual copy after it.
TEST_F(ControlFlowTest, insert_after_param_loads_source_block_before_params) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (load-param v0)
      (return v0)
    )
  )");
  code->build_cfg();
  code->cfg().insert_after_param_loads(
      {(new IRInstruction(IOPCODE_INIT_CLASS))
           ->set_type(DexType::make_type("LFoo;"))});
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (load-param v0)
      (init-class "LFoo;")
      (.src_block "LFoo;.bar:(I)I" 4294967295 (4 1))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// With `disable_violation_fixes`, the inserted code gets no copy of the entry
// source block, and without parameters it goes after the first statement's
// position and source block, as before.
TEST_F(ControlFlowTest, insert_after_param_loads_without_fixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto with_params = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.pos:dbg_0 "LFoo;.bar:(I)I" Foo.java 10)
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (return v0)
    )
  )");
  with_params->build_cfg();
  with_params->cfg().insert_after_param_loads(
      {(new IRInstruction(IOPCODE_INIT_CLASS))
           ->set_type(DexType::make_type("LFoo;"))});
  with_params->clear_cfg();
  auto expected_with_params = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (init-class "LFoo;")
      (.pos:dbg_0 "LFoo;.bar:(I)I" Foo.java 10)
      (.src_block "LFoo;.bar:(I)I" 0 (4 1))
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(with_params.get(), expected_with_params.get());

  auto no_params = assembler::ircode_from_string(R"(
    (
      (.pos:dbg_0 "LFoo;.baz:()V" Foo.java 20)
      (.src_block "LFoo;.baz:()V" 0 (4 1))
      (return-void)
    )
  )");
  no_params->build_cfg();
  no_params->cfg().insert_after_param_loads(
      {(new IRInstruction(IOPCODE_INIT_CLASS))
           ->set_type(DexType::make_type("LFoo;"))});
  no_params->clear_cfg();
  auto expected_no_params = assembler::ircode_from_string(R"(
    (
      (.pos:dbg_0 "LFoo;.baz:()V" Foo.java 20)
      (.src_block "LFoo;.baz:()V" 0 (4 1))
      (init-class "LFoo;")
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(no_params.get(), expected_no_params.get());
}

// d8 compiles `static void f() { do { use(); } while (cond()); }` to code whose
// first instruction is the loop header, so the entry block has a back edge.
// Code inserted at method entry must still run once per call.
TEST_F(ControlFlowTest, insert_after_param_loads_entry_is_loop_header) {
  auto code = assembler::ircode_from_string(R"(
    (
      (:loop)
      (invoke-static () "LFoo;.use:()V")
      (invoke-static () "LFoo;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  ASSERT_FALSE(cfg.entry_block()->preds().empty());
  cfg.insert_after_param_loads({(new IRInstruction(IOPCODE_INIT_CLASS))
                                    ->set_type(DexType::make_type("LFoo;"))});
  EXPECT_TRUE(cfg.entry_block()->preds().empty()) << show(cfg);
  code->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (init-class "LFoo;")
      (:loop)
      (invoke-static () "LFoo;.use:()V")
      (invoke-static () "LFoo;.cond:()Z")
      (move-result v0)
      (if-nez v0 :loop)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

namespace {

const char* const k_three_way_switch = R"(
  (
    (load-param v0)
    (switch v0 (:c0 :c1 :c2))
    (return v0)

    (:c0 0)
    (const v0 10)
    (return v0)

    (:c1 1)
    (const v0 11)
    (return v0)

    (:c2 2)
    (const v0 12)
    (return v0)
  )
)";

std::unique_ptr<IRCode> build_and_linearize(
    const std::string& code_str,
    const std::function<void(ControlFlowGraph&)>& edit = {}) {
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  if (edit) {
    edit(code->cfg());
  }
  code->clear_cfg();
  return code;
}

} // namespace

// Retargeting an edge to the block it already enters leaves the CFG
// unchanged, so it must leave the linearized code unchanged too.
TEST_F(ControlFlowTest, noop_retarget_keeps_layout) {
  auto unedited = build_and_linearize(k_three_way_switch);

  auto edited = assembler::ircode_from_string(k_three_way_switch);
  edited->build_cfg();
  auto& cfg = edited->cfg();
  auto* case0 = cfg.get_succ_edge_if(
      cfg.entry_block(), [](const Edge* e) { return e->case_key() == 0; });
  ASSERT_NE(case0, nullptr);
  cfg.set_edge_target(case0, case0->target());
  edited->clear_cfg();

  EXPECT_CODE_EQ(edited.get(), unedited.get());
}

// Two CFGs with the same blocks and edges linearize to the same code, no matter
// in which order their edges were added.
TEST_F(ControlFlowTest, layout_ignores_edge_insertion_order) {
  auto unedited = build_and_linearize(k_three_way_switch);

  auto edited = assembler::ircode_from_string(k_three_way_switch);
  edited->build_cfg();
  auto& cfg = edited->cfg();
  auto* switch_block = cfg.entry_block();
  std::vector<Edge*> old_edges(switch_block->succs().begin(),
                               switch_block->succs().end());
  // Re-add every successor edge in reverse order, then delete the originals.
  for (auto it = old_edges.rbegin(); it != old_edges.rend(); ++it) {
    Edge* e = *it;
    if (e->case_key()) {
      cfg.add_edge(switch_block, e->target(), *e->case_key());
    } else {
      cfg.add_edge(switch_block, e->target(), e->type());
    }
  }
  for (Edge* e : old_edges) {
    cfg.delete_edge(e);
  }
  edited->clear_cfg();

  EXPECT_CODE_EQ(edited.get(), unedited.get());
}

// Building a CFG from linearized code and linearizing it again reproduces the
// same code: the layout of the last instruction of a try region that falls
// through to non-throwing code must not alternate between round trips.
TEST_F(ControlFlowTest, linearize_round_trip_is_fixpoint) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (invoke-static (v1) "LFoo;.f0:(I)V")
      (.try_start c0)
      (invoke-static (v1) "LFoo;.f1:(I)V")
      (add-int/lit v1 v1 5)
      (return-void)
      (.try_end c0)

      (.catch (c0))
      (move-exception v2)
      (throw v2)
    )
  )");
  code->build_cfg();
  code->clear_cfg();
  auto once = assembler::to_string(code.get());
  code->build_cfg();
  code->clear_cfg();
  EXPECT_EQ(assembler::to_string(code.get()), once);
}

namespace {

// A method, the instruction after which a pass splits its block before the
// first linearization (if any), and the layout every linearization must give.
struct GotoLayoutCase {
  std::string name;
  std::string code;
  std::optional<IROpcode> split_after;
  std::string layout;
};

void PrintTo(const GotoLayoutCase& c, std::ostream* os) { *os << c.name; }

class GotoLayoutTest : public ControlFlowTest,
                       public ::testing::WithParamInterface<GotoLayoutCase> {};

} // namespace

// A goto's target is laid out right after its source unless that would
// certainly start or end a try region, or the target already follows another
// block. Rebuilding the CFG from that layout merges no block whose goto this
// rule would decide differently, so every later linearization gives the same
// layout.
TEST_P(GotoLayoutTest, layout_survives_round_trips) {
  const auto& param = GetParam();
  auto code = build_and_linearize(param.code, [&](ControlFlowGraph& cfg) {
    if (param.split_after) {
      auto ii = cfg::InstructionIterable(cfg);
      auto it = std::find_if(ii.begin(), ii.end(), [&](const auto& mie) {
        return mie.insn->opcode() == *param.split_after;
      });
      ASSERT_FALSE(it.is_end());
      cfg.split_block(it);
    }
  });
  auto layout = assembler::ircode_from_string(param.layout);
  EXPECT_CODE_EQ(code.get(), layout.get());
  code->build_cfg();
  code->clear_cfg();
  EXPECT_CODE_EQ(code.get(), layout.get());
}

INSTANTIATE_TEST_SUITE_P(
    ControlFlowTest,
    GotoLayoutTest,
    ::testing::Values(
        // `y = 1` and `y = 2` cannot throw and take the try region of the
        // block before them, so `y = 1` falls through to `y = 2` and on to
        // `k()`, and only `b()` needs a goto:
        //   if (x != 0) { b(); } else { y = 1; }
        //   y = 2;
        //   k();
        // with `b()` and `k()` guarded by the same handler.
        GotoLayoutCase{"non_throwing_target_in_try_falls_through",
                       R"((
              (load-param v0)
              (if-eqz v0 :a)
              (.try_start t)
              (invoke-static () "LFoo;.b:()V")
              (.try_end t)
              (goto :j)

              (:a)
              (const v1 1)

              (:j)
              (const v1 2)
              (.try_start t)
              (invoke-static () "LFoo;.k:()V")
              (.try_end t)
              (return-void)

              (.catch (t))
              (return-void)
            ))",
                       std::nullopt,
                       R"((
              (load-param v0)
              (if-eqz v0 :a)
              (.try_start t)
              (invoke-static () "LFoo;.b:()V")
              (goto :j)

              (:a)
              (const v1 1)

              (:j)
              (const v1 2)
              (invoke-static () "LFoo;.k:()V")
              (return-void)
              (.try_end t)

              (.catch (t))
              (return-void)
            ))"},
        // A pass splits the block after `y = f()`. The rest cannot throw and
        // takes the try region of the block before it, so it stays right after
        // its `move-result`, where it was before the split:
        //   if (x != 0) {
        //     do {
        //       y = 6;
        //       try { y = f(); m = 3; } catch (Throwable t) { y = 7; return; }
        //     } while (y == 0);
        //   }
        //   y = 6;
        GotoLayoutCase{"target_after_move_result_split_falls_through",
                       R"((
              (load-param v0)
              (if-eqz v0 :exit)

              (:loop)
              (const v1 6)
              (.try_start t)
              (invoke-static () "LFoo;.f:()I")
              (move-result v1)
              (const v2 3)
              (if-eqz v1 :loop)
              (.try_end t)

              (:exit)
              (const v1 6)
              (return-void)

              (.catch (t))
              (const v1 7)
              (return-void)
            ))",
                       OPCODE_MOVE_RESULT,
                       R"((
              (load-param v0)
              (if-eqz v0 :exit)

              (:loop)
              (const v1 6)
              (.try_start t)
              (invoke-static () "LFoo;.f:()I")
              (move-result v1)
              (const v2 3)
              (if-eqz v1 :loop)

              (:exit)
              (const v1 6)
              (return-void)
              (.try_end t)

              (.catch (t))
              (const v1 7)
              (return-void)
            ))"},
        // `y = 2` has two predecessors, so which try region it ends up in is
        // not known yet when the goto into `k()` is decided. That goto's target
        // still stays with it, which saves a goto here but elsewhere can cost a
        // try region boundary:
        //   if (x != 0) { a(); } else { y = 1; }
        //   y = 2;
        //   try { k(); } catch (Throwable t) {}
        GotoLayoutCase{"target_after_source_of_unknown_region_falls_through",
                       R"((
              (load-param v0)
              (if-eqz v0 :a)
              (invoke-static () "LFoo;.a:()V")
              (goto :j)

              (:a)
              (const v1 1)

              (:j)
              (const v1 2)
              (.try_start t)
              (invoke-static () "LFoo;.k:()V")
              (.try_end t)
              (return-void)

              (.catch (t))
              (return-void)
            ))",
                       std::nullopt,
                       R"((
              (load-param v0)
              (if-eqz v0 :a)
              (invoke-static () "LFoo;.a:()V")

              (:j)
              (const v1 2)
              (.try_start t)
              (invoke-static () "LFoo;.k:()V")
              (return-void)

              (:a)
              (const v1 1)
              (goto :j)
              (.try_end t)

              (.catch (t))
              (return-void)
            ))"},
        // `y = 1` takes the try region of `a()`, which differs from that of
        // `c()`, so falling through to `c()` would certainly end one try region
        // and start another, and the goto stays:
        //   if (x != 0) {
        //     try { a(); } catch (Throwable t) { return; }
        //     y = 1;
        //   }
        //   try { c(); } catch (Throwable t) { y = 2; return; }
        GotoLayoutCase{"target_in_other_try_region_keeps_goto",
                       R"((
              (load-param v0)
              (if-eqz v0 :c)
              (.try_start t1)
              (invoke-static () "LFoo;.a:()V")
              (.try_end t1)
              (const v1 1)
              (goto :c)

              (:c)
              (.try_start t2)
              (invoke-static () "LFoo;.c:()V")
              (.try_end t2)
              (return-void)

              (.catch (t1))
              (return-void)

              (.catch (t2))
              (const v1 2)
              (return-void)
            ))",
                       std::nullopt,
                       R"((
              (load-param v0)
              (if-eqz v0 :c)
              (.try_start t1)
              (invoke-static () "LFoo;.a:()V")
              (const v1 1)
              (goto :c)
              (.try_end t1)

              (.catch (t1))
              (return-void)

              (.try_start t2)
              (:c)
              (invoke-static () "LFoo;.c:()V")
              (return-void)
              (.try_end t2)

              (.catch (t2))
              (const v1 2)
              (return-void)
            ))"},
        // The entry block is laid out first, so it takes no try region, even
        // when it is a loop head that a block in a try region jumps back to. A
        // pass splits the block after the entry, which leaves `y = x + 1`, a
        // block that cannot throw. It falls through to `f()`, and still does
        // after a rebuild merges the two, because the entry block keeps its own
        // try region (none) instead of taking that of `g()`, which jumps back
        // to it:
        //   while (true) {
        //     x = 0;
        //     if (x == 0) { h(); }
        //     y = x + 1;
        //     f();
        //     while (true) {
        //       try { g(); break; } catch (Throwable t) { k(); }
        //     }
        //   }
        GotoLayoutCase{"entry_loop_head_takes_no_try_region",
                       R"((
              (:head)
              (const v0 0)
              (if-eqz v0 :other)

              (:join)
              (add-int/lit v1 v0 1)
              (invoke-static () "LFoo;.f:()V")
              (.try_start t)
              (:body)
              (invoke-static () "LFoo;.g:()V")
              (goto :head)
              (.try_end t)

              (:other)
              (invoke-static () "LFoo;.h:()V")
              (goto :join)

              (.catch (t))
              (invoke-static () "LFoo;.k:()V")
              (goto :body)
            ))",
                       OPCODE_ADD_INT_LIT,
                       R"((
              (:head)
              (const v0 0)
              (if-eqz v0 :other)

              (:join)
              (add-int/lit v1 v0 1)
              (invoke-static () "LFoo;.f:()V")
              (.try_start t)
              (:body)
              (invoke-static () "LFoo;.g:()V")
              (goto :head)
              (.try_end t)

              (.catch (t))
              (invoke-static () "LFoo;.k:()V")
              (goto :body)

              (:other)
              (invoke-static () "LFoo;.h:()V")
              (goto :join)
            ))"}),
    [](const ::testing::TestParamInfo<GotoLayoutCase>& info) {
      return info.param.name;
    });

// The block after a try region is laid out right after it, so the try falls
// through to it, even when one of the catch handlers resumes there too:
//   try { f(); } catch (ExA e) {} catch (Throwable t) { g(t); return 2; }
//   return 1;
TEST_F(ControlFlowTest, goto_target_shared_with_catch_falls_through) {
  auto code = build_and_linearize(R"(
    (
      (load-param v0)
      (.try_start t0)
      (invoke-static (v0) "LFoo;.f0:(I)V")
      (.try_end t0)

      (.catch (t0 t1) "LExA;")
      (const v1 1)
      (return v1)

      (.catch (t1))
      (move-exception v2)
      (invoke-static (v2) "LFoo;.g:(Ljava/lang/Throwable;)V")
      (const v1 2)
      (return v1)
    )
  )");
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.try_start t0)
      (invoke-static (v0) "LFoo;.f0:(I)V")
      (.try_end t0)

      (.catch (t0 t1) "LExA;")
      (const v1 1)
      (return v1)

      (.catch (t1))
      (move-exception v2)
      (invoke-static (v2) "LFoo;.g:(Ljava/lang/Throwable;)V")
      (const v1 2)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// For
//
//   static int lastIndexOf(int[] a, int x) {
//     for (int i = a.length - 1; i >= 0; i--) {
//       if (a[i] == x) return i;
//     }
//     return -1;
//   }
//
// the loop's exit test falls through to `return -1`, although the entry block
// reaches `return -1` first, through its branch. The exit test needs no goto.
TEST_F(ControlFlowTest, goto_sequence_reached_in_the_middle_stays_together) {
  const char* const code_str = R"(
    (
      (load-param-object v4)
      (load-param v5)
      (array-length v4)
      (move-result-pseudo v0)
      (const v1 -1)
      (add-int v0 v0 v1)
      (if-ltz v0 :exit)

      (:loop)
      (add-int/lit v2 v0 -1)
      (aget v4 v0)
      (move-result-pseudo v3)
      (if-ne v5 v3 :next)
      (return v0)

      (:next)
      (if-gez v2 :continue)

      (:exit)
      (return v1)

      (:continue)
      (move v0 v2)
      (goto :loop)
    )
  )";
  auto code = build_and_linearize(code_str);
  auto expected = assembler::ircode_from_string(code_str);
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// Each block of the cycle between `:a` and `:b` has a goto into it from the
// other, and branches enter the cycle at both, so neither starts a chain until
// all other blocks have started theirs.
TEST_F(ControlFlowTest, goto_cycle_entered_by_branches_gets_a_chain) {
  auto code = build_and_linearize(R"(
    (
      (load-param v0)
      (if-eqz v0 :a)
      (if-gtz v0 :b)
      (return-void)

      (:a)
      (const v1 0)
      (goto :b)

      (:b)
      (const v1 1)
      (goto :a)
    )
  )");
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :a)
      (if-gtz v0 :b)
      (return-void)

      (:a)
      (const v1 0)

      (:b)
      (const v1 1)
      (goto :a)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// Invalid code whose entry block starts with a move-result is still laid out,
// so that IRTypeChecker can report it, also when the entry block is its own
// only predecessor.
TEST_F(ControlFlowTest, entry_move_result_loop_is_laid_out) {
  auto code = build_and_linearize(R"(
    (
      (:loop)
      (move-result v0)
      (if-eqz v0 :loop)
      (return-void)
    )
  )");
  auto expected = assembler::ircode_from_string(R"(
    (
      (:loop)
      (move-result v0)
      (if-eqz v0 :loop)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected.get());
}

// The same CFG linearizes to the same code no matter in which order its blocks
// were created. Here the blocks that the cases jump to come before the cases
// in one input and after them in the other, so their block ids differ.
TEST_F(ControlFlowTest, layout_ignores_block_creation_order) {
  auto targets_first = build_and_linearize(R"(
    (
      (load-param v0)
      (switch v0 (:c1 :c2))
      (:default)
      (return-void)

      (:r1)
      (const v1 1)
      (return-void)

      (:r2)
      (const v1 2)
      (return-void)

      (:c1 1)
      (const v1 9)
      (if-ne v0 v1 :default)
      (goto :r1)

      (:c2 2)
      (const v1 6)
      (if-ne v0 v1 :default)
      (goto :r2)
    )
  )");
  auto cases_first = build_and_linearize(R"(
    (
      (load-param v0)
      (switch v0 (:c1 :c2))
      (:default)
      (return-void)

      (:c1 1)
      (const v1 9)
      (if-ne v0 v1 :default)
      (goto :r1)

      (:c2 2)
      (const v1 6)
      (if-ne v0 v1 :default)
      (goto :r2)

      (:r1)
      (const v1 1)
      (return-void)

      (:r2)
      (const v1 2)
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(targets_first.get(), cases_first.get());
}

TEST_F(ControlFlowTest, isUniquelyReachedViaPred) {
  auto code = assembler::ircode_from_string(R"(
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
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();

  // The method's start and the backedge both enter the entry block.
  auto* entry = cfg.entry_block();
  ASSERT_EQ(1u, entry->preds().size());
  EXPECT_FALSE(entry->is_uniquely_reached_via_pred());

  auto* header = entry->goes_to();
  ASSERT_EQ(2u, header->preds().size());
  EXPECT_FALSE(header->is_uniquely_reached_via_pred());

  auto* latch = header->goes_to();
  ASSERT_EQ(1u, latch->preds().size());
  EXPECT_TRUE(latch->is_uniquely_reached_via_pred());
}

namespace {

// A field read covered by a try region, followed by a block that starts with
// the read's move-result-pseudo and holds an `instance-of`, which may throw,
// without a catch edge, as ReduceBooleanBranches leaves a null test it turns
// into `instance-of Object`. `before` goes between the move-result and the
// `const` that the `instance-of` replaces.
std::unique_ptr<IRCode> build_untried_instance_of_after_move_result(
    const std::string& before) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:()Z" 0 (1.0 1.0) (1.0 1.0))
      (.try_start c0)
      (.src_block "LFoo;.bar:()Z" 5 (3.0 0.5) (2.0 0.5))
      (iget-object v0 "LFoo;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      )" + before + R"(
      (const v2 1)
      (return v2)
      (.try_end c0)

      (.catch (c0))
      (.src_block "LFoo;.bar:()Z" 9 (0.0 0.0) (0.0 0.0))
      (move-exception v3)
      (throw v3)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  auto ii = cfg::InstructionIterable(cfg);
  auto it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == OPCODE_CONST;
  });
  always_assert(!it.is_end());
  auto* instance_of = new IRInstruction(OPCODE_INSTANCE_OF);
  instance_of->set_type(DexType::make_type("Ljava/lang/Object;"))
      ->set_src(0, 1);
  auto* move_result = new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO);
  move_result->set_dest(2);
  cfg.replace_insns(it, std::vector<IRInstruction*>{instance_of, move_result});
  return code;
}

// The block that holds the field read's move-result-pseudo, which the round
// trip cuts off from the `instance-of` after it.
cfg::Block* move_result_block(ControlFlowGraph& cfg) {
  for (auto* b : cfg.blocks()) {
    auto first = b->get_first_insn();
    if (first != b->end() &&
        first->insn->opcode() == IOPCODE_MOVE_RESULT_PSEUDO_OBJECT) {
      return b;
    }
  }
  return nullptr;
}

// Counts every instruction of `b`, internal ones such as move-result-pseudo
// included, unlike `Block::num_opcodes`.
size_t count_insns(cfg::Block* b) {
  return std::count_if(b->begin(), b->end(), [](const MethodItemEntry& mie) {
    return mie.type == MFLOW_OPCODE;
  });
}

size_t count_source_blocks(ControlFlowGraph& cfg) {
  size_t count = 0;
  for (auto* b : cfg.blocks()) {
    source_blocks::foreach_source_block(b, [&](auto*) { ++count; });
  }
  return count;
}

} // namespace

// The `instance-of` block does not take the read's try region, so linearizing
// ends the region after the leading move-result-pseudo, and the rebuilt CFG
// makes the move-result a block of its own. That block runs exactly when the
// rest does, so it carries a copy of the rest's source block, unknown
// interactions included, and a second round trip adds no further copy.
TEST_F(ControlFlowTest, move_result_cut_off_by_try_end_keeps_source_block) {
  auto code = build_untried_instance_of_after_move_result(
      R"((.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) ()))");
  {
    auto& cfg = code->cfg();
    auto* b = move_result_block(cfg);
    ASSERT_NE(b, nullptr);
    EXPECT_EQ(cfg.get_succ_edge_of_type(b, cfg::EDGE_THROW), nullptr);
    EXPECT_NE(source_blocks::get_first_source_block(b), nullptr);
  }

  code->clear_cfg();
  code->build_cfg();
  auto& cfg = code->cfg();
  auto* b = move_result_block(cfg);
  ASSERT_NE(b, nullptr);
  // The cut happened: the move-result is the block's only instruction.
  EXPECT_EQ(count_insns(b), 1u);
  auto* copied = source_blocks::get_first_source_block(b);
  ASSERT_NE(copied, nullptr);
  EXPECT_EQ(copied->id, SourceBlock::kSyntheticId);
  ASSERT_EQ(copied->vals_size, 2u);
  EXPECT_EQ(copied->get_val(0), std::optional<float>(3.0f));
  EXPECT_EQ(copied->get_appear100(0), std::optional<float>(0.5f));
  EXPECT_EQ(copied->get_val(1), std::nullopt);
  ASSERT_EQ(b->succs().size(), 1u);
  auto* rest = b->goes_to();
  ASSERT_NE(rest, nullptr);
  EXPECT_EQ(rest->preds().size(), 1u);
  auto* original = source_blocks::get_first_source_block(rest);
  ASSERT_NE(original, nullptr);
  EXPECT_EQ(original->id, 1u);
  for (auto* block : cfg.blocks()) {
    if (count_insns(block) != 0) {
      EXPECT_TRUE(source_blocks::has_source_blocks(block)) << SHOW(cfg);
    }
  }

  auto count = count_source_blocks(cfg);
  code->clear_cfg();
  auto once = assembler::to_string(code.get());
  code->build_cfg();
  EXPECT_EQ(count_source_blocks(code->cfg()), count);
  code->clear_cfg();
  EXPECT_EQ(assembler::to_string(code.get()), once);
}

// Without a source block after the move-result, the cut-off block gets none:
// nothing is made up.
TEST_F(ControlFlowTest, move_result_cut_off_by_try_end_without_source_block) {
  auto code = build_untried_instance_of_after_move_result("");
  code->clear_cfg();
  code->build_cfg();
  auto* b = move_result_block(code->cfg());
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(count_insns(b), 1u);
  EXPECT_EQ(source_blocks::get_first_source_block(b), nullptr);
}

// Code that cannot throw between the move-result and the source block runs
// exactly when the source block's code does, so the copy is still taken.
TEST_F(ControlFlowTest,
       move_result_cut_off_by_try_end_source_block_after_non_throwing_code) {
  auto code = build_untried_instance_of_after_move_result(
      R"((const v4 7)
         (.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) (2.0 0.25)))");
  code->clear_cfg();
  code->build_cfg();
  auto* b = move_result_block(code->cfg());
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(count_insns(b), 1u);
  auto* copied = source_blocks::get_first_source_block(b);
  ASSERT_NE(copied, nullptr);
  EXPECT_EQ(copied->id, SourceBlock::kSyntheticId);
  EXPECT_EQ(copied->get_val(0), std::optional<float>(3.0f));
  EXPECT_EQ(copied->get_val(1), std::optional<float>(2.0f));
  EXPECT_EQ(copied->get_appear100(1), std::optional<float>(0.25f));
}

// With `disable_violation_fixes`, the cut-off block keeps no source block, as
// before.
TEST_F(ControlFlowTest, move_result_cut_off_by_try_end_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto code = build_untried_instance_of_after_move_result(
      R"((.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) (2.0 0.5)))");
  code->clear_cfg();
  code->build_cfg();
  auto* b = move_result_block(code->cfg());
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(count_insns(b), 1u);
  EXPECT_EQ(source_blocks::get_first_source_block(b), nullptr);
}

namespace {

// Puts the `instance-of` block that
// `build_untried_instance_of_after_move_result` makes into a try region of its
// own, with a catch type that differs from the field read's: the `instance-of`
// ends its block and gets a catch edge. With `read_in_try` false, the field
// read loses its catch edge, so linearizing starts a try region after the
// move-result instead of switching regions.
void give_instance_of_its_own_try_region(ControlFlowGraph& cfg,
                                         bool read_in_try) {
  auto ii = cfg::InstructionIterable(cfg);
  auto it = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == OPCODE_INSTANCE_OF;
  });
  always_assert(!it.is_end());
  auto* b = it.block();
  cfg.split_block(it);
  cfg::Block* handler = nullptr;
  for (auto* block : cfg.blocks()) {
    if (block->is_catch()) {
      handler = block;
    }
  }
  always_assert(handler != nullptr);
  cfg.add_edge(b, handler, DexType::make_type("Ljava/lang/RuntimeException;"),
               0);
  if (!read_in_try) {
    auto* read = b->preds().front()->src();
    cfg.delete_succ_edge_if(
        read, [](const cfg::Edge* e) { return e->type() == cfg::EDGE_THROW; });
  }
}

void expect_cut_off_move_result_has_copy(ControlFlowGraph& cfg) {
  auto* b = move_result_block(cfg);
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(count_insns(b), 1u);
  EXPECT_EQ(cfg.get_succ_edge_of_type(b, cfg::EDGE_THROW), nullptr);
  auto* copied = source_blocks::get_first_source_block(b);
  ASSERT_NE(copied, nullptr) << SHOW(cfg);
  EXPECT_EQ(copied->id, SourceBlock::kSyntheticId);
  EXPECT_EQ(copied->get_val(0), std::optional<float>(3.0f));
  EXPECT_EQ(copied->get_val(1), std::optional<float>(2.0f));
  auto* rest = b->goes_to();
  ASSERT_NE(rest, nullptr);
  EXPECT_NE(cfg.get_succ_edge_of_type(rest, cfg::EDGE_THROW), nullptr);
  auto* original = source_blocks::get_first_source_block(rest);
  ASSERT_NE(original, nullptr);
  EXPECT_EQ(original->id, 1u);
}

} // namespace

// The read and the `instance-of` are in different try regions: linearizing
// puts both the `TRY_END` and the `TRY_START` after the move-result, and the
// copy goes before both.
TEST_F(ControlFlowTest, move_result_cut_off_between_try_regions) {
  auto code = build_untried_instance_of_after_move_result(
      R"((.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) (2.0 0.5)))");
  give_instance_of_its_own_try_region(code->cfg(), /* read_in_try */ true);
  code->clear_cfg();
  code->build_cfg();
  expect_cut_off_move_result_has_copy(code->cfg());
}

// The read is in no try region and the `instance-of` is: linearizing puts only
// a `TRY_START` after the move-result. The read does not end its block then,
// so the rebuilt CFG keeps the move-result in the read's block, and no copy is
// made.
TEST_F(ControlFlowTest, move_result_before_try_start_stays_with_read) {
  auto code = build_untried_instance_of_after_move_result(
      R"((.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) (2.0 0.5)))");
  give_instance_of_its_own_try_region(code->cfg(), /* read_in_try */ false);
  code->clear_cfg();
  code->build_cfg();
  auto& cfg = code->cfg();
  EXPECT_EQ(move_result_block(cfg), nullptr) << SHOW(cfg);
  auto ii = cfg::InstructionIterable(cfg);
  auto read = std::find_if(ii.begin(), ii.end(), [](const auto& mie) {
    return mie.insn->opcode() == OPCODE_IGET_OBJECT;
  });
  ASSERT_FALSE(read.is_end());
  size_t source_blocks_in_read_block = 0;
  source_blocks::foreach_source_block(
      read.block(), [&](auto*) { ++source_blocks_in_read_block; });
  EXPECT_EQ(source_blocks_in_read_block, 1u) << SHOW(cfg);
  auto* rest = read.block()->goes_to();
  ASSERT_NE(rest, nullptr);
  auto* original = source_blocks::get_first_source_block(rest);
  ASSERT_NE(original, nullptr);
  EXPECT_EQ(original->id, 1u);
}

// A source block that comes after an instruction that may throw counts only
// the runs that got past it, so the cut-off move-result does not take it.
TEST_F(ControlFlowTest,
       move_result_cut_off_by_try_end_throw_before_source_block) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:()Z" 0 (1.0 1.0) (1.0 1.0))
      (.try_start c0)
      (.src_block "LFoo;.bar:()Z" 5 (3.0 0.5) (2.0 0.5))
      (iget-object v0 "LFoo;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v1)
      (.try_end c0)
      (instance-of v1 "Ljava/lang/Object;")
      (move-result-pseudo v2)
      (.src_block "LFoo;.bar:()Z" 1 (3.0 0.5) (2.0 0.5))
      (return v2)

      (.catch (c0))
      (.src_block "LFoo;.bar:()Z" 9 (0.0 0.0) (0.0 0.0))
      (move-exception v3)
      (throw v3)
    )
  )");
  code->build_cfg();
  {
    // Building already cuts off the move-result; merge it back, as a pass that
    // joins the two blocks would.
    auto& cfg = code->cfg();
    auto* b = move_result_block(cfg);
    ASSERT_NE(b, nullptr);
    ASSERT_EQ(count_insns(b), 1u);
    cfg.merge_blocks(b, b->goes_to());
    ASSERT_GT(count_insns(move_result_block(cfg)), 1u);
  }
  code->clear_cfg();
  code->build_cfg();
  auto* b = move_result_block(code->cfg());
  ASSERT_NE(b, nullptr);
  EXPECT_EQ(count_insns(b), 1u);
  EXPECT_EQ(source_blocks::get_first_source_block(b), nullptr);
}
