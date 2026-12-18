/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <memory>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "CppUtil.h"
#include "Debug.h"
#include "DexInstruction.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRList.h"
#include "IROpcode.h"
#include "RedexContext.h"
#include "RedexTest.h"

class IRListTest : public RedexTest {};

TEST_F(IRListTest, method_item_entry_equality) {
  std::string s_insns = R"(
    (
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)

      (.try_start foo)
      (const v0 0)
      (if-gtz v0 :tru)
      (throw v0)
      (.try_end foo)

      (.catch (foo))
      (const v1 3)
      (return v1)

      (:tru)
      (const v2 2)
      (return v2)

      (return v0)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);
  auto code_clone = assembler::ircode_from_string(s_insns);

  IRList::iterator code_it = code->begin();
  IRList::iterator clone_it = code_clone->begin();

  while (code_it != code->end() && clone_it != code_clone->end()) {
    EXPECT_TRUE(*code_it == *clone_it);

    code_it++;
    clone_it++;
  }

  always_assert(code_it == code->end() && clone_it == code_clone->end());
}

TEST_F(IRListTest, remove_prologue) {
  const auto* const s_insns = R"(
    (
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)
      (const v1 1)
      (return-void)
    )
  )";
  const auto* const expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (return-void)
    )
  )";

  auto code = assembler::ircode_from_string(s_insns);
  auto expected_code = assembler::ircode_from_string(expected_str);

  code->cleanup_debug();

  EXPECT_EQ(assembler::to_string(expected_code.get()),
            assembler::to_string(code.get()));
}

TEST_F(IRListTest, remove_when_register_not_used) {
  const auto* const s_insns = R"(
    (
      (load-param v0)
      (const v1 1)
      (.dbg DBG_END_LOCAL 3)
      (.dbg DBG_RESTART_LOCAL 6)
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);

  const auto* const expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (return-void)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);

  code->cleanup_debug();

  EXPECT_EQ(assembler::to_string(expected_code.get()),
            assembler::to_string(code.get()));
}

namespace {

struct Tally {
  uint32_t opcode_code_units{0};
  std::vector<const DexOpcodeData*> payloads;
};

Tally tally_opcodes(const IRCode& code) {
  Tally tally;
  for (const auto& mie : code) {
    if (mie.type != MFLOW_OPCODE) {
      continue;
    }
    tally.opcode_code_units += mie.insn->size();
    if (opcode::is_fill_array_data(mie.insn->opcode())) {
      tally.payloads.push_back(mie.insn->get_data());
    }
  }
  return tally;
}

uint32_t sum_payload_sizes(const Tally& tally) {
  uint32_t sum{0};
  for (const auto* payload : tally.payloads) {
    sum += payload->size();
  }
  return sum;
}

} // namespace

TEST_F(IRListTest, estimate_code_units_fill_array_data) {
  const auto* const s_insns = R"(
    (
      (const v0 3)
      (new-array v0 "[I")
      (move-result-pseudo-object v1)
      (fill-array-data v1 #4 (63 64 65))
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);

  auto tally = tally_opcodes(*code);
  ASSERT_EQ(tally.payloads.size(), 1);

  // 3 elements of 4 bytes = 6 code units of data, plus the 4 header code units
  // (ident, element_width, and the two size words) that DexOpcodeData::size()
  // already accounts for.
  EXPECT_EQ(tally.payloads.at(0)->size(), 10);
  EXPECT_EQ(code->estimate_code_units(),
            tally.opcode_code_units + sum_payload_sizes(tally));

  // Every in-pass caller goes through the CFG, which must agree.
  code->build_cfg();
  EXPECT_EQ(code->estimate_code_units(),
            tally.opcode_code_units + sum_payload_sizes(tally));
}

// The data words are `(bytes + 1) / 2`, so a payload whose elements do not fill
// a whole code unit rounds up.
TEST_F(IRListTest, estimate_code_units_fill_array_data_odd_byte_count) {
  const auto* const s_insns = R"(
    (
      (const v0 3)
      (new-array v0 "[B")
      (move-result-pseudo-object v1)
      (fill-array-data v1 #1 (1 2 3))
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);

  auto tally = tally_opcodes(*code);
  ASSERT_EQ(tally.payloads.size(), 1);

  // 3 elements of 1 byte round up to 2 code units of data, plus 4 header ones.
  EXPECT_EQ(tally.payloads.at(0)->size(), 6);
  EXPECT_EQ(code->estimate_code_units(),
            tally.opcode_code_units + sum_payload_sizes(tally));
}

// Each payload must be counted once and in full; a single-payload test cannot
// tell a per-payload contribution apart from a per-method one.
TEST_F(IRListTest, estimate_code_units_multiple_fill_array_data) {
  const auto* const s_insns = R"(
    (
      (const v0 3)
      (new-array v0 "[I")
      (move-result-pseudo-object v1)
      (fill-array-data v1 #4 (63 64 65))
      (const v2 5)
      (new-array v2 "[S")
      (move-result-pseudo-object v3)
      (fill-array-data v3 #2 (1 2 3 4 5))
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);

  auto tally = tally_opcodes(*code);
  ASSERT_EQ(tally.payloads.size(), 2);

  EXPECT_EQ(tally.payloads.at(0)->size(), 10); // 3 x 4 bytes -> 6 + 4
  EXPECT_EQ(tally.payloads.at(1)->size(), 9); // 5 x 2 bytes -> 5 + 4
  EXPECT_EQ(sum_payload_sizes(tally), 19);
  EXPECT_EQ(code->estimate_code_units(), tally.opcode_code_units + 19);

  code->build_cfg();
  EXPECT_EQ(code->estimate_code_units(), tally.opcode_code_units + 19);
}

TEST_F(IRListTest, keep_valid_regs) {
  const auto* const s_insns = R"(
    (
      (load-param v0)
      (.dbg DBG_START_LOCAL_EXTENDED 4 "will_not_be_removed" "Ljava/lang/Objects;" "sig")
      (const v1 1)
      (.dbg DBG_END_LOCAL 4)
      (return-void)
    )
  )";
  auto code = assembler::ircode_from_string(s_insns);

  const auto* const expected_str = R"(
    (
      (load-param v0)
      (.dbg DBG_START_LOCAL_EXTENDED 4 "will_not_be_removed" "Ljava/lang/Objects;" "sig")
      (const v1 1)
      (.dbg DBG_END_LOCAL 4)
      (return-void)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);

  code->cleanup_debug();

  EXPECT_EQ(assembler::to_string(expected_code.get()),
            assembler::to_string(code.get()));
}

TEST_F(IRListTest, reversed_instruction_iterable) {
  auto code = assembler::ircode_from_string(R"(
    (
      (.pos "LFoo;.m:()V" "Foo.java" 1)
      (load-param v0)
      (.dbg DBG_SET_PROLOGUE_END)
      (const v1 1)
      (return-void)
      (.pos "LFoo;.m:()V" "Foo.java" 2)
    )
  )");
  const std::vector<IROpcode> expected{OPCODE_RETURN_VOID, OPCODE_CONST,
                                       IOPCODE_LOAD_PARAM};

  std::vector<IROpcode> reversed;
  for (auto& mie : InstructionIterable(*code).reversed()) {
    reversed.push_back(mie.insn->opcode());
  }
  EXPECT_EQ(reversed, expected);

  std::vector<IROpcode> const_reversed;
  for (const auto& mie : InstructionIterable(std::as_const(*code)).reversed()) {
    const_reversed.push_back(mie.insn->opcode());
  }
  EXPECT_EQ(const_reversed, expected);

  IRList empty;
  EXPECT_TRUE(InstructionIterable(empty).reversed().empty());
}

namespace {

// A source block of `method` (a callee's copy or a caller's original).
std::unique_ptr<SourceBlock> make_source_block(const char* method,
                                               uint32_t id,
                                               float val) {
  return std::make_unique<SourceBlock>(
      DexString::make_string(method), id,
      std::vector<SourceBlock::Val>{SourceBlock::Val(val, 1)});
}

// The source blocks left after merging a source block with the one right
// after it, as (method, id, count).
std::vector<std::tuple<std::string, uint32_t, float>> merge_two(
    std::unique_ptr<SourceBlock> first,
    std::unique_ptr<SourceBlock> second,
    IRList::ConsecutiveStyle style) {
  IRList list;
  list.push_back(*new MethodItemEntry(std::move(first)));
  list.push_back(*new MethodItemEntry(std::move(second)));
  list.push_back(*new MethodItemEntry(new IRInstruction(OPCODE_RETURN_VOID)));
  list.chain_consecutive_source_blocks(style);
  std::vector<std::tuple<std::string, uint32_t, float>> result;
  for (auto& mie : list) {
    if (mie.type == MFLOW_SOURCE_BLOCK) {
      result.emplace_back(mie.src_block->src->str_copy(), mie.src_block->id,
                          mie.src_block->get_val(0).value_or(-1));
    }
  }
  list.insn_clear_and_dispose();
  return result;
}

} // namespace

// A synthetic copy merged with an original source block after it keeps the
// original's identity, its method and id: `kMax` keeps the max of the counts,
// and `kDrop` keeps the original whole.
TEST_F(IRListTest, merging_copy_with_original_keeps_original_identity) {
  using Style = IRList::ConsecutiveStyle;
  using Result = std::vector<std::tuple<std::string, uint32_t, float>>;
  constexpr auto kSynthetic = SourceBlock::kSyntheticId;
  constexpr const char* kCallee = "LCallee;.f:()V";
  constexpr const char* kCaller = "LCaller;.m:()V";
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.5f),
                      make_source_block(kCaller, 2, 0.25f), Style::kMax),
            (Result{{kCaller, 2, 0.5f}}));
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.5f),
                      make_source_block(kCaller, 2, 0.25f), Style::kDrop),
            (Result{{kCaller, 2, 0.25f}}));
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.25f),
                      make_source_block(kCaller, 2, 0.5f), Style::kMax),
            (Result{{kCaller, 2, 0.5f}}));
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.25f),
                      make_source_block(kCaller, 2, 0.5f), Style::kDrop),
            (Result{{kCaller, 2, 0.5f}}));
  // An original first keeps its identity, as before.
  EXPECT_EQ(merge_two(make_source_block(kCaller, 1, 0.5f),
                      make_source_block(kCaller, 2, 0.25f), Style::kMax),
            (Result{{kCaller, 1, 0.5f}}));
  EXPECT_EQ(merge_two(make_source_block(kCaller, 1, 0.5f),
                      make_source_block(kCallee, kSynthetic, 0.75f),
                      Style::kMax),
            (Result{{kCaller, 1, 0.75f}}));
}

// With `disable_violation_fixes`, the first source block keeps its identity
// even when it is a synthetic copy, as before: `kDrop` keeps it whole, and
// `kMax` keeps its identity with the max of the counts.
TEST_F(IRListTest, merging_copy_with_original_without_fixes_keeps_the_first) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  using Style = IRList::ConsecutiveStyle;
  using Result = std::vector<std::tuple<std::string, uint32_t, float>>;
  constexpr auto kSynthetic = SourceBlock::kSyntheticId;
  constexpr const char* kCallee = "LCallee;.f:()V";
  constexpr const char* kCaller = "LCaller;.m:()V";
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.25f),
                      make_source_block(kCaller, 2, 0.5f), Style::kMax),
            (Result{{kCallee, kSynthetic, 0.5f}}));
  EXPECT_EQ(merge_two(make_source_block(kCallee, kSynthetic, 0.25f),
                      make_source_block(kCaller, 2, 0.5f), Style::kDrop),
            (Result{{kCallee, kSynthetic, 0.25f}}));
}
