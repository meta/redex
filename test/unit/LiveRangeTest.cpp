/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "CheckCast.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "LiveRange.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "ScopedCFG.h"
#include "TypeUtil.h"

class LiveRangeTest : public RedexTest {};

TEST_F(LiveRangeTest, LiveRangeSingleBlock) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (check-cast v0 "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (return-void)
    )
  )");
  code->set_registers_size(1);

  live_range::renumber_registers(code.get(), /* width_aware */ true);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v1)
     (check-cast v1 "Ljava/lang/Object;")
     (move-result-pseudo-object v2)
     (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
  EXPECT_EQ(code->get_registers_size(), 3);
}

TEST_F(LiveRangeTest, CheckCastResultReconvergesAfterCatch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 0)

      (.try_start a)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v1)
      (.try_end a)
      (goto :join)

      (.catch (a))
      (goto :join)

      (:join)
      (return-object v1)
    )
  )");
  code->build_cfg();
  live_range::renumber_registers(code.get(), /* width_aware */ true);

  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(code->cfg()), 1);
  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(code->cfg()), 0);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 0)

      (.try_start a)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v2)
      (move-object v1 v2)
      (.try_end a)

      (.catch (a))
      (return-object v1)
    )
  )");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

TEST_F(LiveRangeTest,
       CheckCastResultLiveInOneOfMultipleCatchesWithPrecomputedExit) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 0)

      (.try_start a)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v1)
      (.try_end a)
      (goto :join)

      (.catch (a b) "LFoo;")
      (return-object v0)

      (.catch (b) "LBar;")
      (goto :join)

      (:join)
      (return-object v1)
    )
  )");
  code->build_cfg();
  live_range::renumber_registers(code.get(), /* width_aware */ true);
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  ASSERT_NE(cfg.exit_block(), nullptr);
  ASSERT_GE(cfg.exit_block()->preds().size(), 2);
  for (auto* edge : cfg.exit_block()->preds()) {
    EXPECT_EQ(edge->type(), cfg::EDGE_GHOST);
  }

  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(cfg), 1);
  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(cfg), 0);
}

TEST_F(LiveRangeTest, CheckCastResultAlreadyUsesSourceRegister) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)

      (.try_start a)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v0)
      (.try_end a)
      (goto :join)

      (.catch (a))
      (goto :join)

      (:join)
      (return-object v0)
    )
  )");
  code->build_cfg();
  live_range::renumber_registers(code.get(), /* width_aware */ true);

  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(code->cfg()), 0);
}

TEST_F(LiveRangeTest, CheckCastResultNotLiveInCatch) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)

      (.try_start a)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v1)
      (return-object v1)
      (.try_end a)

      (.catch (a))
      (return-object v0)
    )
  )");
  code->build_cfg();
  live_range::renumber_registers(code.get(), /* width_aware */ true);

  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(code->cfg()), 0);
}

TEST_F(LiveRangeTest, CheckCastWithoutThrowEdge) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (check-cast v0 "LX;")
      (move-result-pseudo-object v1)
      (return-object v1)
    )
  )");
  code->build_cfg();
  live_range::renumber_registers(code.get(), /* width_aware */ true);

  EXPECT_EQ(regalloc::split_check_cast_result_live_ranges(code->cfg()), 0);
}

TEST_F(LiveRangeTest, LiveRange) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (check-cast v0 "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (if-eq v0 v0 :if-true-label)

     (const v0 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (check-cast v0 "Ljava/lang/Object;")
     (move-result-pseudo-object v0)

     (:if-true-label)
     (check-cast v0 "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (return-void)
    )
  )");

  live_range::renumber_registers(code.get(), /* width_aware */ true);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v1)
     (check-cast v1 "Ljava/lang/Object;")
     (move-result-pseudo-object v2)
     (if-eq v2 v2 :if-true-label)

     (const v3 0)
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v4)
     (check-cast v4 "Ljava/lang/Object;")
     (move-result-pseudo-object v2)

     (:if-true-label)
     (check-cast v2 "Ljava/lang/Object;")
     (move-result-pseudo-object v5)
     (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
  EXPECT_EQ(code->get_registers_size(), 6);
}

TEST_F(LiveRangeTest, WidthAwareLiveRange) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (const-wide v0 0)
     (sput-wide v0 "LFoo;.bar:I")
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (check-cast v0 "Ljava/lang/Object;")
     (move-result-pseudo-object v0)
     (return-void)
    )
  )");

  live_range::renumber_registers(code.get(), /* width_aware */ true);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (const-wide v1 0)
     (sput-wide v1 "LFoo;.bar:I")
     (new-instance "Ljava/lang/Object;")
     (move-result-pseudo-object v3) ; skip v2 since we have a wide value in v1
     (check-cast v3 "Ljava/lang/Object;")
     (move-result-pseudo-object v4)
     (return-void)
    )
  )");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
  EXPECT_EQ(code->get_registers_size(), 5);
}

TEST_F(LiveRangeTest, testDefUseChainSingleDefinition) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 1)
      (if-eq v1 v1 :if-true)
      (return v0)
      (:if-true)
      (return v0)
    )
  )");

  using namespace live_range;

  cfg::ScopedCFG cfg(code.get());
  auto du_chains = Chains(*cfg).get_def_use_chains();

  EXPECT_EQ(du_chains.size(), 2);

  auto it = InstructionIterable(*cfg).begin();
  auto next_insn = [&it]() { return (*it++).insn; };

  IRInstruction* const_v0 = next_insn();
  IRInstruction* const_v1 = next_insn();
  IRInstruction* if_eq = next_insn();
  IRInstruction* first_return = next_insn();
  IRInstruction* second_return = next_insn();

  ASSERT_TRUE(du_chains.count(const_v0));
  ASSERT_TRUE(du_chains.count(const_v1));

  EXPECT_THAT(unordered_unsafe_unwrap(du_chains[const_v0]),
              ::testing::UnorderedElementsAre(Use{first_return, 0},
                                              Use{second_return, 0}));
  EXPECT_THAT(unordered_unsafe_unwrap(du_chains[const_v1]),
              ::testing::UnorderedElementsAre(Use{if_eq, 0}, Use{if_eq, 1}));
}

TEST_F(LiveRangeTest, testDefUseChainMultiDefinition) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eq v0 v0 :if-true)
      (const v1 1)
      (goto :end)
      (:if-true)
      (const v1 2)
      (:end)
      (move v2 v1)
      (return-void)
    )
  )");

  using namespace live_range;

  cfg::ScopedCFG cfg(code.get());
  auto du_chains = Chains(*cfg).get_def_use_chains();

  auto it = InstructionIterable(*cfg).begin();
  auto next_insn = [&it]() { return (*it++).insn; };

  IRInstruction* const_v0 = next_insn();
  EXPECT_EQ(const_v0->opcode(), OPCODE_CONST);
  next_insn(); // discard if-eq
  IRInstruction* const_v1_1 = next_insn();
  EXPECT_EQ(const_v1_1->opcode(), OPCODE_CONST);

  IRInstruction* const_v1_2 = next_insn();
  EXPECT_EQ(const_v1_2->opcode(), OPCODE_CONST);

  IRInstruction* move = next_insn();
  EXPECT_EQ(move->opcode(), OPCODE_MOVE);

  ASSERT_TRUE(du_chains.count(const_v1_1));
  ASSERT_TRUE(du_chains.count(const_v1_2));

  EXPECT_THAT(unordered_unsafe_unwrap(du_chains[const_v1_1]),
              ::testing::UnorderedElementsAre(Use{move, 0}));
  EXPECT_THAT(unordered_unsafe_unwrap(du_chains[const_v1_2]),
              ::testing::UnorderedElementsAre(Use{move, 0}));
}

TEST_F(LiveRangeTest, ReceiverTypeDemands) {
  ClassCreator foo(DexType::make_type("LFoo;"));
  foo.set_super(type::java_lang_Object());
  foo.create();
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.baz:()V"
      (
        (load-param-object v0)
        (move-object v1 v0)
        (invoke-virtual (v1) "LFoo;.bar:()V")
        (monitor-enter v0)
        (monitor-exit v0)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  auto demands = live_range::get_receiver_type_demands(method);
  ASSERT_TRUE(demands);
  EXPECT_EQ(demands->size(), 2);
  EXPECT_EQ(live_range::reduce_type_demands(*demands),
            DexType::get_type("LFoo;"));

  auto* unknown = assembler::method_from_string(R"(
    (method (public) "LFoo;.qux:()V"
      (
        (load-param-object v0)
        (const v1 1)
        (new-array v1 "[Ljava/lang/Object;")
        (move-result-pseudo-object v2)
        (const v3 0)
        (aput-object v0 v2 v3)
        (return-void)
      )
    )
  )");
  unknown->get_code()->build_cfg();
  EXPECT_FALSE(live_range::get_receiver_type_demands(unknown));
}

TEST_F(LiveRangeTest, TypeDemandOfInvokes) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-super (v0 v1) "LBase;.take:(LArg;)V")
      (invoke-polymorphic (v1 v0) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "(LArg;)V")
      (return-void)
    )
  )");
  cfg::ScopedCFG cfg(code.get());
  auto it = InstructionIterable(*cfg).begin();
  std::advance(it, 2);
  auto* invoke_super = (*it++).insn;
  auto* invoke_polymorphic = (*it++).insn;

  using live_range::get_type_demand;
  EXPECT_EQ(get_type_demand(nullptr, {invoke_super, 0}),
            DexType::get_type("LBase;"));
  EXPECT_EQ(get_type_demand(nullptr, {invoke_super, 1}),
            DexType::get_type("LArg;"));
  // The handle must be a MethodHandle, and the call site's prototype decides
  // what the arguments must be.
  EXPECT_EQ(get_type_demand(nullptr, {invoke_polymorphic, 0}),
            DexType::get_type("Ljava/lang/invoke/MethodHandle;"));
  EXPECT_EQ(get_type_demand(nullptr, {invoke_polymorphic, 1}),
            DexType::get_type("LArg;"));

  auto* call_site = redex::make_callsite("run", "(LArg;)V");
  IRInstruction invoke_custom(OPCODE_INVOKE_CUSTOM);
  invoke_custom.set_callsite(call_site)->set_srcs_size(1)->set_src(0, 0);
  EXPECT_EQ(get_type_demand(nullptr, {&invoke_custom, 0}),
            DexType::get_type("LArg;"));
}

TEST_F(LiveRangeTest, ReceiverTypeDemandsIgnoreUnreachableCode) {
  ClassCreator bar(DexType::make_type("LBar;"));
  bar.set_super(type::java_lang_Object());
  bar.create();
  auto* method = assembler::method_from_string(R"(
    (method (public) "LBar;.baz:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  auto* unreachable = cfg.create_block();
  unreachable->push_back(
      (new IRInstruction(OPCODE_MONITOR_ENTER))->set_src(0, 0));
  unreachable->push_back(new IRInstruction(OPCODE_RETURN_VOID));
  auto demands = live_range::get_receiver_type_demands(method);
  ASSERT_TRUE(demands);
  EXPECT_TRUE(demands->empty());
}

TEST_F(LiveRangeTest, SingleDef) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 1)
      (if-eqz v0 :other)
      (const v2 2)
      (goto :join)
      (:other)
      (const v2 3)
      (:join)
      (add-int v3 v1 v2)
      (return v3)
    )
  )");
  code->build_cfg();
  const auto& cfg = code->cfg();
  live_range::LazyMoveAwareChains move_aware_chains(cfg);
  IRInstruction* const_one = nullptr;
  IRInstruction* add = nullptr;
  for (const auto& mie : cfg::ConstInstructionIterable(cfg)) {
    if (mie.insn->opcode() == OPCODE_CONST && mie.insn->get_literal() == 1) {
      const_one = mie.insn;
    } else if (mie.insn->opcode() == OPCODE_ADD_INT) {
      add = mie.insn;
    }
  }
  ASSERT_NE(add, nullptr);
  EXPECT_EQ(
      live_range::get_single_def(*move_aware_chains.use_def_chains, add, 0),
      const_one);
  // `v2` is defined on both paths into the join.
  EXPECT_EQ(
      live_range::get_single_def(*move_aware_chains.use_def_chains, add, 1),
      nullptr);
}

namespace {

// Runs `reaches_merge` on the value the `def_index`-th instruction of `body`
// defines, and returns whether it found a merge and the steps it counted.
std::pair<bool, size_t> reaches_merge_in(const std::string& body,
                                         size_t def_index,
                                         size_t element_depth) {
  auto code = assembler::ircode_from_string(body);
  code->build_cfg();
  auto& cfg = code->cfg();
  IRInstruction* def = nullptr;
  size_t index = 0;
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    if (index++ == def_index) {
      def = mie.insn;
      break;
    }
  }
  always_assert(def != nullptr);
  live_range::MoveAwareChains chains(cfg);
  size_t steps = 0;
  bool merges = chains.reaches_merge(def, element_depth, &steps);
  code->clear_cfg();
  return {merges, steps};
}

} // namespace

// v0 is an array of arrays; each of 256 elements read from it goes to its own
// use. No merge, and the steps grow with the reads, not with their square.
TEST_F(LiveRangeTest, ReachesMergeFanOutOfElements) {
  constexpr size_t kReads = 256;
  std::string body = "((load-param-object v0)";
  for (size_t i = 0; i < kReads; ++i) {
    body += " (const v1 " + std::to_string(i) +
            ") (aget-object v0 v1) (move-result-pseudo-object v2)"
            " (invoke-static (v2) \"LFoo;.consumeRow:([LI;)V\")";
  }
  body += " (return-void))";
  auto [merges, steps] = reaches_merge_in(body, 0, 1);
  EXPECT_FALSE(merges);
  EXPECT_LE(steps, 8 * kReads);
}

// Many definitions of an unrelated register reach many uses; the steps for
// the one array value stay linear.
TEST_F(LiveRangeTest, ReachesMergeWithManyUnrelatedDefinitions) {
  constexpr size_t kArms = 128;
  std::string body = "((load-param-object v0) (load-param v5)";
  for (size_t i = 0; i < kArms; ++i) {
    body += " (const v6 " + std::to_string(i) + ") (if-eqz v5 :join)";
  }
  body += " (:join)";
  for (size_t i = 0; i < kArms; ++i) {
    body += " (invoke-static (v6) \"LFoo;.consumeInt:(I)V\")";
  }
  body += " (invoke-static (v0) \"LFoo;.consumeArray:([LI;)V\") (return-void))";
  auto [merges, steps] = reaches_merge_in(body, 0, 0);
  EXPECT_FALSE(merges);
  EXPECT_LE(steps, 8 * kArms);
}

// The two definitions of v0 reach one use.
TEST_F(LiveRangeTest, ReachesMergeFindsMerge) {
  auto [merges, steps] = reaches_merge_in(R"(
    (
      (load-param-object v0)
      (load-param v5)
      (if-eqz v5 :join)
      (sget-object "LFoo;.f:[LI;")
      (move-result-pseudo-object v0)
      (:join)
      (invoke-static (v0) "LFoo;.consumeArray:([LI;)V")
      (return-void)
    )
  )",
                                          0, 0);
  EXPECT_TRUE(merges);
}

// One array and 128 null constants reach each of 128 uses. A null constant
// merges to the array's own type, and the steps stay linear: each set of
// definitions is classified once.
TEST_F(LiveRangeTest, ReachesMergeWithManyNulls) {
  constexpr size_t kArms = 128;
  std::string body = "((load-param-object v0) (load-param v5)";
  for (size_t i = 0; i < kArms; ++i) {
    body += " (if-eqz v5 :join) (const v0 0)";
  }
  body += " (:join)";
  for (size_t i = 0; i < kArms; ++i) {
    body += " (invoke-static (v0) \"LFoo;.consumeArray:([LI;)V\")";
  }
  body += " (return-void))";
  auto [merges, steps] = reaches_merge_in(body, 0, 0);
  EXPECT_FALSE(merges);
  EXPECT_LE(steps, 8 * kArms);
}

// An element read from v0 meets another value at one use: a merge one level
// down, which depth 0 does not look at.
TEST_F(LiveRangeTest, ReachesMergeFindsMergeOfElement) {
  const std::string body = R"(
    (
      (load-param-object v0)
      (load-param-object v3)
      (load-param v5)
      (const v1 0)
      (aget-object v0 v1)
      (move-result-pseudo-object v2)
      (if-eqz v5 :join)
      (move-object v2 v3)
      (:join)
      (invoke-static (v2) "LFoo;.consumeRow:([LI;)V")
      (return-void)
    )
  )";
  EXPECT_FALSE(reaches_merge_in(body, 0, 0).first);
  EXPECT_TRUE(reaches_merge_in(body, 0, 1).first);
}

// Both definitions reaching the use are copies of v0: no merge.
TEST_F(LiveRangeTest, ReachesMergeSeesThroughMoves) {
  EXPECT_FALSE(reaches_merge_in(R"(
    (
      (load-param-object v0)
      (load-param v5)
      (move-object v1 v0)
      (if-eqz v5 :join)
      (move-object v1 v0)
      (:join)
      (invoke-static (v1) "LFoo;.consumeArray:([LI;)V")
      (return-void)
    )
  )",
                                0, 0)
                   .first);
}
