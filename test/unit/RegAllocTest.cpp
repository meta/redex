/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <cmath>
#include <functional>
#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <random>
#include <string>
#include <vector>

#include "DexAsm.h"
#include "DexInstruction.h"
#include "DexUtil.h"
#include "GraphColoring.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IRTypeChecker.h"
#include "InstructionLowering.h"
#include "Interference.h"
#include "LiveRange.h"
#include "Liveness.h"
#include "OpcodeList.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RegisterAllocation.h"
#include "RegisterType.h"
#include "Show.h"
#include "Transform.h"
#include "VirtualRegistersFile.h"
#include "ZeroLiveRanges.h"

using namespace regalloc;

struct RegAllocTest : public RedexTest {};

static DexMethod* make_reconverging_check_cast_method() {
  return assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;"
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
    )
  )");
}

static void expect_check_cast_result_split(IRCode* code) {
  code->clear_cfg();
  IRInstruction* pseudo_result = nullptr;
  IRInstruction* result_move = nullptr;
  IRInstruction* result_use = nullptr;
  bool saw_check_cast = false;
  for (const auto& mie : InstructionIterable(*code)) {
    auto* insn = mie.insn;
    if (insn->opcode() == OPCODE_CHECK_CAST) {
      saw_check_cast = true;
      continue;
    }
    if (!saw_check_cast) {
      continue;
    }
    if (pseudo_result == nullptr) {
      ASSERT_EQ(insn->opcode(), IOPCODE_MOVE_RESULT_PSEUDO_OBJECT);
      pseudo_result = insn;
      continue;
    }
    if (result_move == nullptr) {
      ASSERT_EQ(insn->opcode(), OPCODE_MOVE_OBJECT);
      result_move = insn;
      continue;
    }
    if (insn->opcode() == OPCODE_RETURN_OBJECT) {
      result_use = insn;
      break;
    }
  }
  ASSERT_NE(pseudo_result, nullptr);
  ASSERT_NE(result_move, nullptr);
  ASSERT_NE(result_use, nullptr);
  EXPECT_EQ(result_move->src(0), pseudo_result->dest());
  EXPECT_EQ(result_use->src(0), result_move->dest());
  EXPECT_NE(pseudo_result->dest(), result_move->dest());
}

static void expect_check_cast_result_split_survives_lowering(
    DexMethod* method) {
  auto* code = method->get_code();
  code->clear_cfg();
  instruction_lowering::lower(method);

  DexInstruction* check_cast = nullptr;
  DexInstruction* result_move = nullptr;
  for (const auto& mie : *code) {
    if (mie.type != MFLOW_DEX_OPCODE) {
      continue;
    }
    if (mie.dex_insn->opcode() == DOPCODE_CHECK_CAST) {
      check_cast = mie.dex_insn;
      continue;
    }
    if (check_cast != nullptr && dex_opcode::is_move(mie.dex_insn->opcode())) {
      result_move = mie.dex_insn;
      break;
    }
  }
  ASSERT_NE(check_cast, nullptr);
  ASSERT_NE(result_move, nullptr);
  EXPECT_EQ(result_move->src(0), check_cast->src(0));
  EXPECT_NE(result_move->dest(), check_cast->src(0));
}

/*
 * Check that we pick the most pessimistic move instruction (of the right type)
 * that can address arbitrarily large registers -- we will shrink it down later
 * as necessary when syncing the IRCode.
 */
TEST_F(RegAllocTest, MoveGen) {
  using namespace dex_asm;
  EXPECT_EQ(*gen_move(RegisterType::NORMAL, 1, 2),
            *dasm(OPCODE_MOVE, {1_v, 2_v}));
  EXPECT_EQ(*gen_move(RegisterType::ZERO, 1, 2),
            *dasm(OPCODE_MOVE, {1_v, 2_v}));
  EXPECT_EQ(*gen_move(RegisterType::OBJECT, 1, 2),
            *dasm(OPCODE_MOVE_OBJECT, {1_v, 2_v}));
  EXPECT_EQ(*gen_move(RegisterType::WIDE, 1, 2),
            *dasm(OPCODE_MOVE_WIDE, {1_v, 2_v}));
}

TEST_F(RegAllocTest, RegTypeDestWide) {
  // check for consistency...
  for (auto op : all_opcodes) {
    // We cannot create IRInstructions from these opcodes
    auto insn = std::make_unique<IRInstruction>(op);
    if (insn->has_dest()) {
      EXPECT_EQ(insn->dest_is_wide(),
                regalloc::dest_reg_type(insn.get()) == RegisterType::WIDE)
          << "mismatch for " << show(op);
    }
  }
}

/*
 * Check that we infer the correct register type for static and non-static
 * invoke instructions.
 */
TEST_F(RegAllocTest, RegTypeInvoke) {
  using namespace dex_asm;
  DexMethodRef* method = DexMethod::make_method("Lfoo;", "bar", "V", {"I"});

  auto* insn = dasm(OPCODE_INVOKE_DIRECT, method, {0_v, 1_v});
  EXPECT_EQ(regalloc::src_reg_type(insn, 0), RegisterType::OBJECT);
  EXPECT_EQ(regalloc::src_reg_type(insn, 1), RegisterType::NORMAL);

  auto* static_insn = dasm(OPCODE_INVOKE_STATIC, method, {0_v});
  EXPECT_EQ(regalloc::src_reg_type(static_insn, 0), RegisterType::NORMAL);
}

/*
 * A method handle call takes the handle and then the arguments of its call-site
 * prototype; a call through a call site takes only the arguments of its method
 * type.
 */
TEST_F(RegAllocTest, RegTypeDynamicInvokes) {
  IRInstruction polymorphic(OPCODE_INVOKE_POLYMORPHIC);
  polymorphic
      .set_signature_polymorphic(
          DexMethod::make_method("Ljava/lang/invoke/MethodHandle;.invokeExact:("
                                 "[Ljava/lang/Object;)Ljava/lang/Object;"),
          DexProto::make_proto("(J)V"))
      ->set_srcs(std::vector<reg_t>{0, 1});
  EXPECT_EQ(regalloc::src_reg_type(&polymorphic, 0), RegisterType::OBJECT);
  EXPECT_EQ(regalloc::src_reg_type(&polymorphic, 1), RegisterType::WIDE);
  // The wide argument is a register pair after denormalization, so its first
  // register must leave room for the second.
  EXPECT_EQ(interference::max_value_for_src(&polymorphic, 1,
                                            /* src_is_wide */ true),
            14u);

  IRInstruction custom(OPCODE_INVOKE_CUSTOM);
  custom.set_callsite(redex::make_callsite("run", "(JI)V"))
      ->set_srcs(std::vector<reg_t>{0, 1});
  EXPECT_EQ(regalloc::src_reg_type(&custom, 0), RegisterType::WIDE);
  EXPECT_EQ(regalloc::src_reg_type(&custom, 1), RegisterType::NORMAL);
  EXPECT_EQ(interference::max_value_for_src(&custom, 0, /* src_is_wide */ true),
            14u);
}

/*
 * A method handle call with more than five source registers must be encoded in
 * range form, so the allocator must give it consecutive registers.
 */
TEST_F(RegAllocTest, MethodHandleCallNeedsRange) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (const v1 1)
     (invoke-polymorphic (v0 v1 v1 v1 v1 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(IIIII)V")
     (return-void)
    )
  )");
  code->build_cfg();
  EXPECT_EQ(init_range_set(code->cfg()).size(), 1);
}

/*
 * After allocation, a method handle call in range form has consecutive
 * registers, even when it passes one value several times.
 */
TEST_F(RegAllocTest, MethodHandleCallRangeIsEncodableAfterAllocation) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;)V"
     (
      (load-param-object v0)
      (const v1 1)
      (invoke-polymorphic (v0 v1 v1 v1 v1 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(IIIII)V")
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  graph_coloring::allocate({}, method);
  size_t calls{0};
  for (auto& mie : cfg::InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_POLYMORPHIC) {
      ++calls;
      IRInstruction denormalized(*mie.insn);
      denormalized.denormalize_registers();
      EXPECT_TRUE(denormalized.has_contiguous_range_srcs_denormalized())
          << show(mie.insn);
    }
  }
  EXPECT_EQ(calls, 1);
}

TEST_F(RegAllocTest, VirtualRegistersFile) {
  VirtualRegistersFile vreg_file;
  auto to_string = [](const VirtualRegistersFile& vreg_file) {
    std::ostringstream ss;
    ss << vreg_file;
    return ss.str();
  };

  // check edge case where the register file is empty
  EXPECT_EQ(to_string(vreg_file), "");
  EXPECT_TRUE(vreg_file.is_free(0, 2));
  EXPECT_TRUE(vreg_file.is_free(1, 2));

  EXPECT_EQ(vreg_file.alloc(1), 0);
  EXPECT_EQ(vreg_file.alloc(2), 1);
  EXPECT_EQ(vreg_file.alloc(1), 3);
  // Current state (`!` means allocated):
  EXPECT_EQ(to_string(vreg_file), "!0 !1 !2 !3");

  // check that we take advantage of "holes" in the register file
  vreg_file.free(1, 2);
  EXPECT_EQ(to_string(vreg_file), "!0  1  2 !3");
  EXPECT_TRUE(vreg_file.is_free(1, 1));

  EXPECT_EQ(vreg_file.alloc(1), 1);
  EXPECT_EQ(to_string(vreg_file), "!0 !1  2 !3");
  EXPECT_FALSE(vreg_file.is_free(1, 2));

  // check that we correctly skip over the free register "hole" because it is
  // not large enough for the requested allocation size.
  EXPECT_EQ(vreg_file.alloc(2), 4);
  EXPECT_EQ(to_string(vreg_file), "!0 !1  2 !3 !4 !5");
  EXPECT_EQ(vreg_file.size(), 6);

  // check that we handle edge case correctly -- when some free space is at the
  // end of the file, but insufficient for the full width requested
  vreg_file.free(5, 1);
  EXPECT_EQ(to_string(vreg_file), "!0 !1  2 !3 !4  5");
  // half of the register pair is past the end of the frame, but it should not
  // matter
  EXPECT_TRUE(vreg_file.is_free(5, 2));
  EXPECT_EQ(vreg_file.alloc(2), 5);
  EXPECT_EQ(to_string(vreg_file), "!0 !1  2 !3 !4 !5 !6");
  EXPECT_EQ(vreg_file.size(), 7);

  // check the case where there is no free space at all at the end of the file

  // 7 is beyond the end of the current frame, but it should not matter
  EXPECT_TRUE(vreg_file.is_free(7, 2));
  vreg_file.alloc_at(7, 2);
  EXPECT_EQ(to_string(vreg_file), "!0 !1  2 !3 !4 !5 !6 !7 !8");
  EXPECT_EQ(vreg_file.size(), 9);
}

TEST_F(RegAllocTest, InterferenceWeights) {
  using namespace interference::impl;
  // Check that our div_ceil implementation is consistent with the more
  // obviously correct alternative of converting to a double before dividing
  auto fp_div_ceil = [](double x, double y) -> uint32_t { return ceil(x / y); };
  for (uint8_t width = 1; width < 2; ++width) {
    // This is the calculation for colorable_limit()
    EXPECT_EQ(div_ceil(max_unsigned_value(16) + 1, 2 * width - 1),
              fp_div_ceil(max_unsigned_value(16) + 1, 2 * width - 1));
  }

  // Check that our optimized edge_weight calculation is consistent with the
  // slower division-based method
  EXPECT_EQ(fp_div_ceil(1, 1), edge_weight_helper(1, 1));
  EXPECT_EQ(fp_div_ceil(1, 2), edge_weight_helper(2, 1));
  EXPECT_EQ(fp_div_ceil(2, 1), edge_weight_helper(1, 2));
  EXPECT_EQ(fp_div_ceil(2, 2), edge_weight_helper(2, 2));
}

TEST_F(RegAllocTest, BuildInterferenceGraph) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (const v2 0)
     (add-int v3 v0 v2)
     (return v3)
    )
)");
  code->set_registers_size(4);

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  // +---+
  // | 1 |
  // +---+
  //   |
  // +---+     +---+  +---+
  // | 0 | --- | 2 |  | 3 |
  // +---+     +---+  +---+
  EXPECT_EQ(ig.nodes().size(), 4);
  EXPECT_EQ(ig.get_node(0).max_vreg(), 255);
  EXPECT_THAT(ig.get_node(0).adjacent(), ::testing::UnorderedElementsAre(1, 2));
  EXPECT_EQ(ig.get_node(0).type(), RegisterType::NORMAL);
  EXPECT_EQ(ig.get_node(1).max_vreg(), 65535);
  EXPECT_EQ(ig.get_node(1).adjacent(), std::vector<reg_t>{0});
  EXPECT_EQ(ig.get_node(1).type(), RegisterType::NORMAL);
  EXPECT_EQ(ig.get_node(2).max_vreg(), 255);
  EXPECT_EQ(ig.get_node(2).adjacent(), std::vector<reg_t>{0});
  EXPECT_EQ(ig.get_node(2).type(), RegisterType::NORMAL);
  EXPECT_EQ(ig.get_node(2).spill_cost(), 2);
  EXPECT_EQ(ig.get_node(3).max_vreg(), 255);
  EXPECT_EQ(ig.get_node(3).adjacent(), std::vector<reg_t>{});
  EXPECT_EQ(ig.get_node(3).type(), RegisterType::NORMAL);
  EXPECT_EQ(ig.get_node(3).spill_cost(), 2);

  // Check that the adjacency matrix is consistent with the adjacency lists
  for (auto& pair : UnorderedIterable(ig.nodes())) {
    auto reg = pair.first;
    for (auto adj : pair.second.adjacent()) {
      EXPECT_TRUE(ig.is_adjacent(reg, adj));
      EXPECT_TRUE(ig.is_adjacent(adj, reg));
    }
  }
}

TEST_F(RegAllocTest, CheckCastResultReconvergesAfterCatch) {
  auto* method = make_reconverging_check_cast_method();
  method->get_code()->build_cfg();
  graph_coloring::Allocator::Config config;
  auto stats = graph_coloring::allocate(config, method);

  EXPECT_EQ(stats.split_check_cast_result_live_ranges_count, 1);
  expect_check_cast_result_split(method->get_code());
}

TEST_F(RegAllocTest, CheckCastSuccessCopySurvivesCoalescingAndLowering) {
  auto* method = make_reconverging_check_cast_method();
  method->get_code()->build_cfg();
  graph_coloring::Allocator::Config config;
  graph_coloring::allocate(config, method);

  expect_check_cast_result_split_survives_lowering(method);
}

/*
 * check-cast lowers to Dex format 21c: a single 8-bit register field that acts
 * as both src and dest. The IR src and the IR dest therefore denote the same
 * physical operand, and both must be bounded by v255 -- not v15, which would
 * pin the whole live range low once the two coalesce.
 */
TEST_F(RegAllocTest, CheckCastMaxVreg) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  EXPECT_EQ(ig.get_node(0).max_vreg(), 255);
  EXPECT_EQ(ig.get_node(1).max_vreg(), 255);

  // combine() takes the min of the two bounds, and coalesce() whitelists
  // check-cast, so this is the shape the merged live range actually gets.
  ig.combine(0, 1);
  EXPECT_EQ(ig.get_node(0).max_vreg(), 255);
}

TEST_F(RegAllocTest, CombineNonAdjacentNodes) {
  using namespace interference::impl;
  auto ig = GraphBuilder::create_empty();
  GraphBuilder::make_node(&ig, 0, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 1, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 2, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 3, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::add_edge(&ig, 0, 1);
  GraphBuilder::add_edge(&ig, 0, 2);
  GraphBuilder::add_edge(&ig, 2, 3);
  // +---+
  // | 1 |
  // +---+
  //   |
  // +---+     +---+    +---+
  // | 0 | --- | 2 | -- | 3 |
  // +---+     +---+    +---+
  EXPECT_EQ(ig.get_node(0).weight(), 2);
  EXPECT_EQ(ig.get_node(1).weight(), 1);
  EXPECT_EQ(ig.get_node(2).weight(), 2);
  EXPECT_EQ(ig.get_node(3).weight(), 1);
  ig.combine(1, 2);
  EXPECT_EQ(ig.get_node(0).weight(), 1);
  EXPECT_EQ(ig.get_node(1).weight(), 2);
  EXPECT_EQ(ig.get_node(3).weight(), 1);
  EXPECT_FALSE(ig.get_node(2).is_active());
}

TEST_F(RegAllocTest, CombineAdjacentNodes) {
  using namespace interference::impl;
  auto ig = GraphBuilder::create_empty();
  GraphBuilder::make_node(&ig, 0, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 1, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 2, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::make_node(&ig, 3, RegisterType::NORMAL, /* max_vreg */ 3);
  GraphBuilder::add_edge(&ig, 0, 1);
  GraphBuilder::add_edge(&ig, 0, 2);
  GraphBuilder::add_edge(&ig, 2, 3);
  // +---+
  // | 1 |
  // +---+
  //   |
  // +---+     +---+    +---+
  // | 0 | --- | 2 | -- | 3 |
  // +---+     +---+    +---+
  EXPECT_EQ(ig.get_node(0).weight(), 2);
  EXPECT_EQ(ig.get_node(1).weight(), 1);
  EXPECT_EQ(ig.get_node(2).weight(), 2);
  EXPECT_EQ(ig.get_node(3).weight(), 1);
  ig.combine(0, 2);
  EXPECT_EQ(ig.get_node(0).weight(), 2);
  EXPECT_EQ(ig.get_node(1).weight(), 1);
  EXPECT_EQ(ig.get_node(3).weight(), 1);
  EXPECT_FALSE(ig.get_node(2).is_active());
}

TEST_F(RegAllocTest, Coalesce) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (move v1 v0)
     (return v1)
    )
)");
  code->set_registers_size(2);

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  graph_coloring::Allocator allocator;
  allocator.coalesce(&ig, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     ; move opcode was coalesced
     (return v0)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, MoveWideCoalesce) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const-wide v0 0)
     (move-wide v1 v0)
     (return-wide v1)
    )
)");
  code->set_registers_size(2);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  EXPECT_TRUE(ig.is_coalesceable(0, 1));
  EXPECT_TRUE(ig.is_adjacent(0, 1));

  graph_coloring::Allocator allocator;
  allocator.coalesce(&ig, cfg);
  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const-wide v0 0)
     ; move-wide opcode was coalesced
     (return-wide v0)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, NoCoalesceWide) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const-wide v0 0)
     (move-wide v1 v0) ; This move can't be coalesced away due to the
                       ; long-to-double instruction below
     (long-to-double v1 v0)
     (return-wide v0)
    )
)");
  code->set_registers_size(2);
  auto original_code_s_expr = assembler::to_s_expr(code.get());

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  EXPECT_FALSE(ig.is_coalesceable(0, 1));
  EXPECT_TRUE(ig.is_adjacent(0, 1));

  graph_coloring::Allocator allocator;
  allocator.coalesce(&ig, cfg);
  code->clear_cfg();
  EXPECT_EQ(assembler::to_s_expr(code.get()), original_code_s_expr);
}

TEST_F(RegAllocTest, AdjacencyMatrixIsSymmetricAndKeepsNonCoalesceable) {
  interference::impl::AdjacencyMatrix matrix;
  EXPECT_FALSE(matrix.contains(3, 70));
  EXPECT_TRUE(matrix.is_coalesceable(3, 70));
  const bool first_add_was_new = matrix.add(3, 70, /* coalesceable */ true);
  EXPECT_TRUE(first_add_was_new);
  EXPECT_TRUE(matrix.contains(3, 70));
  EXPECT_TRUE(matrix.contains(70, 3));
  EXPECT_TRUE(matrix.is_coalesceable(70, 3));
  // A later non-coalesceable edge between the same registers makes the edge
  // non-coalesceable; a later coalesceable one does not undo that.
  const bool second_add_was_new = matrix.add(70, 3, /* coalesceable */ false);
  EXPECT_FALSE(second_add_was_new);
  EXPECT_FALSE(matrix.is_coalesceable(3, 70));
  const bool third_add_was_new = matrix.add(3, 70, /* coalesceable */ true);
  EXPECT_FALSE(third_add_was_new);
  EXPECT_FALSE(matrix.is_coalesceable(70, 3));
  // An edge first added as non-coalesceable stays so after a coalesceable add.
  const bool edge_first_was_new = matrix.add(9, 5, /* coalesceable */ false);
  EXPECT_TRUE(edge_first_was_new);
  EXPECT_FALSE(matrix.is_coalesceable(5, 9));
  const bool edge_second_was_new = matrix.add(5, 9, /* coalesceable */ true);
  EXPECT_FALSE(edge_second_was_new);
  EXPECT_FALSE(matrix.is_coalesceable(9, 5));
  EXPECT_FALSE(matrix.contains(3, 69));
  EXPECT_FALSE(matrix.contains(1000, 2000));
  EXPECT_TRUE(matrix.is_coalesceable(1000, 2000));
}

// The matrix agrees with a reference map from register pairs to whether any
// add of the edge was non-coalesceable, over random edges.
TEST_F(RegAllocTest, AdjacencyMatrixMatchesAMapOfPairs) {
  std::mt19937 rng(7);
  for (int rep = 0; rep < 200; ++rep) {
    interference::impl::AdjacencyMatrix matrix;
    UnorderedMap<uint64_t, bool> ref;
    auto key = [](reg_t u, reg_t v) {
      if (u > v) {
        std::swap(u, v);
      }
      return (uint64_t(u) << 32) | v;
    };
    reg_t maxr = 1 + rng() % 300;
    for (int i = 0; i < 2000; ++i) {
      reg_t u = rng() % maxr, v = rng() % maxr;
      if (u == v) {
        continue;
      }
      bool nc = rng() % 3 == 0;
      bool was_absent = ref.find(key(u, v)) == ref.end();
      const bool added = matrix.add(u, v, !nc);
      ASSERT_EQ(added, was_absent);
      ref[key(u, v)] = ref[key(u, v)] || nc;
    }
    for (reg_t u = 0; u < maxr + 5; ++u) {
      for (reg_t v = 0; v < maxr + 5; ++v) {
        if (u == v) {
          ASSERT_FALSE(matrix.contains(u, u));
          ASSERT_TRUE(matrix.is_coalesceable(u, u));
          continue;
        }
        auto it = ref.find(key(u, v));
        ASSERT_EQ(matrix.contains(u, v), it != ref.end());
        ASSERT_EQ(matrix.is_coalesceable(u, v), it == ref.end() || !it->second);
      }
    }
  }
}

// The graph lists each node's neighbors in the order their edges were first
// added, and adding an edge again, reversed and non-coalesceable, changes
// neither that order nor the weights, only whether the edge is coalesceable.
TEST_F(RegAllocTest, GraphKeepsNeighborOrderAndWeightsOnRepeatedEdges) {
  using namespace interference::impl;
  auto ig = GraphBuilder::create_empty();
  for (reg_t r = 0; r < 5; ++r) {
    GraphBuilder::make_node(&ig, r, RegisterType::NORMAL, /* max_vreg */ 15);
  }
  ig.add_edge(2, 4, /* can_coalesce */ true);
  ig.add_edge(2, 0, /* can_coalesce */ true);
  ig.add_edge(3, 2, /* can_coalesce */ true);
  // Each edge between two narrow nodes weighs 1.
  EXPECT_EQ(ig.get_node(2).weight(), 3u);
  EXPECT_EQ(ig.get_node(4).weight(), 1u);
  ig.add_edge(4, 2, /* can_coalesce */ false);
  EXPECT_EQ(ig.get_node(2).adjacent(), (std::vector<reg_t>{4, 0, 3}));
  EXPECT_EQ(ig.get_node(4).adjacent(), (std::vector<reg_t>{2}));
  EXPECT_EQ(ig.get_node(2).weight(), 3u);
  EXPECT_EQ(ig.get_node(4).weight(), 1u);
  EXPECT_TRUE(ig.is_adjacent(4, 2));
  EXPECT_FALSE(ig.is_coalesceable(2, 4));
  EXPECT_TRUE(ig.is_coalesceable(2, 0));
}

TEST_F(RegAllocTest, NoOverlapWideSrcs) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:()Z"
     (
      (const-wide v0 0)
      (const-wide v2 0)
      (cmp-long v1 v0 v2)
      (return v1)
     )
    )
)");
  method->get_code()->set_registers_size(4);
  method->get_code()->build_cfg();
  graph_coloring::Allocator::Config config;
  graph_coloring::allocate(config, method);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const-wide v3 0)
     (const-wide v1 0)
     ; dest register here must not overlap the high registers of the wide input values
     (cmp-long v0 v3 v1)
     (return v0)
    )
)");

  method->get_code()->clear_cfg();
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

static std::vector<reg_t> stack_to_vec(std::stack<reg_t> stack) {
  std::vector<reg_t> vec;
  while (!stack.empty()) {
    vec.push_back(stack.top());
    stack.pop();
  }
  return vec;
}

TEST_F(RegAllocTest, Simplify) {
  using namespace interference::impl;
  auto ig = GraphBuilder::create_empty();
  // allocate in a 3-register-wide frame
  GraphBuilder::make_node(&ig, 0, RegisterType::NORMAL, /* max_vreg */ 2);
  GraphBuilder::make_node(&ig, 1, RegisterType::WIDE, /* max_vreg */ 2);
  GraphBuilder::make_node(&ig, 2, RegisterType::NORMAL, /* max_vreg */ 2);
  GraphBuilder::add_edge(&ig, 0, 1);
  GraphBuilder::add_edge(&ig, 0, 2);

  EXPECT_EQ(ig.get_node(0).weight(), 3);
  EXPECT_EQ(ig.get_node(1).weight(), 1);
  EXPECT_EQ(ig.get_node(2).weight(), 1);
  EXPECT_EQ(ig.get_node(0).colorable_limit(), 3);
  EXPECT_EQ(ig.get_node(1).colorable_limit(), 1);
  EXPECT_EQ(ig.get_node(2).colorable_limit(), 3);
  EXPECT_FALSE(ig.get_node(0).definitely_colorable());
  EXPECT_FALSE(ig.get_node(1).definitely_colorable());
  EXPECT_TRUE(ig.get_node(2).definitely_colorable());
  // +-------+
  // |   1   |
  // +-------+
  //   |
  // +---+     +---+
  // | 0 | --- | 2 |
  // +---+     +---+
  //
  // At first, only node 2 is colorable. After removing it, node 0 has weight
  // 1, so it is colorable too. Only after node 0 is removed is node 1
  // colorable. We color in reverse order of removal -- 1 0 2. To see why it
  // is necessary, suppose we colored 0 before 1 and put it in the middle:
  //
  //   [ ][0][ ]
  //
  // Now we cannot color 1.
  //
  // If we colored 1 and 2 before 0, we could end up like so:
  //
  //   [1][1][2]
  //
  // now we cannot color 0.
  graph_coloring::Allocator allocator;
  std::stack<reg_t> select_stack;
  std::stack<reg_t> spilled_select_stack;
  allocator.simplify(&ig, &select_stack, &spilled_select_stack);
  auto selected = stack_to_vec(select_stack);
  EXPECT_EQ(selected, std::vector<reg_t>({1, 0, 2}));
}

TEST_F(RegAllocTest, FailedAllocationDoesNotIncreaseFrameSize) {
  using namespace interference::impl;
  auto ig = GraphBuilder::create_empty();
  GraphBuilder::make_node(&ig, 0, RegisterType::NORMAL, /* max_vreg */ 15);

  graph_coloring::RegisterTransform reg_transform;
  for (reg_t reg = 1; reg <= 16; ++reg) {
    GraphBuilder::make_node(&ig, reg, RegisterType::NORMAL, /* max_vreg */ 15);
    GraphBuilder::add_edge(&ig, 0, reg);
    reg_transform.map.emplace(reg, reg - 1);
  }
  reg_transform.size = 16;

  auto code = assembler::ircode_from_string(R"(
    (
     (return-void)
    )
  )");
  code->build_cfg();

  graph_coloring::SpillPlan spill_plan;
  std::stack<reg_t> select_stack;
  select_stack.push(0);
  graph_coloring::Allocator allocator;
  allocator.select(code->cfg(), ig, &select_stack, &reg_transform, &spill_plan);

  EXPECT_EQ(reg_transform.size, 16);
  EXPECT_EQ(spill_plan.global_spills, (UnorderedMap<reg_t, vreg_t>{{0, 16}}));
}

/*
 * The wide value in v17 finds no free 4-bit pair and is spilled at v16.
 * Counting that slot would grow the frame to 18 and push v0 into v17, past
 * the 4-bit limit of its `neg-int`, splitting it with a `move` that is never
 * coalesced away.
 */
TEST_F(RegAllocTest, FailedAllocationDoesNotSpillParam) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(I)V"
     (
      (load-param v0)
      (const v1 0)
      (neg-int v2 v0)
      (const v3 0)
      (const-wide v17 0)
      (const v4 0)
      (const v5 0)
      (const v6 0)
      (const v7 0)
      (const-wide v19 0)
      (const v8 0)
      (const v9 0)
      (const v10 0)
      (neg-long v17 v17)
      (const v11 0)
      (if-eq v1 v10 :end)
      (const v12 0)
      (if-eq v4 v9 :end)
      (const v13 0)
      (neg-long v17 v19)
      (neg-int v14 v5)
      (neg-int v5 v8)
      (if-eq v11 v5 :end)
      (neg-int v15 v2)
      (neg-long v19 v19)
      (if-eq v7 v6 :end)
      (if-eq v12 v3 :end)
      (neg-int v16 v13)
      (:end)
      (if-eqz v4 :ret)
      (if-eqz v1 :ret)
      (:ret)
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  graph_coloring::Allocator::Config config;
  auto stats = graph_coloring::allocate(config, method);

  EXPECT_EQ(stats.param_spill_moves, 0);
  EXPECT_EQ(stats.global_spill_moves, 1);
  EXPECT_EQ(code->cfg().get_registers_size(), 16);
}

TEST_F(RegAllocTest, SelectRange) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (load-param v2)
     (load-param v3)
     (load-param v4)
     (load-param v5)

     ; the invoke instruction references the param registers in order; make
     ; sure we map them 1:1 without any spills, and map v6 to the start of the
     ; frame (since the params must be at the end)
     (const v6 0)
     (invoke-static (v0 v1 v2 v3 v4 v5) "Lfoo;.baz:(IIIIII)V")

     (add-int v3 v0 v6)
     (return v3)
    )
)");
  code->set_registers_size(7);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set = init_range_set(cfg);
  EXPECT_EQ(range_set.size(), 1);
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  for (size_t i = 0; i < 6; ++i) {
    const auto& node = ig.get_node(i);
    EXPECT_TRUE(node.is_range() && node.is_param());
  }
  EXPECT_FALSE(ig.get_node(6).is_range());

  graph_coloring::SpillPlan spill_plan;
  graph_coloring::RegisterTransform reg_transform;
  graph_coloring::Allocator allocator;
  std::stack<reg_t> select_stack;
  std::stack<reg_t> spilled_select_stack;
  allocator.simplify(&ig, &select_stack, &spilled_select_stack);
  allocator.select(cfg, ig, &select_stack, &reg_transform, &spill_plan);
  // v3 is referenced by both range and non-range instructions. We should not
  // allocate it in select() but leave it to select_ranges()
  EXPECT_EQ(reg_transform.map, (transform::RegMap{{6, 0}}));
  allocator.select_ranges(cfg, ig, range_set, &reg_transform, &spill_plan);
  EXPECT_EQ(reg_transform.map,
            (transform::RegMap{
                {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 6}, {6, 0}}));
  EXPECT_EQ(reg_transform.size, 7);
  EXPECT_TRUE(spill_plan.empty());
}

TEST_F(RegAllocTest, SelectAliasedRange) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (invoke-static (v0 v0) "Lfoo;.baz:(II)V")
     (return-void)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  auto ii = InstructionIterable(cfg);
  auto invoke_it =
      std::find_if(ii.begin(), ii.end(), [](const MethodItemEntry& mie) {
        return mie.type == MFLOW_OPCODE &&
               mie.insn->opcode() == OPCODE_INVOKE_STATIC;
      });
  ASSERT_NE(invoke_it, ii.end());
  auto* invoke = invoke_it->insn;
  RangeSet range_set;
  range_set.emplace(invoke);
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  graph_coloring::SpillPlan spill_plan;
  graph_coloring::RegisterTransform reg_transform;
  graph_coloring::Allocator allocator;
  allocator.select_ranges(cfg, ig, range_set, &reg_transform, &spill_plan);

  EXPECT_EQ(spill_plan.range_spills.at(invoke), std::vector<size_t>{1});

  allocator.spill(ig, spill_plan, range_set, cfg);
  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (move v1 v0)
     (invoke-static (v0 v1) "Lfoo;.baz:(II)V")
     (return-void)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

/*
 * If two ranges use the same symregs in the same order, we should try and map
 * them to the same vregs.
 */
TEST_F(RegAllocTest, AlignRanges) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (const v1 1)
     (invoke-static (v0 v1) "Lfoo;.baz:(II)V")
     (invoke-static (v0 v1) "Lfoo;.baz:(II)V")
     (return-void)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  for (auto& mie : InstructionIterable(cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      range_set.emplace(mie.insn);
    }
  }
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  graph_coloring::SpillPlan spill_plan;
  graph_coloring::RegisterTransform reg_transform;
  graph_coloring::Allocator allocator;
  allocator.select_ranges(cfg, ig, range_set, &reg_transform, &spill_plan);

  EXPECT_EQ(reg_transform.map, (transform::RegMap{{0, 0}, {1, 1}}));
  EXPECT_EQ(reg_transform.size, 2);
  EXPECT_TRUE(spill_plan.range_spills.empty());
}

TEST_F(RegAllocTest, Spill) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v3)
     (iget v3 "LFoo;.a:I")
     (move-result-pseudo v0)
     (iget v3 "LFoo;.b:I")
     (move-result-pseudo v1)
     (add-int v2 v0 v1)
     (return v2)
    )
)");
  code->set_registers_size(4);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  SplitPlan split_plan;
  graph_coloring::SpillPlan spill_plan;
  spill_plan.global_spills = UnorderedMap<reg_t, vreg_t>{
      {0, 16},
      {1, 16},
      {2, 256},
  };
  graph_coloring::Allocator allocator;
  allocator.spill(ig, spill_plan, range_set, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param-object v3)
     (iget v3 "LFoo;.a:I")
     (move-result-pseudo v4)
     (move v0 v4)
     (iget v3 "LFoo;.b:I")
     (move-result-pseudo v5)
     (move v1 v5)

     (add-int v6 v0 v1) ; srcs not spilled -- add-int can address up to
                        ; 8-bit-sized operands
     (move v2 v6)

     (move v7 v2)
     (return v7)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, ParamSplitLoadBeforeThrowTerminator) {
  // Regression test for a RegAlloc crash exposed by aggressive method
  // splitting. When a spilled object param is used in multiple catch handlers
  // whose immediate dominator is a block ending in `throw`, the param load must
  // be inserted BEFORE the throw, not after it: appending after a terminator
  // trips the assert in ControlFlowGraph::insert ("Can't add instructions after
  // THROW"). The load before the throw still dominates the uses in the catch
  // handlers (registers are preserved across exception edges). The idom can
  // legitimately be a throw block because OPCODE_THROW is not may_throw (it is
  // covered by can_throw), so find_param_splits must place the load AT the
  // throw rather than past it.
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (load-param-object v1)
     (.try_start t)
     (throw v1)
     (.try_end t)
     (.catch (t2))
     (invoke-static (v0) "LFoo;.a:(Ljava/lang/Object;)V")
     (return-void)
     (.catch (t t2) "LMyExc;")
     (invoke-static (v0) "LFoo;.b:(Ljava/lang/Object;)V")
     (return-void)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  graph_coloring::Allocator allocator;

  // v0 is the object param shared by both catch handlers; mark it for
  // param-split spilling.
  UnorderedSet<reg_t> param_spills{0};

  // find_param_splits must place the load AT the throw (so the subsequent
  // insert_before lands before it), not past the block's end.
  auto load_locations = allocator.find_param_splits(param_spills, cfg);
  ASSERT_EQ(load_locations.size(), 1u);
  auto it = load_locations.find(0);
  ASSERT_NE(it, load_locations.end());
  EXPECT_EQ(it->second->insn->opcode(), OPCODE_THROW);

  // End-to-end: split_params must not crash (it previously aborted in
  // ControlFlowGraph::insert when appending after the throw terminator).
  allocator.split_params(ig, param_spills, cfg);
}

TEST_F(RegAllocTest, NoSpillSingleArgInvokes) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (neg-int v1 v0) ; neg-int's operands are limited to 4 bits
     (invoke-static (v0) "Lfoo;.baz:(I)V") ; this can always be converted to
                                           ; an invoke-range, so it should not
                                           ; get spilled
     (return-void)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  SplitPlan split_plan;
  graph_coloring::SpillPlan spill_plan;
  spill_plan.global_spills = UnorderedMap<reg_t, vreg_t>{
      {0, 16},
      {1, 0},
  };
  graph_coloring::Allocator allocator;
  allocator.spill(ig, spill_plan, range_set, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 0)
     (move v2 v0)
     (neg-int v1 v2)
     (invoke-static (v0) "Lfoo;.baz:(I)V")
     (return-void)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// The two tests below share a body whose only 8-bit-constrained operand is the
// check-cast's own register field: v1 is consumed by a move-object, which can
// always be encoded as move-object/16 and so never forces a spill of its own.
TEST_F(RegAllocTest, NoSpillCheckCastDestWithinEightBits) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v1)
     (move-object v2 v1)
     (return-object v2)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  graph_coloring::SpillPlan spill_plan;
  // v16 is encodable: check-cast's operand field is 8 bits, and the move that
  // materializes a differing dest widens to move-object/from16.
  spill_plan.global_spills = UnorderedMap<reg_t, vreg_t>{{1, 16}};
  graph_coloring::Allocator allocator;
  allocator.spill(ig, spill_plan, range_set, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v1)
     (move-object v2 v1)
     (return-object v2)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, SpillCheckCastDestBeyondEightBits) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v1)
     (move-object v2 v1)
     (return-object v2)
    )
)");
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  graph_coloring::SpillPlan spill_plan;
  // v256 does not fit check-cast's 8-bit operand field, so the dest has to be
  // spilled into a temp.
  spill_plan.global_spills = UnorderedMap<reg_t, vreg_t>{{1, 256}};
  graph_coloring::Allocator allocator;
  allocator.spill(ig, spill_plan, range_set, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param-object v0)
     (check-cast v0 "LFoo;")
     (move-result-pseudo-object v3)
     (move-object v1 v3)
     (move-object v2 v1)
     (return-object v2)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, ContainmentGraph) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (move v2 v0)
     (move v3 v1)
     (add-int v4 v2 v3)
     (return v4)
    )
)");

  code->set_registers_size(5);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);
  EXPECT_TRUE(ig.has_containment_edge(0, 1));
  EXPECT_TRUE(ig.has_containment_edge(1, 0));
  EXPECT_TRUE(ig.has_containment_edge(1, 2));
  EXPECT_TRUE(ig.has_containment_edge(2, 1));
  EXPECT_TRUE(ig.has_containment_edge(3, 2));

  EXPECT_FALSE(ig.has_containment_edge(4, 2));
  EXPECT_FALSE(ig.has_containment_edge(2, 4));
  EXPECT_FALSE(ig.has_containment_edge(4, 3));
  EXPECT_FALSE(ig.has_containment_edge(3, 4));

  EXPECT_FALSE(ig.has_containment_edge(0, 4));
  EXPECT_FALSE(ig.has_containment_edge(1, 4));
  EXPECT_FALSE(ig.has_containment_edge(4, 0));
  EXPECT_FALSE(ig.has_containment_edge(4, 1));

  graph_coloring::Allocator allocator;
  allocator.coalesce(&ig, cfg);

  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     ; move opcodes were coalesced
     (add-int v0 v0 v1)
     (return v0)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
  EXPECT_TRUE(ig.has_containment_edge(1, 0));
  EXPECT_TRUE(ig.has_containment_edge(0, 1));
}

TEST_F(RegAllocTest, FindSplit) {
  auto code = assembler::ircode_from_string(R"(
    (
     (sget "LFoo.a:I")
     (move-result-pseudo v0)
     (sget "LFoo.a:I")
     (move-result-pseudo v1)
     (sput v1 "LFoo.a:I")
     (sput v1 "LFoo.a:I")
     (return v0)
    )
)");
  code->set_registers_size(5);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  SplitCosts split_costs;
  SplitPlan split_plan;
  graph_coloring::SpillPlan spill_plan;
  spill_plan.global_spills = UnorderedMap<reg_t, vreg_t>{{1, 256}};
  graph_coloring::RegisterTransform reg_transform;
  reg_transform.map = transform::RegMap{{0, 0}};
  graph_coloring::Allocator allocator;
  calc_split_costs(fixpoint_iter, cfg, &split_costs);
  allocator.find_split(ig, split_costs, &reg_transform, &spill_plan,
                       &split_plan);
  EXPECT_EQ(split_plan.split_around.at(1), UnorderedSet<vreg_t>{0});
}

TEST_F(RegAllocTest, Split) {
  auto code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (const v1 1)
     (move v2 v1)
     (move v4 v1)
     (move v3 v0)
     (return v3)
    )
)");
  code->set_registers_size(5);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  SplitCosts split_costs;
  SplitPlan split_plan;
  graph_coloring::SpillPlan spill_plan;
  // split 0 around 1
  split_plan.split_around =
      UnorderedMap<vreg_t, UnorderedSet<vreg_t>>{{1, UnorderedSet<vreg_t>{0}}};
  graph_coloring::Allocator allocator;
  allocator.spill(ig, spill_plan, range_set, cfg);
  split(fixpoint_iter, split_plan, split_costs, ig, cfg);
  cfg.recompute_registers_size();
  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 1)
     (move v5 v0)

     (const v1 1)
     (move v2 v1)
     (move v4 v1)
     (move v0 v5)

     (move v3 v0)
     (return v3)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, ParamFirstUse) {
  auto code = assembler::ircode_from_string(R"(
    (
     (load-param v0)
     (load-param v1)
     (const v1 0)
     (const v2 0)
     (add-int v3 v0 v2)
     (return v3)
    )
)");
  code->set_registers_size(4);
  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();
  LivenessFixpointIterator fixpoint_iter(cfg);
  fixpoint_iter.run(LivenessDomain());

  RangeSet range_set;
  interference::Graph ig = interference::build_graph(
      fixpoint_iter, cfg, cfg.get_registers_size(), range_set);

  graph_coloring::SpillPlan spill_plan;
  spill_plan.param_spills = UnorderedSet<reg_t>{0, 1};
  graph_coloring::Allocator allocator;
  allocator.split_params(ig, spill_plan.param_spills, cfg);
  cfg.recompute_registers_size();
  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param v4)
     (load-param v5)

     ; Since v1 was getting overwritten in the original code, we insert a load
     ; immediately after the load-param instructions
     (move v1 v5)
     (const v1 0)
     (const v2 0)

     ; Since v0 did not get overwritten in the original code, we are able to
     ; insert the load before its first use
     (move v0 v4)
     (add-int v3 v0 v2)
     (return v3)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(RegAllocTest, NoOverwriteThis) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(I)LFoo;"
     (
      (load-param-object v0)
      (load-param v1)
      (if-eqz v1 :true-label)
      (sget-object "LFoo;.foo:LFoo;")
      (move-result-object v0)
      (:true-label)
      (return-object v0)
     )
    )
)");
  method->get_code()->set_registers_size(2);
  method->get_code()->build_cfg();
  graph_coloring::Allocator::Config config;
  config.no_overwrite_this = true;
  graph_coloring::allocate(config, method);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (load-param-object v1)
     (load-param v2)
     (move-object v0 v1)
     (if-eqz v2 :true-label)
     (sget-object "LFoo;.foo:LFoo;")
     (move-result-object v0)
     (:true-label)
     (return-object v0)
    )
)");
  method->get_code()->clear_cfg();
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// Allocates registers for `method`, checks that `IRTypeChecker` accepts the
// result, and returns the allocator's statistics.
static graph_coloring::Allocator::Stats allocate_and_type_check(
    DexMethod* method) {
  method->get_code()->build_cfg();
  auto stats = graph_coloring::allocate({}, method);
  IRTypeChecker checker(method);
  checker.run();
  EXPECT_TRUE(checker.good()) << checker.what();
  method->get_code()->clear_cfg();
  return stats;
}

// Splits the zero live ranges of `code` after width-aware renumbering and
// returns the number of ranges split.
static size_t renumber_and_split_zero_live_ranges(IRCode* code) {
  code->build_cfg();
  live_range::renumber_registers(code, /* width_aware */ true);
  auto split_count = regalloc::split_zero_live_ranges(code->cfg());
  code->clear_cfg();
  return split_count;
}

// A `const 0` stored as null and then copied with `move`, as a pass that
// hoists an instruction past a comparison of the zero copies it to keep it.
TEST_F(RegAllocTest, ZeroStoredAsNullThenCopiedWithMove) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (load-param-object v2)
      (const v0 0)
      (sput-object v0 "LFoo;.o:Ljava/lang/Object;")
      (move v4 v0)
      (const v0 1)
      (if-eq v4 v2 :t)
      (add-int v3 v0 v1)
      (return v3)
      (:t)
      (mul-int v3 v0 v1)
      (return v3)
    ))");
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 1);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param-object v1)
      (const v2 0)
      (const v7 0)
      (sput-object v7 "LFoo;.o:Ljava/lang/Object;")
      (move v3 v2)
      (const v4 1)
      (if-eq v3 v1 :t)
      (add-int v5 v4 v0)
      (return v5)
      (:t)
      (mul-int v6 v4 v0)
      (return v6)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// One `const 0` used as the int 0 and as null in one call, which every
// verifier accepts.
TEST_F(RegAllocTest, ZeroUsedAsIntAndNullInOneCall) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:()V"
      (
        (const v0 0)
        (invoke-static (v0 v0) "LFoo;.take:(ILjava/lang/Object;)V")
        (return-void)
      )
    ))");
  EXPECT_EQ(allocate_and_type_check(method).split_zero_live_ranges_count, 1u);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v1 0)
      (const v0 0)
      (invoke-static (v1 v0) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// One `const 0` used as the int 0 on one branch and as null on the other.
TEST_F(RegAllocTest, ZeroUsedAsIntAndNullOnBranches) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(I)V"
      (
        (load-param v1)
        (const v0 0)
        (if-eqz v1 :a)
        (invoke-static (v0) "LFoo;.takeInt:(I)V")
        (return-void)
        (:a)
        (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
        (return-void)
      )
    ))");
  allocate_and_type_check(method);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v2)
      (const v1 0)
      (const v0 0)
      (if-eqz v2 :a)
      (invoke-static (v1) "LFoo;.takeInt:(I)V")
      (return-void)
      (:a)
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// A `const 0` read as an int and then stored as null.
TEST_F(RegAllocTest, ZeroReadAsIntThenStoredAsNull) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(I)V"
      (
        (load-param v1)
        (const v0 0)
        (add-int v3 v0 v1)
        (sput-object v0 "LFoo;.o:Ljava/lang/Object;")
        (return-void)
      )
    ))");
  method->get_code()->build_cfg();
  graph_coloring::allocate({}, method);
  method->get_code()->clear_cfg();
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v2)
      (const v1 0)
      (const v0 0)
      (add-int v1 v1 v2)
      (sput-object v0 "LFoo;.o:Ljava/lang/Object;")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// A `const 0` read as an int on one path and joined with a reference at a
// null test on another, as merging two blocks that test them makes.
TEST_F(RegAllocTest, ZeroJoinedWithReferenceAtNullTest) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(II)V"
      (
        (load-param v2)
        (load-param v5)
        (if-eqz v5 :obj)
        (const v0 0)
        (add-int v1 v0 v2)
        (goto :test)
        (:obj)
        (sget-object "LFoo;.o:Ljava/lang/Object;")
        (move-result-pseudo-object v0)
        (:test)
        (if-eqz v0 :end)
        (invoke-static () "LFoo;.f:()V")
        (:end)
        (return-void)
      )
    ))");
  allocate_and_type_check(method);
}

// A `const 0` read as a reference in a try region and as an int in its
// handler, with a wide value and an object parameter live across the throw.
TEST_F(RegAllocTest, ZeroSharedWithHandler) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(Ljava/lang/Object;)V"
      (
        (load-param-object v3)
        (const-wide v4 7)
        (const v0 0)
        (.try_start c0)
        (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
        (.try_end c0)
        (return-void)
        (.catch (c0))
        (invoke-static (v0) "LFoo;.takeInt:(I)V")
        (invoke-static (v4) "LFoo;.takeLong:(J)V")
        (invoke-static (v3) "LFoo;.takeObj:(Ljava/lang/Object;)V")
        (return-void)
      )
    ))");
  allocate_and_type_check(method);
}

// A `const 0` carried around a loop, read as an int in the loop and as null
// after it.
TEST_F(RegAllocTest, ZeroCarriedAroundLoop) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(I)V"
      (
        (load-param v1)
        (const v0 0)
        (:loop)
        (invoke-static (v0) "LFoo;.takeInt:(I)V")
        (add-int/lit v1 v1 -1)
        (if-nez v1 :loop)
        (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
        (return-void)
      )
    ))");
  allocate_and_type_check(method);
}

// A `const 0` that meets the int 5 at one call and a reference at another
// joins all three definitions into one live range, which needs both kinds of
// register.
TEST_F(RegAllocTest, SplitZeroJoiningIntAndReference) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (load-param v2)
      (if-eqz v1 :zero)
      (if-eqz v2 :obj)
      (const v0 5)
      (goto :int)
      (:obj)
      (sget-object "LFoo;.o:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (goto :ref)
      (:zero)
      (const v0 0)
      (if-eqz v2 :ref)
      (:int)
      (invoke-static (v0) "LFoo;.takeInt:(I)V")
      (return-void)
      (:ref)
      (if-eqz v0 :end)
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (:end)
      (return-void)
    ))");
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 1);
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 0);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :zero)
      (if-eqz v1 :obj)
      (const v2 5)
      (:int)
      (invoke-static (v2) "LFoo;.takeInt:(I)V")
      (return-void)
      (:zero)
      (const v2 0)
      (const v3 0)
      (if-eqz v1 :ref)
      (goto :int)
      (:obj)
      (sget-object "LFoo;.o:Ljava/lang/Object;")
      (move-result-pseudo-object v3)
      (:ref)
      (if-eqz v3 :end)
      (invoke-static (v3) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (:end)
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A `const 0` read as an int and as a reference and compared with an int:
// the comparison reads the zero's int register and keeps the int it
// compares.
TEST_F(RegAllocTest, SplitZeroComparedWithInt) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v1)
      (const v0 0)
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.takeInt:(I)V")
      (if-eq v1 v0 :yes)
      (const v2 0)
      (return v2)
      (:yes)
      (const v2 1)
      (return v2)
    ))");
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 1);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 0)
      (const v4 0)
      (invoke-static (v4) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (invoke-static (v1) "LFoo;.takeInt:(I)V")
      (if-eq v0 v1 :yes)
      (const v2 0)
      (return v2)
      (:yes)
      (const v3 1)
      (return v3)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A comparison operand reached by an int reads the int register, whatever
// reaches the other operand: here the result of an `aget-object` from a null
// array, which verifiers type as null.
TEST_F(RegAllocTest, SplitZeroComparedWithNullArrayElement) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v3)
      (const v0 0)
      (if-eqz v3 :ref)
      (if-ltz v3 :join)
      (const v0 5)
      (:join)
      (const v1 0)
      (aget-object v1 v3)
      (move-result-pseudo-object v2)
      (if-eq v2 v0 :yes)
      (const v4 1)
      (return v4)
      (:yes)
      (const v4 2)
      (return v4)
      (:ref)
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (return v0)
    ))");
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 1);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 0)
      (const v6 0)
      (if-eqz v0 :ref)
      (if-ltz v0 :join)
      (const v1 5)
      (:join)
      (const v2 0)
      (aget-object v2 v0)
      (move-result-pseudo-object v3)
      (if-eq v3 v1 :yes)
      (const v4 1)
      (return v4)
      (:yes)
      (const v5 2)
      (return v5)
      (:ref)
      (invoke-static (v6) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (return v1)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// Live ranges that each have one type stay as they are.
TEST_F(RegAllocTest, SplitZeroKeepsSingleTypeLiveRanges) {
  const auto* source = R"(
    (
      (const v0 0)
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (const v1 0)
      (move v2 v1)
      (invoke-static (v2) "LFoo;.takeInt:(I)V")
      (return-void)
    ))";
  auto code = assembler::ircode_from_string(source);
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 0);
  auto expected_code = assembler::ircode_from_string(source);
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// An int that is not a zero, read both as an int and as a reference, is code
// no verifier accepts: its live range keeps its shape.
TEST_F(RegAllocTest, SplitZeroLeavesNonZeroIntReadAsReference) {
  const auto* source = R"(
    (
      (const v0 5)
      (invoke-static (v0) "LFoo;.takeInt:(I)V")
      (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (return-void)
    ))";
  auto code = assembler::ircode_from_string(source);
  EXPECT_EQ(renumber_and_split_zero_live_ranges(code.get()), 0);
  auto expected_code = assembler::ircode_from_string(source);
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A move that only copies a zero into a live range read as both kinds
// becomes a `const 0`, and the zero it copied, now unused, goes away.
TEST_F(RegAllocTest, TurnZeroCopyIntoConstant) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (move-object v1 v0)
      (invoke-static (v1 v1) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  code->build_cfg();
  EXPECT_EQ(turn_zero_copies_into_constants(code->cfg()), 1);
  EXPECT_EQ(turn_zero_copies_into_constants(code->cfg()), 0);
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v1 0)
      (invoke-static (v1 v1) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A chain of copies of a zero ends in a `const 0`, and the copies and the
// zero it started from, now unread, go away.
TEST_F(RegAllocTest, TurnZeroCopyChainIntoConstant) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (move-object v1 v0)
      (move-object v2 v1)
      (invoke-static (v2 v2) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  code->build_cfg();
  EXPECT_EQ(turn_zero_copies_into_constants(code->cfg()), 1);
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v2 0)
      (invoke-static (v2 v2) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// Copies of a zero passed around a loop are zeros too: the move into the
// live range read both ways becomes a `const 0`, and the zero and the copy
// that fed it around the loop go away.
TEST_F(RegAllocTest, TurnZeroCopyAroundLoopIntoConstant) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v2)
      (const v0 0)
      (:loop)
      (move-object v1 v0)
      (move-object v0 v1)
      (if-nez v2 :loop)
      (invoke-static (v1 v1) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  code->build_cfg();
  EXPECT_EQ(turn_zero_copies_into_constants(code->cfg()), 1);
  code->clear_cfg();

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (load-param v2)
      (:loop)
      (const v1 0)
      (if-nez v2 :loop)
      (invoke-static (v1 v1) "LFoo;.take:(ILjava/lang/Object;)V")
      (return-void)
    ))");
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A move whose source may hold something other than a zero stays, even when
// its destination's live range has no single type.
TEST_F(RegAllocTest, TurnZeroCopyKeepsMoveOfNonZero) {
  const auto* source = R"(
    (
      (load-param v2)
      (if-eqz v2 :zero)
      (move v1 v2)
      (:join)
      (invoke-static (v1) "LFoo;.takeInt:(I)V")
      (return-void)
      (:zero)
      (const v1 0)
      (invoke-static (v1) "LFoo;.takeObj:(Ljava/lang/Object;)V")
      (goto :join)
    ))";
  auto code = assembler::ircode_from_string(source);
  code->build_cfg();
  EXPECT_EQ(turn_zero_copies_into_constants(code->cfg()), 0);
  code->clear_cfg();
  auto expected_code = assembler::ircode_from_string(source);
  EXPECT_CODE_EQ(expected_code.get(), code.get());
}

// A `const 0` read as a reference and copied with `move-object` into a
// register that joins an int.
TEST_F(RegAllocTest, ZeroCopiedIntoJoinWithInt) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.zero:(I)V"
      (
        (load-param v1)
        (const v0 0)
        (invoke-static (v0) "LFoo;.takeObj:(Ljava/lang/Object;)V")
        (if-eqz v1 :other)
        (move-object v2 v0)
        (goto :join)
        (:other)
        (move v2 v1)
        (:join)
        (invoke-static (v2) "LFoo;.takeInt:(I)V")
        (return-void)
      )
    ))");
  allocate_and_type_check(method);
}

namespace {

/*
 * Random methods `LFoo;.<name>:(ILjava/lang/Object;)V` over the registers
 * v0-v3, with the int argument in v4 and the reference argument in v5, built
 * from straight code, if-else joins on a null test or a comparison of two
 * registers, loops and try regions with handlers. Each register holds a zero,
 * an int, a reference, or a join of these; the generator emits only what the
 * DEX verifiers accept: an int use reads no reference, a reference use no
 * int, and a comparison two values of one kind.
 */
class ShapeGenerator {
 public:
  explicit ShapeGenerator(uint32_t seed) : m_rng(seed) {}

  std::string method(const std::string& name) {
    m_labels = 0;
    m_handlers.clear();
    m_in_try = false;
    State state(kRegs, 0);
    std::string body = segment(&state, 0);
    std::string code = "(method (public static) \"LFoo;." + name +
                       ":(ILjava/lang/Object;)V\" ((load-param v4) "
                       "(load-param-object v5) " +
                       body + " (return-void)";
    for (const auto& handler : m_handlers) {
      code += " " + handler;
    }
    return code + "))";
  }

 private:
  static constexpr int kRegs = 4;
  enum Content : uint8_t { kZero = 1, kInt = 2, kRef = 4, kUndefined = 8 };
  using State = std::vector<uint8_t>;

  static State join(const State& a, const State& b) {
    State out(a.size());
    for (size_t i = 0; i < a.size(); ++i) {
      out[i] = a[i] | b[i];
      if ((a[i] == 0) != (b[i] == 0)) {
        out[i] |= kUndefined;
      }
    }
    return out;
  }
  static bool usable(uint8_t c) {
    return c != 0 && (c & kUndefined) == 0 &&
           (c & (kInt | kRef)) != (kInt | kRef);
  }
  static bool as_int(uint8_t c) { return usable(c) && (c & kRef) == 0; }
  static bool as_ref(uint8_t c) { return usable(c) && (c & kInt) == 0; }
  static std::string reg(int r) { return "v" + std::to_string(r); }
  int pick(int n) {
    return std::uniform_int_distribution<int>(0, n - 1)(m_rng);
  }
  int pick_reg(const State& state, const std::function<bool(uint8_t)>& ok) {
    std::vector<int> regs;
    for (int r = 0; r < kRegs; ++r) {
      if (ok(state[r])) {
        regs.push_back(r);
      }
    }
    return regs.empty() ? -1 : regs[pick(static_cast<int>(regs.size()))];
  }

  std::string segment(State* state, int depth) {
    std::string code;
    const int length = 2 + pick(5);
    for (int i = 0; i < length; ++i) {
      code += " " + step(state, depth);
      if (m_in_try) {
        m_region = join(m_region, *state);
      }
    }
    return code;
  }

  std::string step(State* state, int depth) {
    const int r = pick(kRegs);
    switch (pick(depth < 2 ? 14 : 11)) {
    case 0:
    case 1:
      (*state)[r] = kZero;
      return "(const " + reg(r) + " 0)";
    case 2:
      (*state)[r] = kInt;
      return "(const " + reg(r) + " 7)";
    case 3:
      (*state)[r] = kInt;
      return "(move " + reg(r) + " v4)";
    case 4:
      (*state)[r] = kRef;
      return "(move-object " + reg(r) + " v5)";
    case 5: {
      const int s = pick_reg(*state, as_ref);
      if (s < 0) {
        return "";
      }
      (*state)[r] = (*state)[s];
      return "(move-object " + reg(r) + " " + reg(s) + ")";
    }
    case 6: {
      const int s = pick_reg(*state, as_int);
      if (s < 0) {
        return "";
      }
      if (pick(2) == 0) {
        (*state)[r] = (*state)[s];
        return "(move " + reg(r) + " " + reg(s) + ")";
      }
      (*state)[r] = kInt;
      return "(add-int " + reg(r) + " " + reg(s) + " " + reg(s) + ")";
    }
    case 7: {
      const int s = pick_reg(*state, as_int);
      return s < 0 ? ""
                   : "(invoke-static (" + reg(s) + ") \"LFoo;.useInt:(I)V\")";
    }
    case 8: {
      const int s = pick_reg(*state, as_ref);
      return s < 0 ? ""
                   : "(invoke-static (" + reg(s) +
                         ") \"LFoo;.useObj:(Ljava/lang/Object;)V\")";
    }
    case 9: {
      const int a = pick_reg(*state, as_int);
      const int b = pick_reg(*state, as_ref);
      return a < 0 || b < 0 ? ""
                            : "(invoke-static (" + reg(a) + " " + reg(b) +
                                  ") \"LFoo;.useBoth:(ILjava/lang/Object;)V\")";
    }
    case 10: {
      if (m_in_try) {
        return "";
      }
      const auto id = std::to_string(m_labels++);
      m_region = *state;
      m_in_try = true;
      const auto region = segment(state, depth + 1);
      m_in_try = false;
      State handler = m_region;
      m_handlers.push_back("(.catch (c" + id + "))" +
                           segment(&handler, depth + 1) + " (return-void)");
      return "(.try_start c" + id + ")" + region + " (.try_end c" + id + ")";
    }
    case 11:
    case 12: {
      const auto id = std::to_string(m_labels++);
      std::string condition = "(if-eqz v4 :else" + id + ")";
      const int kind = pick(3);
      if (kind == 1) {
        const int s = pick_reg(*state, usable);
        if (s >= 0) {
          condition = "(if-nez " + reg(s) + " :else" + id + ")";
        }
      } else if (kind == 2) {
        const auto ok = pick(2) == 0 ? as_int : as_ref;
        const int a = pick_reg(*state, ok);
        const int b = pick_reg(*state, ok);
        if (a >= 0 && b >= 0) {
          condition = std::string(pick(2) == 0 ? "(if-eq " : "(if-ne ") +
                      reg(a) + " " + reg(b) + " :else" + id + ")";
        }
      }
      State other = *state;
      const auto then_code = segment(state, depth + 1);
      const auto else_code = segment(&other, depth + 1);
      *state = join(*state, other);
      return condition + then_code + " (goto :end" + id + ") (:else" + id +
             ")" + else_code + " (:end" + id + ")";
    }
    default: {
      const auto id = std::to_string(m_labels++);
      State head = *state;
      const std::mt19937 saved = m_rng;
      const int labels = m_labels;
      const size_t handlers = m_handlers.size();
      const State region = m_region;
      // Regenerate the body from the loop head's state until that state is a
      // fixpoint, so that the body emitted reads only what reaches it on every
      // iteration. The join only adds facts, so this terminates.
      std::string body;
      for (;;) {
        m_rng = saved;
        m_labels = labels;
        m_handlers.resize(handlers);
        m_region = region;
        State end = head;
        body = segment(&end, depth + 1);
        auto next = join(head, end);
        if (next == head) {
          break;
        }
        head = next;
      }
      *state = head;
      return "(:top" + id + ")" + body +
             " (add-int/lit v4 v4 -1) (if-nez v4 :top" + id + ")";
    }
    }
  }

  std::mt19937 m_rng;
  int m_labels{0};
  std::vector<std::string> m_handlers;
  bool m_in_try{false};
  State m_region;
};

} // namespace

// Random shapes of zeros, ints and references, joined across if-else joins,
// null tests, comparisons, loops and try regions, copied with moves and read
// by int and reference uses: IRTypeChecker accepts every method,
// RegAllocPass's allocator allocates it, and IRTypeChecker accepts the result.
TEST_F(RegAllocTest, ZeroRandomShapesAllocate) {
  // The input type check accepts a zero read both as an int and as a
  // reference only with this option.
  g_redex->polymorphic_zero_constants = true;
  constexpr int kShapes = 4000;
  ShapeGenerator generator(/* seed */ 20261205);
  size_t split_count = 0;
  size_t copy_count = 0;
  for (int i = 0; i < kShapes; ++i) {
    const auto text = generator.method("shape" + std::to_string(i));
    auto* method = assembler::method_from_string(text);
    method->get_code()->build_cfg();
    IRTypeChecker input_checker(method);
    input_checker.run();
    ASSERT_TRUE(input_checker.good()) << input_checker.what() << "\n" << text;
    const auto stats = graph_coloring::allocate({}, method);
    split_count += stats.split_zero_live_ranges_count;
    copy_count += stats.zero_copies_turned_into_constants_count;
    IRTypeChecker checker(method);
    checker.run();
    ASSERT_TRUE(checker.good()) << checker.what() << "\n" << text;
  }
  // The generator makes live ranges that need both steps.
  EXPECT_GT(split_count, 0u);
  EXPECT_GT(copy_count, 0u);
}
