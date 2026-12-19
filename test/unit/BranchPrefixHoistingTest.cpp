/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <functional>
#include <gtest/gtest.h>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "BranchPrefixHoisting.h"
#include "CppUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PositionJoin.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "SourceBlocks.h"

class BranchPrefixHoistingTest : public RedexTest {};

// TODO: "full_validation" should always be true, but some existing (broken?)
// legacy tests don't meet this bar
void test(const std::string& code_str,
          const std::string& expected_str,
          size_t expected_instructions_hoisted,
          bool full_validation = false,
          bool can_allocate_regs = true,
          DexTypeList::ContainerType arg_types = {type::_int()}) {

  DexType* type = DexType::make_type("testClass");
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list(std::move(arg_types));
  auto* proto = DexProto::make_proto(type::_void(), args);
  DexMethod* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  method->set_code(assembler::ircode_from_string(code_str));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  std::cerr << "before:" << "\n" << SHOW(cfg);

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method,
        /* force_type_inference */ true);
  });
  int actual_insns_hoisted = branch_prefix_hoisting_impl::process_cfg(
      cfg, constant_uses, can_allocate_regs);

  std::cerr << "after:" << "\n" << SHOW(code->cfg());
  EXPECT_EQ(expected_instructions_hoisted, actual_insns_hoisted);
  auto expected = assembler::ircode_from_string(expected_str);
  auto* expected_ptr = expected.get();
  expected_ptr->build_cfg();
  auto& expected_cfg = expected_ptr->cfg();
  std::cerr << "expected:" << "\n" << SHOW(expected_cfg);
  if (full_validation) {
    code->clear_cfg();
    expected_ptr->clear_cfg();

    EXPECT_EQ(assembler::to_s_expr(code), assembler::to_s_expr(expected.get()));
  }
}

// When a hoisted instruction may throw, the prefix keeps SourceBlocks so the
// new control flow stays annotated. Those instructions now live in the parent,
// so they run exactly as often as it does -- one SourceBlock carrying the
// parent's count. Copying every successor's verbatim annotated the prefix once
// per arm, each copy claiming the whole of it.
// Arms that end in the same return, with source blocks `arm_ids` (one per
// arm). Runs branch prefix hoisting and returns how many instructions it
// hoisted and whether the entry block ends in a return afterwards, that is,
// whether the return was hoisted and the arms dropped with their source blocks
std::pair<size_t, bool> hoist_same_return_arms(const std::string& name,
                                               const std::string& arm_ids) {
  DexType* type = DexType::make_type(DexString::make_string("L" + name + ";"));
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  std::istringstream ids(arm_ids);
  std::string id1;
  std::string id2;
  ids >> id1 >> id2;
  const auto sb = [&](const std::string& id) {
    return "(.src_block \"L" + name + ";.test:(I)V\" " + id + " (1.0 1.0))";
  };
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      )" + sb("0") + R"(
      (if-eqz v0 :true)
      )" + sb(id1) + R"(
      (const v1 1)
      (return-void)
      (:true)
      )" + sb(id2) + R"(
      (const v1 1)
      (return-void)
    )
  )"));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  auto hoisted = branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses);
  auto last = cfg.entry_block()->get_last_insn();
  bool entry_returns = last != cfg.entry_block()->end() &&
                       opcode::is_a_return(last->insn->opcode());
  return {hoisted, entry_returns};
}

// An instrumented build records each arm by its source blocks. Hoisting the
// shared return would leave the arms unreachable and drop their source blocks,
// so only the `const` is hoisted and each arm keeps its return
TEST_F(BranchPrefixHoistingTest,
       instrumented_build_keeps_return_whose_arms_have_source_blocks) {
  g_redex->instrument_mode = true;
  ScopeGuard restore{[]() { g_redex->instrument_mode = false; }};
  auto [hoisted, entry_returns] =
      hoist_same_return_arms("HoistRetInstr", "1 2");
  EXPECT_EQ(hoisted, 1u);
  EXPECT_FALSE(entry_returns);
}

TEST_F(BranchPrefixHoistingTest,
       release_build_hoists_return_whose_arms_have_source_blocks) {
  auto [hoisted, entry_returns] =
      hoist_same_return_arms("HoistRetRelease", "1 2");
  EXPECT_EQ(hoisted, 2u);
  EXPECT_TRUE(entry_returns);
}

// Synthetic source blocks are never recorded, so they do not keep the return
TEST_F(
    BranchPrefixHoistingTest,
    instrumented_build_hoists_return_whose_arms_have_only_synthetic_source_blocks) {
  g_redex->instrument_mode = true;
  ScopeGuard restore{[]() { g_redex->instrument_mode = false; }};
  auto synthetic = std::to_string(SourceBlock::kSyntheticId);
  auto [hoisted, entry_returns] = hoist_same_return_arms(
      "HoistRetInstrSynthetic", synthetic + " " + synthetic);
  EXPECT_EQ(hoisted, 2u);
  EXPECT_TRUE(entry_returns);
}

TEST_F(BranchPrefixHoistingTest, hoisted_prefix_carries_this_blocks_count) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore_count_integrity{
      []() { g_redex->preserve_count_integrity = false; }};

  DexType* type = DexType::make_type("LHoistSB;");
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LHoistSB;.test:(I)V" 0 (10.0 1.0))
      (if-eqz v0 :true)

      (.src_block "LHoistSB;.test:(I)V" 1 (4.0 1.0))
      (sget "LHoistSB;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (.src_block "LHoistSB;.test:(I)V" 2 (6.0 1.0))
      (sget "LHoistSB;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )"));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses);

  auto sbs = source_blocks::gather_source_blocks(cfg.entry_block());
  // The block's own SourceBlock, exactly one for the hoisted prefix -- not
  // one per arm -- and the copy of it that covers the branch after the hoisted
  // `sget`, which may throw.
  ASSERT_EQ(sbs.size(), 3u);
  auto v = sbs.back()->get_val(0);
  ASSERT_TRUE(v.has_value());
  EXPECT_FLOAT_EQ(*v, 10.0f);
}

// Same, but the hoisting block has no SourceBlock of its own, so the prefix
// falls back to a verbatim copy of a successor's. The fallback still annotates
// the prefix, so it must count as "annotated": one copy, not one per arm.
TEST_F(BranchPrefixHoistingTest, hoisted_prefix_falls_back_to_a_single_copy) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore_count_integrity{
      []() { g_redex->preserve_count_integrity = false; }};

  DexType* type = DexType::make_type("LHoistSBNone;");
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  // No .src_block before the branch: the hoisting block has no count of its
  // own.
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :true)

      (.src_block "LHoistSBNone;.test:(I)V" 1 (4.0 1.0))
      (sget "LHoistSBNone;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (.src_block "LHoistSBNone;.test:(I)V" 2 (6.0 1.0))
      (sget "LHoistSBNone;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )"));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses);

  // Exactly one, and its copy that covers the branch after the hoisted `sget`.
  // Leaving the fallback's guard unset let the next arm's SourceBlock annotate
  // the prefix a second time.
  auto sbs = source_blocks::gather_source_blocks(cfg.entry_block());
  EXPECT_EQ(sbs.size(), 2u);
}

TEST_F(BranchPrefixHoistingTest, simple_insn_hoisting) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 6)
      (goto :end)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 7)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (if-eqz v0 :true)
      (const v6 6)
      (goto :end)
      (:true)
      (const v6 7)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 5);
}

TEST_F(BranchPrefixHoistingTest, stop_hoisting_at_side_effect) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v0 7)
      (const v2 3)
      (goto :end)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v0 7)
      (const v2 4)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (move v4 v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v0 7)
      (if-eqz v4 :true)
      (const v2 3)
      (goto :end)
      (:true)
      (const v2 4)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 4);
}

TEST_F(BranchPrefixHoistingTest, move_result_hoist_ok) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (if-eqz v0 :true)
      (div-int v1 v2)
      (move-result-pseudo v3)
      (const v5 42)
      (goto :end)
      (:true)
      (div-int v1 v2)
      (move-result-pseudo v3)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (div-int v1 v2)
      (move-result-pseudo v3)
      (if-eqz v0 :true)
      (const v5 42)
      (goto :end)
      (:true)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, move_result_no_hoist_diff_dest) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (if-eqz v0 :true)
      (div-int v1 v2)
      (move-result-pseudo v4)
      (const v5 42)
      (goto :end)
      (:true)
      (div-int v1 v2)
      (move-result-pseudo v3)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (if-eqz v0 :true)
      (div-int v1 v2)
      (move-result-pseudo v4)
      (const v5 42)
      (goto :end)
      (:true)
      (div-int v1 v2)
      (move-result-pseudo v3)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0);
}

TEST_F(BranchPrefixHoistingTest, move_result_no_hoist_on_side_effect) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (if-eqz v0 :true)
      (div-int v1 v2)
      (move-result-pseudo v0)
      (const v5 42)
      (goto :end)
      (:true)
      (div-int v1 v2)
      (move-result-pseudo v0)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 16)
      (const v2 8)
      (if-eqz v0 :true)
      (div-int v1 v2)
      (move-result-pseudo v0)
      (const v5 42)
      (goto :end)
      (:true)
      (div-int v1 v2)
      (move-result-pseudo v0)
      (const v6 43)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, one_block_becomes_empty) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 1)
      (const v2 2)
      (goto :end)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (if-eqz v0 :true)
      (goto :end)
      (:true)
      (const v3 3)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, both_blocks_becomes_empty) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (goto :end)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (if-eqz v0 :true)
      (goto :end)
      (:true)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 3);
}

TEST_F(BranchPrefixHoistingTest, move_result_wide) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const-wide v1 2)
      (const-wide v2 10)
      (if-ge v3 v0 :true)
      (invoke-static (v1 v2) "LCls;.max:(JJ)J")
      (move-result-wide v0)
      (goto :end)
      (:true)
      (invoke-static (v1 v2) "LCls;.max:(JJ)J")
      (move-result-wide v0)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const-wide v1 2)
      (const-wide v2 10)
      (if-ge v3 v0 :true)
      (invoke-static (v1 v2) "LCls;.max:(JJ)J")
      (move-result-wide v0)
      (goto :end)
      (:true)
      (invoke-static (v1 v2) "LCls;.max:(JJ)J")
      (move-result-wide v0)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, branch_goes_to_same_block) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 7)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 7)
      (if-eqz v0 :true)
      (:true)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 6);
}

TEST_F(BranchPrefixHoistingTest, switch_two_same_cases) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (switch v0 (:case1 :case2))
      (:case1 1)
      (const v1 1)
      (const v2 2)
      (goto :end)
      (:case2 2)
      (const v1 1)
      (const v2 2)
      (goto :end)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (switch v0 (:case1 :case2))
      (:case1 1)
      (goto :end)
      (:case2 2)
      (goto :end)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, switch_with_same_cases) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (switch v0 (:a :b :c :d :e :f))

      (:a 0)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v2 v1)
      (goto :end)

      (:b 1)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v2 v1)
      (goto :end)

      (:c 2)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v2 v1)
      (goto :end)

      (:d 3)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v1 v1)
      (goto :end)

      (:e 4)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v1 v1)
      (goto :end)

      (:f 5)
      (const v1 1)
      (add-int v2 v1 v1)
      (add-int v2 v1 v1)
      (goto :end)

      (:end)
      (return-void)
    )
  )";

  const auto* expected_str = R"(
     (
      (load-param v0)
      (const v1 1)
      (add-int v2 v1 v1)
      (switch v0 (:a :b :c :d :e :f))

      (:a 0)
      (add-int v2 v2 v1)
      (goto :end)

      (:b 1)
      (add-int v2 v2 v1)
      (goto :end)

      (:c 2)
      (add-int v2 v2 v1)
      (goto :end)

      (:d 3)
      (add-int v2 v1 v1)
      (goto :end)

      (:e 4)
      (add-int v2 v1 v1)
      (goto :end)

      (:f 5)
      (add-int v2 v1 v1)
      (goto :end)

      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, branch_with_same_return) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (return-void)
      (:true)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (return-void)
    )
  )";

  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (return-void)
      (if-eqz v0 :true)
      (:true)
    )
  )";
  test(code_str, expected_str, 4);
}

TEST_F(BranchPrefixHoistingTest, branch_with_clber_wide) {

  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const-wide v0 1)
      (add-int v2 v0 v1)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (const-wide v0 1)
      (add-int v2 v0 v1)
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (move v3 v0)
      (const-wide v0 1)
      (add-int v2 v1 v1)
      (if-eqz v3 :true)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, branch_with_clber_wide_cannot_alloc) {

  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const-wide v0 1)
      (add-int v2 v0 v1)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (const-wide v0 1)
      (add-int v2 v0 v1)
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  test(code_str, code_str, 0, /* full_validation */ true,
       /*can_allocate_regs */ false);
}

TEST_F(BranchPrefixHoistingTest, branch_with_const_zero) {

  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 0)
      (add-int v2 v1 v1)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (const v1 0)
      (add-int v2 v1 v1)
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 0)
      (add-int v2 v1 v1)
      (if-eqz v0 :true)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 2);
}

TEST_F(BranchPrefixHoistingTest, branch_with_const_zero_2) {

  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const v1 0)
      (add-int v2 v1 v1)
      (goto :end)
      (:true)
      (const v1 0)
      (invoke-static (v1) "Ljava/lang/System;.arraycopy:(Ljava/lang/Object;)V")
      (add-int v2 v2 v1)
      (:end)
      (return-void)
    )
  )";
  test(code_str, code_str, 0);
}

TEST_F(BranchPrefixHoistingTest,
       branch_with_const_wide_with_different_type_demands) {

  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (const-wide v1 123)
      (add-long v2 v1 v1)
      (goto :end)
      (:true)
      (const-wide v1 123)
      (add-double v2 v1 v1)
      (:end)
      (return-void)
    )
  )";
  test(code_str, code_str, 0);
}

TEST_F(BranchPrefixHoistingTest, positions_no_throw) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 10)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 6)
      (goto :end)
      (:true)
      (.pos:dbg_1 "LFoo;.caller:()V" "Foo.java" 20)
      (const v1 1)
      (const v2 2)
      (.pos:dbg_2 "LFoo;.caller:()V" "Foo.java" 30)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 7)
      (:end)
      (.pos:dbg_3 "LFoo;.caller:()V" "Foo.java" 40)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (if-eqz v0 :true)
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 10)
      (const v6 6)
      (goto :end)
      (:true)
      (.pos:dbg_1 "LFoo;.caller:()V" "Foo.java" 20)
      (.pos:dbg_2 "LFoo;.caller:()V" "Foo.java" 30)
      (const v6 7)
      (:end)
      (.pos:dbg_3 "LFoo;.caller:()V" "Foo.java" 40)
      (return-void)
    )
  )";
  test(code_str, expected_str, 5, /* full_validation */ true);
}

TEST_F(BranchPrefixHoistingTest, positions_may_throw) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 10)
      (const v1 1)
      (invoke-static () "LWhat;.ever:()V")
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (invoke-static () "LWhat;.ever:()V")
      (const v5 5)
      (const v6 6)
      (goto :end)
      (:true)
      (.pos:dbg_1 "LFoo;.caller:()V" "Foo.java" 20)
      (const v1 1)
      (invoke-static () "LWhat;.ever:()V")
      (const v2 2)
      (.pos:dbg_2 "LFoo;.caller:()V" "Foo.java" 30)
      (const v3 3)
      (const v4 4)
      (invoke-static () "LWhat;.ever:()V")
      (const v5 5)
      (const v6 7)
      (:end)
      (.pos:dbg_3 "LFoo;.caller:()V" "Foo.java" 40)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 20)
      (invoke-static () "LWhat;.ever:()V")
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (.pos:dbg_1 "LFoo;.caller:()V" "Foo.java" 30)
      (invoke-static () "LWhat;.ever:()V")
      (const v5 5)
      (if-eqz v0 :true)
      (.pos:dbg_2 "LFoo;.caller:()V" "Foo.java" 10)
      (const v6 6)
      (goto :end)
      (:true)
      (.pos:dbg_3 "LFoo;.caller:()V" "Foo.java" 20)
      (.pos:dbg_4 "LFoo;.caller:()V" "Foo.java" 30)
      (const v6 7)
      (:end)
      (.pos:dbg_5 "LFoo;.caller:()V" "Foo.java" 40)
      (return-void)
    )
  )";
  test(code_str, expected_str, 7, /* full_validation */ true);
}

TEST_F(BranchPrefixHoistingTest, try_catch_in_succ_block) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (.try_start foo)
      (const v1 1)
      (const v2 2)
      (new-instance "Ljava/lang/Exception;")
      (move-result-pseudo-object v3)
      (throw v3)
      (.try_end foo)
      (goto :end)
      (:true)
      (.try_start foo)
      (const v1 1)
      (const v2 2)
      (new-instance "Ljava/lang/Exception;")
      (move-result-pseudo-object v3)
      (throw v3)
      (.try_end foo)
      (goto :end)
      (.catch (foo))
      (return-void)
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :true)
      (.try_start foo)
      (const v1 1)
      (const v2 2)
      (new-instance "Ljava/lang/Exception;")
      (move-result-pseudo-object v3)
      (throw v3)
      (.try_end foo)
      (goto :end)
      (:true)
      (.try_start foo)
      (const v1 1)
      (const v2 2)
      (new-instance "Ljava/lang/Exception;")
      (move-result-pseudo-object v3)
      (throw v3)
      (.try_end foo)
      (goto :end)
      (.catch (foo))
      (return-void)
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 0, /* full_validation */ true);
}

TEST_F(BranchPrefixHoistingTest, fill_array_data) {
  const auto& code_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (new-array v1 "[I")
      (move-result-pseudo-object v1)
      (if-eqz v0 :true)
      (fill-array-data v1 #4 (0))
      (fill-array-data v1 #4 (1))
      (goto :end)
      (:true)
      (fill-array-data v1 #4 (0))
      (fill-array-data v1 #4 (2))
      (:end)
      (return-void)
    )
  )";
  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (new-array v1 "[I")
      (move-result-pseudo-object v1)
      (fill-array-data v1 #4 (0))
      (if-eqz v0 :true)
      (fill-array-data v1 #4 (1))
      (goto :end)
      (:true)
      (fill-array-data v1 #4 (2))
      (:end)
      (return-void)
    )
  )";
  test(code_str, expected_str, 1);
}

namespace {

// Counts the positions in the whole method that have been marked as no longer
// identifying a unique source.
size_t count_unreliable_positions(cfg::ControlFlowGraph& cfg) {
  size_t count = 0;
  for (auto* block : cfg.blocks()) {
    for (auto& mie : *block) {
      if (mie.type == MFLOW_POSITION && mie.pos->is_unreliable()) {
        ++count;
      }
    }
  }
  return count;
}

DexMethod* make_two_arm_method(const char* class_name,
                               uint32_t left_line,
                               uint32_t right_line) {
  DexType* type = DexType::make_type(class_name);
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  auto src = std::string(R"(
    (
      (load-param v0)
      (if-eqz v0 :true)

      (.pos "LX;.test:(I)V" "X.java" )") +
             std::to_string(right_line) + R"()
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (.pos "LX;.test:(I)V" "X.java" )" +
             std::to_string(left_line) + R"()
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )";
  method->set_code(assembler::ircode_from_string(src));
  return method;
}

DexMethod* make_position_test_method(const char* class_name,
                                     const std::string& code) {
  DexType* type = DexType::make_type(class_name);
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  method->set_code(assembler::ircode_from_string(code));
  return method;
}

struct HoistedSgetResult {
  size_t count{0};
  DexPosition* position{nullptr};
  positions::JoinStats join_stats;
};

HoistedSgetResult process_and_find_hoisted_sget(DexMethod* method) {
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  HoistedSgetResult result;
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses,
                                           /* can_allocate_regs */ true,
                                           &result.join_stats);
  for (auto* block : cfg.blocks()) {
    for (auto it = block->begin(); it != block->end(); ++it) {
      if (it->type != MFLOW_OPCODE || it->insn->opcode() != OPCODE_SGET) {
        continue;
      }
      ++result.count;
      result.position = cfg.get_dbg_pos(block->to_cfg_instruction_iterator(it));
    }
  }
  return result;
}

} // namespace

// `sget` can throw, so the hoisted copy is a PC a stack trace can land on. It
// runs for both arms but can carry only one line, so the copy is marked. The
// originals stay in the arms and still describe the code left there, so they
// are left alone -- which is what the count of exactly one checks.
TEST_F(BranchPrefixHoistingTest, hoisting_marks_only_the_copy_it_creates) {
  auto* method = make_two_arm_method("LHoistPosDiffer;", 30, 20);
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  positions::JoinStats join_stats;
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses,
                                           /* can_allocate_regs */ true,
                                           &join_stats);

  EXPECT_EQ(join_stats.marked_unreliable, 1u);
  EXPECT_EQ(count_unreliable_positions(cfg), 1u);

  // The copy remains primary; its candidate set names the one alternate arm.
  DexPosition* marked = nullptr;
  for (auto* block : cfg.blocks()) {
    for (auto& mie : *block) {
      if (mie.type == MFLOW_POSITION && mie.pos->is_unreliable()) {
        marked = mie.pos.get();
      }
    }
  }
  ASSERT_NE(marked, nullptr);
  ASSERT_NE(marked->alt_id(), 0u);
  EXPECT_EQ(g_redex->get_position_pattern_switch_manager()
                ->get_alt_set(marked->alt_id())
                .total_candidates(),
            1u);
}

// Both arms report the same line, so the hoisted copy names a place that was
// correct for both and nothing is recorded.
TEST_F(BranchPrefixHoistingTest, hoisting_records_nothing_when_the_arms_agree) {
  auto* method = make_two_arm_method("LHoistPosAgree;", 20, 20);
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  positions::JoinStats join_stats;
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses,
                                           /* can_allocate_regs */ true,
                                           &join_stats);

  EXPECT_EQ(join_stats.marked_unreliable, 0u);
  EXPECT_EQ(count_unreliable_positions(cfg), 0u);
}

TEST_F(BranchPrefixHoistingTest, hoisting_agrees_with_an_inherited_position) {
  auto* method = make_position_test_method("LHoistPosInheritedAgree;", R"(
    (
      (load-param v0)
      (.pos "LX;.test:(I)V" "X.java" 10)
      (if-eqz v0 :true)

      (.pos "LX;.test:(I)V" "X.java" 10)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");

  auto result = process_and_find_hoisted_sget(method);
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 10u);
  EXPECT_FALSE(result.position->is_unreliable());
  EXPECT_EQ(result.join_stats.marked_unreliable, 0u);
  EXPECT_EQ(result.join_stats.not_recorded, 0u);
}

TEST_F(BranchPrefixHoistingTest,
       hoisting_leaves_code_under_the_position_all_arms_inherit) {
  auto* method = make_position_test_method("LHoistPosAllInherited;", R"(
    (
      (load-param v0)
      (.pos "LX;.test:(I)V" "X.java" 20)
      (if-eqz v0 :true)

      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");

  auto result = process_and_find_hoisted_sget(method);
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 20u);
  EXPECT_FALSE(result.position->is_unreliable());
  EXPECT_EQ(result.join_stats.marked_unreliable, 0u);
  EXPECT_EQ(result.join_stats.not_recorded, 0u);
}

TEST_F(BranchPrefixHoistingTest,
       hoisting_marks_an_explicit_position_disagreeing_with_inherited) {
  auto* method = make_position_test_method("LHoistPosInheritedDiffer;", R"(
    (
      (load-param v0)
      (.pos "LX;.test:(I)V" "X.java" 30)
      (if-eqz v0 :true)

      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (.pos "LX;.test:(I)V" "X.java" 40)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");

  auto result = process_and_find_hoisted_sget(method);
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 40u);
  EXPECT_TRUE(result.position->is_unreliable());
  EXPECT_EQ(result.join_stats.marked_unreliable, 1u);
  EXPECT_EQ(result.join_stats.not_recorded, 0u);
}

TEST_F(BranchPrefixHoistingTest,
       hoisting_inherits_position_through_a_goto_predecessor) {
  auto* method = make_position_test_method("LHoistPosGotoInherited;", R"(
    (
      (load-param v0)
      (.pos "LX;.test:(I)V" "X.java" 50)
      (goto :branch)

      (:true)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:branch)
      (if-eqz v0 :true)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");

  auto result = process_and_find_hoisted_sget(method);
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 50u);
  EXPECT_FALSE(result.position->is_unreliable());
  EXPECT_EQ(result.join_stats.marked_unreliable, 0u);
  EXPECT_EQ(result.join_stats.not_recorded, 0u);
}

// Both arms run inlined code at Y.java:20 under the same callsite object,
// which an earlier fold already marked with a recorded candidate set. The
// hoisted copy names exactly what both arms named, so it must not be marked --
// least of all as "merged, sites not recorded", which is absorbing.
TEST_F(BranchPrefixHoistingTest,
       hoisting_under_a_shared_merged_callsite_records_nothing) {
  auto* method = make_position_test_method("LHoistPosSharedMergedParent;", R"(
    (
      (load-param v0)
      (.pos:dbg_0 "LX;.test:(I)V" "X.java" 5)
      (.pos:dbg_1 "LY;.callee:()V" "Y.java" 20 dbg_0)
      (if-eqz v0 :true)

      (.pos:dbg_2 "LY;.callee:()V" "Y.java" 20 dbg_0)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  DexPosition* callsite = nullptr;
  for (auto* block : code->cfg().blocks()) {
    for (auto& mie : *block) {
      if (mie.type == MFLOW_POSITION && mie.pos->line == 5 &&
          callsite == nullptr) {
        callsite = mie.pos.get();
      }
    }
  }
  ASSERT_NE(callsite, nullptr);
  auto other_callsite =
      std::make_unique<DexPosition>(DexString::make_string("LX;.test:(I)V"),
                                    DexString::make_string("X.java"), 7);
  auto* manager = g_redex->get_position_pattern_switch_manager();
  manager->record_candidates(callsite, {other_callsite.get()});
  ASSERT_NE(callsite->alt_id(), 0u);
  code->clear_cfg();

  auto result = process_and_find_hoisted_sget(method);
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 20u);
  EXPECT_EQ(result.position->parent, callsite);
  EXPECT_FALSE(result.position->is_unreliable());
  EXPECT_EQ(result.join_stats.marked_unreliable, 0u);
}

// No position governs either arm, so the hoisted `sget` is exactly as
// position-less as both originals were: nothing disagreed, nothing is cloned,
// and there is no gap to count.
TEST_F(BranchPrefixHoistingTest,
       hoisting_without_any_position_records_nothing) {
  DexType* type = DexType::make_type("LHoistPosNone;");
  auto* cls = create_class(type, type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* args = DexTypeList::make_type_list({type::_int()});
  auto* proto = DexProto::make_proto(type::_void(), args);
  auto* method =
      DexMethod::make_method(type, DexString::make_string("test"), proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  cls->add_method(method);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :true)

      (sget "LHoistPosNone;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (sget "LHoistPosNone;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )"));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();

  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  positions::JoinStats join_stats;
  branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses,
                                           /* can_allocate_regs */ true,
                                           &join_stats);

  EXPECT_EQ(join_stats.marked_unreliable, 0u);
  EXPECT_EQ(join_stats.not_recorded, 0u);
  size_t positions = 0;
  for (auto* block : cfg.blocks()) {
    for (auto& mie : *block) {
      positions += mie.type == MFLOW_POSITION ? 1 : 0;
    }
  }
  EXPECT_EQ(positions, 0u);
}

// A class without a SourceFile attribute binds its positions with no file
// (`DexDebugItem::bind_positions`). Hoisting out of such a method must not
// hand a fileless position to the candidate-set registry, which requires a
// file on every member.
TEST_F(BranchPrefixHoistingTest, hoisting_in_a_fileless_method_does_not_crash) {
  auto* method = make_position_test_method("LHoistPosFileless;", R"(
    (
      (load-param v0)
      (.pos "LX;.test:(I)V" "X.java" 30)
      (if-eqz v0 :true)

      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)

      (:true)
      (.pos "LX;.test:(I)V" "X.java" 40)
      (sget "LX;.f:I")
      (move-result-pseudo v1)
      (return-void)
    )
  )");
  for (auto& mie : *method->get_code()) {
    if (mie.type == MFLOW_POSITION) {
      mie.pos->file = nullptr;
    }
  }

  HoistedSgetResult result;
  ASSERT_NO_THROW(result = process_and_find_hoisted_sget(method));
  EXPECT_EQ(result.count, 1u);
  ASSERT_NE(result.position, nullptr);
  EXPECT_EQ(result.position->line, 40u);
  EXPECT_TRUE(result.position->is_unreliable());
  EXPECT_EQ(result.position->alt_id(), 0u);
}

namespace {

// Runs the pass on `if (v0 == 0) { <arm_true> } else { <arm_false> }`, whose
// entry block carries SourceBlock 0, after `prepare` edits the built CFG, and
// returns the first value of every SourceBlock outside the entry block, chained
// ones included, by id.
std::map<uint32_t, float> hoist_and_read_arm_source_blocks(
    const char* class_name,
    const std::string& arm_false,
    const std::string& arm_true,
    size_t expected_hoisted,
    const std::function<void(cfg::ControlFlowGraph&)>& prepare = nullptr) {
  auto* method = make_position_test_method(class_name, R"(
    (
      (load-param v0)
      (.src_block "LS;.test:(I)V" 0 (10.0 1.0))
      (if-eqz v0 :true)
)" + arm_false + R"(
      (:true)
)" + arm_true + R"(
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  if (prepare) {
    prepare(cfg);
  }
  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  auto hoisted = branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses);
  EXPECT_EQ(hoisted, expected_hoisted);
  std::map<uint32_t, float> vals;
  for (auto* b : cfg.blocks()) {
    if (b == cfg.entry_block()) {
      continue;
    }
    for (auto* sb : source_blocks::gather_source_blocks(b)) {
      EXPECT_TRUE(vals.emplace(sb->id, sb->get_val(0).value_or(-1)).second)
          << "duplicate SourceBlock id " << sb->id;
    }
  }
  return vals;
}

} // namespace

// After hoisting a prefix that can throw, the SourceBlock in front of it takes
// the values of the SourceBlock that follows it in the same arm. That holds
// whether or not a remark precedes the arm's first SourceBlock: remarks never
// change what a pass does.
TEST_F(BranchPrefixHoistingTest, leading_source_block_fixup_ignores_remarks) {
  auto run = [](const char* class_name, const std::string& lead) {
    return hoist_and_read_arm_source_blocks(class_name, lead + R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 3 (2.0 1.0))
      (const v2 1)
      (return-void)
    )",
                                            lead + R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 4 (5.0 1.0))
      (const v2 2)
      (return-void)
    )",
                                            2);
  };
  auto without = run("LHoistLeadSB;", "");
  auto with = run("LHoistLeadSBRemark;", R"((.remark "P" "s" 1))");
  EXPECT_EQ(without, with);
  // The leading SourceBlocks 1 and 2 take the values of 3 and 4.
  EXPECT_EQ(without,
            (std::map<uint32_t, float>{{1, 2}, {2, 5}, {3, 2}, {4, 5}}));
}

// The same with a position between the arm's first SourceBlock and the hoisted
// static field store, and a zero SourceBlock after it: the arm's first
// SourceBlock takes the zero, however hot it was. On a consistent profile the
// later SourceBlock is the arm's count once the store runs before the branch.
TEST_F(BranchPrefixHoistingTest,
       source_block_before_hoisted_throwing_store_takes_later_values) {
  auto vals = hoist_and_read_arm_source_blocks("LHoistStoreSB;", R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (.pos:dbg_0 "LS;.test:(I)V" "S.java" 10)
      (sput v0 "LS;.i:I")
      (.src_block "LS;.test:(I)V" 3 (0.0 0.0))
      (const v2 1)
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (.pos:dbg_1 "LS;.test:(I)V" "S.java" 10)
      (sput v0 "LS;.i:I")
      (.src_block "LS;.test:(I)V" 4 (0.0 0.0))
      (const v2 2)
      (return-void)
    )",
                                               1);
  EXPECT_EQ(vals, (std::map<uint32_t, float>{{1, 0}, {2, 0}, {3, 0}, {4, 0}}));
}

// The values never come from a SourceBlock after the arm's next instruction
// that can throw: SourceBlock 1, with no SourceBlock between the hoisted read
// and the next one, keeps its counts rather than take those of 7, while 2
// takes those of 4.
TEST_F(BranchPrefixHoistingTest,
       source_block_fixup_stops_at_next_throwing_insn) {
  auto vals = hoist_and_read_arm_source_blocks("LHoistNextThrowSB;", R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (sget "LS;.g:I")
      (move-result-pseudo v2)
      (.src_block "LS;.test:(I)V" 7 (1.0 1.0))
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 4 (5.0 1.0))
      (sget "LS;.h:I")
      (move-result-pseudo v2)
      (.src_block "LS;.test:(I)V" 8 (3.0 1.0))
      (return-void)
    )",
                                               2);
  EXPECT_EQ(
      vals,
      (std::map<uint32_t, float>{{1, 4}, {2, 5}, {4, 5}, {7, 1}, {8, 3}}));
}

// Every SourceBlock of a chain in front of the hoisted code takes the values of
// the first SourceBlock of the chain after it, its neighbor.
TEST_F(BranchPrefixHoistingTest, source_block_fixup_rewrites_whole_chains) {
  auto chain = [](cfg::ControlFlowGraph& cfg) {
    // Chain a SourceBlock with id `id + 10` and value `val` onto each of
    // SourceBlocks 1 to 4.
    const std::map<uint32_t, float> next_vals{{1, 4}, {2, 6}, {3, 1}, {4, 3}};
    for (auto* b : cfg.blocks()) {
      for (auto* sb : source_blocks::gather_source_blocks(b)) {
        auto it = next_vals.find(sb->id);
        if (it != next_vals.end()) {
          sb->next = std::make_unique<SourceBlock>(
              sb->src, sb->id + 10,
              std::vector<SourceBlock::Val>{{it->second, 1.0}});
        }
      }
    }
  };
  auto vals = hoist_and_read_arm_source_blocks("LHoistChainSB;", R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 3 (2.0 1.0))
      (const v2 1)
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 4 (5.0 1.0))
      (const v2 2)
      (return-void)
    )",
                                               2, chain);
  EXPECT_EQ(
      vals,
      (std::map<uint32_t, float>{
          {1, 2}, {11, 2}, {3, 2}, {13, 1}, {2, 5}, {12, 5}, {4, 5}, {14, 3}}));
}

// Hoisting code that cannot throw changes no count: each arm still runs as
// often as before, even when its profile reads hot in front of the hoisted
// code and cold after it, and whether or not a remark comes first.
TEST_F(BranchPrefixHoistingTest, hoisting_non_throwing_code_keeps_counts) {
  auto run = [](const char* class_name, const std::string& lead) {
    return hoist_and_read_arm_source_blocks(class_name, lead + R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (add-int v1 v0 v0)
      (.src_block "LS;.test:(I)V" 3 (0.0 0.0))
      (const v2 1)
      (return-void)
    )",
                                            lead + R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (add-int v1 v0 v0)
      (.src_block "LS;.test:(I)V" 4 (0.0 0.0))
      (const v2 2)
      (return-void)
    )",
                                            1);
  };
  const std::map<uint32_t, float> unchanged{{1, 4}, {2, 6}, {3, 0}, {4, 0}};
  EXPECT_EQ(run("LHoistNoThrowSB;", ""), unchanged);
  EXPECT_EQ(run("LHoistNoThrowSBRemark;", R"((.remark "P" "s" 1))"), unchanged);
}

// Only the SourceBlocks in front of a hoisted instruction that can throw take
// later values, those of their neighbor. SourceBlocks 5 and 6 follow the
// hoisted field read, and the hoisted code after them cannot throw, so they
// keep their counts, and 1 and 2 take them: they disagree with 3 and 4, which
// the hoist does not change.
TEST_F(BranchPrefixHoistingTest,
       source_block_after_last_hoisted_throwing_insn_keeps_counts) {
  auto vals = hoist_and_read_arm_source_blocks("LHoistAfterThrowSB;", R"(
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 5 (3.0 1.0))
      (add-int v2 v1 v1)
      (.src_block "LS;.test:(I)V" 3 (1.0 1.0))
      (const v3 1)
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 6 (2.0 1.0))
      (add-int v2 v1 v1)
      (.src_block "LS;.test:(I)V" 4 (0.5 1.0))
      (const v3 2)
      (return-void)
    )",
                                               3);
  EXPECT_EQ(vals,
            (std::map<uint32_t, float>{
                {1, 3}, {2, 2}, {3, 1}, {4, 0.5}, {5, 3}, {6, 2}}));
}

// When no SourceBlock follows the last hoisted instruction that can throw, the
// last one before it keeps its counts, the closest count left, and the earlier
// ones take them: here both stores are hoisted, and SourceBlock 1 takes the 5
// of SourceBlock 3.
TEST_F(BranchPrefixHoistingTest,
       source_block_fixup_without_source_block_after_last_hoisted_throw) {
  auto vals = hoist_and_read_arm_source_blocks("LHoistTwoStoresSB;", R"(
      (.src_block "LS;.test:(I)V" 1 (8.0 1.0))
      (sput v0 "LS;.i:I")
      (.src_block "LS;.test:(I)V" 3 (5.0 1.0))
      (sput v0 "LS;.j:I")
      (const v2 1)
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (9.0 1.0))
      (sput v0 "LS;.i:I")
      (.src_block "LS;.test:(I)V" 4 (7.0 1.0))
      (sput v0 "LS;.j:I")
      (const v2 2)
      (return-void)
    )",
                                               2);
  EXPECT_EQ(vals, (std::map<uint32_t, float>{{1, 5}, {2, 7}, {3, 5}, {4, 7}}));
}

// With `disable_violation_fixes` set, the pass skips the SourceBlock fix-up
// altogether, as before the fix-up was added: every arm SourceBlock keeps its
// values. The remark in front of one arm's first SourceBlock tells this apart
// from the fix-up before this change, which rewrote that SourceBlock and left
// the other arm's alone.
TEST_F(BranchPrefixHoistingTest,
       source_block_fixup_skipped_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto vals = hoist_and_read_arm_source_blocks("LHoistFixesDisabledSB;", R"(
      (.remark "P" "s" 1)
      (.src_block "LS;.test:(I)V" 1 (4.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 3 (2.0 1.0))
      (const v2 1)
      (return-void)
    )",
                                               R"(
      (.src_block "LS;.test:(I)V" 2 (6.0 1.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 4 (5.0 1.0))
      (const v2 2)
      (return-void)
    )",
                                               2);
  EXPECT_EQ(vals, (std::map<uint32_t, float>{{1, 4}, {2, 6}, {3, 2}, {4, 5}}));
}

namespace {

// Runs the pass on `if (v0 == 0) { <arm_true> } else { <arm_false> }`, whose
// entry block ends with SourceBlock 0 holding `entry_vals`, and returns the
// values of the entry block's SourceBlocks in order, an unknown value as "x".
std::vector<std::string> hoist_and_read_entry_source_blocks(
    const char* class_name,
    const std::string& entry_vals,
    const std::string& arm_false,
    const std::string& arm_true) {
  auto* method = make_position_test_method(class_name, R"(
    (
      (load-param v0)
      (.src_block "LS;.test:(I)V" 0 )" + entry_vals + R"()
      (if-eqz v0 :true)
)" + arm_false + R"(
      (:true)
)" + arm_true + R"(
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  Lazy<const constant_uses::ConstantUses> constant_uses([&] {
    return std::make_unique<const constant_uses::ConstantUses>(
        cfg, method, /* force_type_inference */ true);
  });
  EXPECT_EQ(branch_prefix_hoisting_impl::process_cfg(cfg, constant_uses), 2u);
  std::vector<std::string> vals;
  for (auto* sb : source_blocks::gather_source_blocks(cfg.entry_block())) {
    std::ostringstream o;
    sb->foreach_val([&o](const auto& val) {
      if (val) {
        o << val->val << ":" << val->appear100;
      } else {
        o << "x";
      }
      o << "|";
    });
    vals.push_back(o.str());
  }
  return vals;
}

const char* const kHotArm = R"(
      (.src_block "LS;.test:(I)V" 1 (1.0 90.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 3 (1.0 90.0))
      (const v2 1)
      (return-void)
)";

const char* const kColdArm = R"(
      (.src_block "LS;.test:(I)V" 2 (0.0 0.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (.src_block "LS;.test:(I)V" 4 (0.0 0.0))
      (const v2 2)
      (return-void)
)";

} // namespace

// Hoisting a field read, which may throw, out of a hot and a cold arm: the
// read and the branch after it run as often as the entry block, so both its
// SourceBlock for the read and the copy of it behind the read carry the entry
// block's values, whichever arm comes last.
TEST_F(BranchPrefixHoistingTest,
       hoisted_throwing_prefix_carries_this_blocks_values) {
  const std::vector<std::string> expected{"1:90|", "1:90|", "1:90|"};
  EXPECT_EQ(hoist_and_read_entry_source_blocks("LHoistColdLastSB;",
                                               "(1.0 90.0)", kHotArm, kColdArm),
            expected);
  EXPECT_EQ(hoist_and_read_entry_source_blocks("LHoistHotLastSB;", "(1.0 90.0)",
                                               kColdArm, kHotArm),
            expected);
}

// The same per interaction: an interaction the entry block has no value for
// stays unknown, whatever the arms hold there, and a known value is not
// replaced by an arm's.
TEST_F(BranchPrefixHoistingTest,
       hoisted_throwing_prefix_keeps_this_blocks_unknown_values) {
  auto vals = hoist_and_read_entry_source_blocks("LHoistUnknownSB;",
                                                 "(1.0 90.0) () (0.0 0.0)",
                                                 R"(
      (.src_block "LS;.test:(I)V" 1 (1.0 90.0) (1.0 50.0) (0.0 0.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (const v2 1)
      (return-void)
)",
                                                 R"(
      (.src_block "LS;.test:(I)V" 2 (0.0 0.0) (0.0 0.0) (1.0 10.0))
      (sget "LS;.f:I")
      (move-result-pseudo v1)
      (const v2 2)
      (return-void)
)");
  EXPECT_EQ(vals, (std::vector<std::string>{"1:90|x|0:0|", "1:90|x|0:0|",
                                            "1:90|x|0:0|"}));
}

// With `disable_violation_fixes` set, the prefix gets a verbatim copy of every
// arm's SourceBlock, as before.
TEST_F(BranchPrefixHoistingTest,
       hoisted_throwing_prefix_copies_every_arm_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  EXPECT_EQ(hoist_and_read_entry_source_blocks("LHoistLegacySB;", "(1.0 90.0)",
                                               kHotArm, kColdArm),
            (std::vector<std::string>{"1:90|", "1:90|", "0:0|"}));
}

// The entry block is also reached by the method's invocation, which no CFG
// edge records. Hoisting these calls would copy v0 to a new register before
// the first call to cond() writes v0. The branch would then test a copy of
// that uninitialized value.
TEST_F(BranchPrefixHoistingTest, entry_block_successor_is_not_hoisted_from) {
  const auto& code_str = R"(
    (
      (:loop)
      (invoke-static () "LFoo;.tick:()V")
      (invoke-static () "LFoo;.cond:()I")
      (move-result v0)
      (if-nez v0 :loop)
      (invoke-static () "LFoo;.tick:()V")
      (invoke-static () "LFoo;.cond:()I")
      (move-result v0)
      (return-void)
    )
  )";
  test(code_str, code_str, 0, /* full_validation */ true,
       /* can_allocate_regs */ true, /* arg_types */ {});
}

// When the pass may not take new registers, as after register allocation, it
// would hoist the constant and the store, which leave v0 alone, to just before
// the branch. The code after the loop would lose them, so each invocation
// that leaves the loop would run the store one time fewer.
TEST_F(BranchPrefixHoistingTest,
       entry_block_successor_is_not_hoisted_from_without_regs) {
  const auto& code_str = R"(
    (
      (:loop)
      (const v1 7)
      (sput v1 "LFoo;.x:I")
      (sget "LFoo;.f:I")
      (move-result-pseudo v0)
      (if-nez v0 :loop)
      (const v1 7)
      (sput v1 "LFoo;.x:I")
      (return-void)
    )
  )";
  test(code_str, code_str, 0, /* full_validation */ true,
       /* can_allocate_regs */ false, /* arg_types */ {});
}
