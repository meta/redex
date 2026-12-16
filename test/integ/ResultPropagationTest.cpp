/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ControlFlow.h"
#include "DexInstruction.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "JarLoader.h"
#include "NoOptimizationsMatcher.h"
#include "RedexTest.h"
#include "Show.h"
#include "Trace.h"

#include "ResultPropagation.h"

std::optional<ParamIndex> find_return_param_index(cfg::ControlFlowGraph& cfg) {
  for (auto& mie : InstructionIterable(cfg)) {
    TRACE(RP, 2, "  %s", SHOW(mie.insn));
  }
  // find register that is being returned (if any)
  cfg.calculate_exit_block();
  auto* exit_block = cfg.exit_block();
  auto it = exit_block->rbegin();
  if (it == exit_block->rend() ||
      !opcode::is_a_return_value(it->insn->opcode())) {
    return std::nullopt;
  }
  auto return_reg = it->insn->src(0);
  TRACE(RP, 2, "  returns v%d", return_reg);
  // The propagated parameter either reaches the return via a move, or already
  // sits in the returned register. D8 coalesces the two when the input carries
  // no local variable debug info, leaving no move behind.
  auto src_reg = return_reg;
  ++it;
  if (it != exit_block->rend() && opcode::is_a_move(it->insn->opcode()) &&
      it->insn->dest() == return_reg) {
    src_reg = it->insn->src(0);
    TRACE(RP, 2, "  move v%d, v%d", it->insn->dest(), src_reg);
  }
  // let's see if it came from a unique load-param
  IRInstruction* load_param = nullptr;
  for (auto& mie : InstructionIterable(cfg)) {
    if (mie.insn->has_dest()) {
      if (mie.insn->dest() == src_reg) {
        if (opcode::is_a_load_param(mie.insn->opcode())) {
          load_param = mie.insn;
        } else {
          TRACE(RP, 2, "  move_reg clobbered");
          return std::nullopt;
        }
      }
    }
  }
  if (load_param != nullptr) {
    ParamIndex param_index = get_load_param_map(cfg).at(load_param);
    TRACE(RP, 2, "  found matching load-param %d", param_index);
    return param_index;
  } else {
    TRACE(RP, 2, "  did not find matching load-param");
    return std::nullopt;
  }
}

std::optional<ParamIndex> find_method_return_param_index(const char* name) {
  auto* method_ref = DexMethod::get_method(name);
  always_assert_log(method_ref != nullptr && method_ref->is_def(), "missing %s",
                    name);
  auto* code = method_ref->as_def()->get_code();
  code->build_cfg();
  auto return_param_index = find_return_param_index(code->cfg());
  code->clear_cfg();
  return return_param_index;
}

class ResultPropagationTest : public RedexIntegrationTest {};

TEST_F(ResultPropagationTest, useSwitch) {
  std::vector<Pass*> passes = {
      new ResultPropagationPass(),
  };

  run_passes(passes);

  int num_test_classes = 0;
  const char* test_class_prefix = "Lcom/facebook/redextest/ResultPropagation$";
  const char* test_method_prefix = "returns_";
  for (const auto& cls : *classes) {
    if (strncmp(cls->get_name()->c_str(), test_class_prefix,
                strlen(test_class_prefix)) == 0) {
      TRACE(RP, 1, "test class %s", cls->get_name()->c_str());
      num_test_classes++;
      int num_tests_in_class = 0;
      for (const auto& m : cls->get_vmethods()) {
        const auto* const method_name = m->get_name()->c_str();
        TRACE(RP, 1, " test method %s", method_name);
        EXPECT_EQ(strncmp(method_name, test_method_prefix,
                          strlen(test_method_prefix)),
                  0);
        const auto* const suffix = method_name + strlen(test_method_prefix);
        std::optional<ParamIndex> expected;
        if (strcmp(suffix, "none") != 0) {
          expected = atoi(suffix);
        }

        IRCode* code = m->get_code();
        code->build_cfg();
        auto actual = find_return_param_index(code->cfg());
        code->clear_cfg();
        if (expected) {
          EXPECT_TRUE(actual);
          EXPECT_EQ(*actual, *expected);
        } else {
          EXPECT_FALSE(actual);
        }
        num_tests_in_class++;
      }
      EXPECT_EQ(num_tests_in_class, 1);
    }
  }
  EXPECT_EQ(num_test_classes, 6);
}

// A framework method has implementations that are not in the input, so the
// result of a call to it need not be the argument that its in-input
// implementations return.
TEST_F(ResultPropagationTest, frameworkCallees) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));

  ResultPropagationPass pass;
  run_passes({&pass});

  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/IdentityProperty;.get:"
                "(Ljava/lang/Object;)Ljava/lang/Object;"),
            1);
  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/IdentityInvocationHandler;.invoke:"
                "(Ljava/lang/Object;Ljava/lang/reflect/Method;[Ljava/lang/"
                "Object;)Ljava/lang/Object;"),
            1);
  EXPECT_EQ(
      find_method_return_param_index(
          "Lcom/facebook/redextest/FrameworkCallers;.getProperty:"
          "(Landroid/util/Property;Ljava/lang/Object;)Ljava/lang/Object;"),
      std::nullopt);
  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/FrameworkCallers;.invokeHandler:"
                "(Ljava/lang/reflect/InvocationHandler;Ljava/lang/Object;)"
                "Ljava/lang/Object;"),
            std::nullopt);
}

// A call that may run a method marked `no_optimizations`, directly or as an
// override, keeps its result: the code that runs for such a method can differ
// from the code Redex sees. A call to the unmarked static `Identity.identity`
// still gets its result replaced by the argument.
TEST_F(ResultPropagationTest, noOptimizationsCallees) {
  // Uses the same `no_optimizations_blocklist` matcher as `redex-all`.
  keep_rules::process_no_optimizations_rules(
      /* no_optimizations_annos */ {},
      /* no_optimizations_blocklist */
      {"Lcom/facebook/redextest/Unoptimizable"}, build_class_scope(stores));

  ResultPropagationPass pass;
  run_passes({&pass});

  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/NoOptimizationsCallers;"
                ".callUnoptimizable:(Ljava/lang/Object;)Ljava/lang/Object;"),
            std::nullopt);
  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/NoOptimizationsCallers;"
                ".callOverridden:(Lcom/facebook/redextest/Overridden;"
                "Ljava/lang/Object;)Ljava/lang/Object;"),
            std::nullopt);
  EXPECT_EQ(find_method_return_param_index(
                "Lcom/facebook/redextest/NoOptimizationsCallers;"
                ".callOptimizable:(Ljava/lang/Object;)Ljava/lang/Object;"),
            0);
}
