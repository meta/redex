/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <fstream>
#include <gtest/gtest.h>
#include <json/json.h>

#include "AccessMarking.h"
#include "Debug.h"
#include "IRCode.h"
#include "RedexTest.h"
#include "Show.h"

class AccessMarkingTest : public RedexIntegrationTest {};

namespace {

DexMethod* get_method_def(const std::string& name) {
  auto* method_ref = DexMethod::get_method(name);
  always_assert_log(method_ref != nullptr, "%s not found", name.c_str());
  return method_ref->as_def();
}

// The one invoke in `method`'s code.
IRInstruction* find_invoke(DexMethod* method) {
  for (const auto& mie : InstructionIterable(method->get_code())) {
    if (opcode::is_a_method_invoke(mie.insn->opcode())) {
      return mie.insn;
    }
  }
  return nullptr;
}

} // namespace

TEST_F(AccessMarkingTest, test_all) {
  std::vector<Pass*> passes = {
      new AccessMarkingPass(),
  };

  auto* config_file_env = std::getenv("config_file");
  always_assert_log(config_file_env,
                    "Config file must be specified to AccessMarkingTest.\n");

  std::ifstream config_file(config_file_env, std::ifstream::binary);
  Json::Value cfg;
  config_file >> cfg;

  run_passes(passes, nullptr, cfg);

  // Check finalization of fields

  std::string name;
  DexFieldRef* field_ref;
  DexField* field;

  name = "Lcom/facebook/redextest/TestClass;.finalizable:I";
  field_ref = DexField::get_field(name);
  ASSERT_TRUE(field_ref) << name << " not found.";
  field = field_ref->as_def();
  ASSERT_TRUE(field_ref) << name << " not a def.";
  ASSERT_TRUE(is_final(field)) << name << " not final.";

  name = "Lcom/facebook/redextest/TestClass;.not_finalizable:I";
  field_ref = DexField::get_field(name);
  ASSERT_TRUE(field_ref) << name << " not found.";
  field = field_ref->as_def();
  ASSERT_TRUE(field_ref) << name << " not a def.";
  ASSERT_FALSE(is_final(field)) << name << " final.";

  name = "Lcom/facebook/redextest/TestClass;.static_finalizable:I";
  field_ref = DexField::get_field(name);
  ASSERT_TRUE(field_ref) << name << " not found.";
  field = field_ref->as_def();
  ASSERT_TRUE(field_ref) << name << " not a def.";
  ASSERT_TRUE(is_final(field)) << name << " not final.";

  name = "Lcom/facebook/redextest/TestClass;.static_not_finalizable:I";
  field_ref = DexField::get_field(name);
  ASSERT_TRUE(field_ref) << name << " not found.";
  field = field_ref->as_def();
  ASSERT_TRUE(field_ref) << name << " not a def.";
  ASSERT_FALSE(is_final(field)) << name << " final.";

  name = "Lcom/facebook/redextest/TestClass;.static_not_finalizable2:I";
  field_ref = DexField::get_field(name);
  ASSERT_TRUE(field_ref) << name << " not found.";
  field = field_ref->as_def();
  ASSERT_TRUE(field_ref) << name << " not a def.";
  ASSERT_FALSE(is_final(field)) << name << " final.";
}

// A method marked no_optimizations keeps its code as written, so the method it
// calls stays accessible to its invoke-virtual instead of becoming private.
TEST_F(AccessMarkingTest, callee_of_no_optimizations_method_keeps_access) {
  auto* marked = get_method_def(
      "Lcom/facebook/redextest/NoOptimizationsCaller;.marked:()V");
  auto* callee = get_method_def(
      "Lcom/facebook/redextest/NoOptimizationsCaller;.callee:()V");
  marked->rstate.set_no_optimizations();

  std::vector<Pass*> passes = {new AccessMarkingPass()};
  run_passes(passes);

  EXPECT_TRUE(is_public(callee));
  EXPECT_TRUE(callee->is_virtual());
  auto* invoke = find_invoke(marked);
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_VIRTUAL) << show(invoke);
  EXPECT_EQ(invoke->get_method(), callee) << show(invoke);
}

// The same shape in a caller that is not marked: the callee becomes private
// and the call an invoke-direct.
TEST_F(AccessMarkingTest, callee_of_optimizable_method_becomes_private) {
  auto* caller =
      get_method_def("Lcom/facebook/redextest/OptimizableCaller;.caller:()V");
  auto* callee =
      get_method_def("Lcom/facebook/redextest/OptimizableCaller;.callee:()V");

  std::vector<Pass*> passes = {new AccessMarkingPass()};
  run_passes(passes);

  EXPECT_TRUE(is_private(callee));
  EXPECT_FALSE(callee->is_virtual());
  auto* invoke = find_invoke(caller);
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_DIRECT) << show(invoke);
  EXPECT_EQ(invoke->get_method(), callee) << show(invoke);
}
