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

class AccessMarkingTest : public RedexIntegrationTest {
 protected:
  void run_access_marking(
      std::unique_ptr<keep_rules::ProguardConfiguration> pg_config = nullptr) {
    std::vector<Pass*> passes = {
        new AccessMarkingPass(),
    };

    auto* config_file_env = std::getenv("config_file");
    always_assert_log(config_file_env,
                      "Config file must be specified to AccessMarkingTest.\n");

    std::ifstream config_file(config_file_env, std::ifstream::binary);
    Json::Value cfg;
    config_file >> cfg;

    run_passes(passes, std::move(pg_config), cfg);
  }
};

namespace {

DexMethod* get_method_def(const std::string& name) {
  auto* method_ref = DexMethod::get_method(name);
  always_assert_log(method_ref != nullptr, "%s not found", name.c_str());
  return method_ref->as_def();
}

// The one invoke in `method`'s code.
IRInstruction* find_invoke(DexMethod* method) {
  for (const auto& mie : InstructionIterable(method->get_code())) {
    if (opcode::is_an_invoke(mie.insn->opcode())) {
      return mie.insn;
    }
  }
  return nullptr;
}

} // namespace

TEST_F(AccessMarkingTest, test_all) {
  run_access_marking();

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

// A `-keep,allowobfuscation` rule lets Redex rename what it matches but still
// forbids making it final or private: ProGuard does that only when the rule
// adds `allowoptimization`, which Redex does not implement. Code may find such
// a member by reflection without its name, and a reflective write to an
// unwritten field that became final throws `IllegalAccessException`, as does
// a reflective call from another class to a method that became private.
TEST_F(AccessMarkingTest,
       keep_rules_with_allowobfuscation_forbid_final_and_private) {
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keep,allowobfuscation
      class com.facebook.redextest.KeptAllowObfuscation { *; }
  )");
  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_access_marking(std::move(pg_config));

  auto get_class = [](const std::string& cls) {
    auto* type = DexType::get_type("Lcom/facebook/redextest/" + cls + ";");
    EXPECT_NE(type, nullptr) << cls;
    return type == nullptr ? nullptr : type_class(type);
  };
  auto get_field = [](const std::string& cls, const std::string& name) {
    auto* ref = DexField::get_field("Lcom/facebook/redextest/" + cls + ";." +
                                    name + ":I");
    EXPECT_NE(ref, nullptr) << cls << "." << name;
    return ref == nullptr ? nullptr : ref->as_def();
  };
  auto get_method = [](const std::string& cls, const std::string& name) {
    auto* ref = DexMethod::get_method("Lcom/facebook/redextest/" + cls + ";." +
                                      name + ":()V");
    EXPECT_NE(ref, nullptr) << cls << "." << name;
    return ref == nullptr ? nullptr : ref->as_def();
  };

  auto* kept = get_class("KeptAllowObfuscation");
  ASSERT_NE(kept, nullptr);
  EXPECT_FALSE(is_final(kept));
  auto* kept_unwritten_static =
      get_field("KeptAllowObfuscation", "unwritten_static");
  ASSERT_NE(kept_unwritten_static, nullptr);
  EXPECT_FALSE(is_final(kept_unwritten_static));
  auto* kept_unwritten = get_field("KeptAllowObfuscation", "unwritten");
  ASSERT_NE(kept_unwritten, nullptr);
  EXPECT_FALSE(is_final(kept_unwritten));
  auto* kept_called = get_method("KeptAllowObfuscation", "called");
  ASSERT_NE(kept_called, nullptr);
  EXPECT_FALSE(is_final(kept_called));
  auto* kept_uncalled = get_method("KeptAllowObfuscation", "uncalled");
  ASSERT_NE(kept_uncalled, nullptr);
  EXPECT_FALSE(is_final(kept_uncalled));
  EXPECT_TRUE(is_public(kept_uncalled));

  // Without a keep rule, the same class and members change.
  auto* unkept = get_class("Unkept");
  ASSERT_NE(unkept, nullptr);
  EXPECT_TRUE(is_final(unkept));
  auto* unwritten_static = get_field("Unkept", "unwritten_static");
  ASSERT_NE(unwritten_static, nullptr);
  EXPECT_TRUE(is_final(unwritten_static));
  auto* unwritten = get_field("Unkept", "unwritten");
  ASSERT_NE(unwritten, nullptr);
  EXPECT_TRUE(is_final(unwritten));
  auto* called = get_method("Unkept", "called");
  ASSERT_NE(called, nullptr);
  EXPECT_TRUE(is_final(called));
  auto* uncalled = get_method("Unkept", "uncalled");
  ASSERT_NE(uncalled, nullptr);
  EXPECT_TRUE(is_private(uncalled));
}
