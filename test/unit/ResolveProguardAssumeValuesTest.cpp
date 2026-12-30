/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "ResolveProguardAssumeValues.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "TypeUtil.h"

// Exercises L32: the pass uses the values that the rules state, unchecked.
class ResolveProguardAssumeValuesTest : public RedexTest {

 public:
  DexClass* create_class_local(const char* class_name) {
    DexType* type = DexType::make_type(class_name);
    DexClass* cls = create_class(type, type::java_lang_Object(), {},
                                 ACC_PUBLIC | ACC_INTERFACE);
    return cls;
  }

  DexMethod* create_method(DexClass* cls,
                           const char* method_name,
                           DexAccessFlags access) {
    auto* proto =
        DexProto::make_proto(type::_boolean(), DexTypeList::make_type_list({}));
    DexMethod* method =
        DexMethod::make_method(cls->get_type(),
                               DexString::make_string(method_name), proto)
            ->make_concrete(access, false);
    method->set_code(std::make_unique<IRCode>(method, 1));
    cls->add_method(method);
    return method;
  }
};

void test(const std::string& code_str, const std::string& expected_str) {

  auto code = assembler::ircode_from_string(code_str);
  auto expected = assembler::ircode_from_string(expected_str);
  auto* code_ptr = code.get();
  code_ptr->build_cfg();
  ResolveProguardAssumeValuesPass::process_for_code(code_ptr->cfg());
  auto& cfg = code_ptr->cfg();
  std::cerr << "after:" << "\n" << SHOW(cfg);

  auto* expected_ptr = expected.get();
  expected_ptr->build_cfg();
  auto& expected_cfg = expected_ptr->cfg();
  std::cerr << "expected:" << "\n" << SHOW(expected_cfg);
  code_ptr->clear_cfg();
  expected_ptr->clear_cfg();

  EXPECT_EQ(assembler::to_s_expr(code.get()),
            assembler::to_s_expr(expected.get()));
}

TEST_F(ResolveProguardAssumeValuesTest, simple) {
  DexClass* classA = create_class_local("LCls;");
  DexMethod* method_a = create_method(classA, "max", ACC_PUBLIC | ACC_STATIC);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueBool;
  val.value.v = 1;
  g_redex->set_return_value(method_a, val);
  const auto& code_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max:()Z")
      (move-result v1)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max:()Z")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max:()Z")
      (const v1 1)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max:()Z")
      (const v1 1)
      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, simple_negative) {
  DexClass* classA = create_class_local("LCls;");
  DexMethod* method_a = create_method(classA, "max", ACC_PUBLIC | ACC_STATIC);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueBool;
  val.value.v = 0;
  g_redex->set_return_value(method_a, val);
  const auto& code_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max:()Z")
      (move-result v1)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max:()Z")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max:()Z")
      (const v1 0)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max:()Z")
      (const v1 0)
      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, simple_method_not_known) {
  DexClass* classA = create_class_local("LCls;");
  DexMethod* method_a = create_method(classA, "max", ACC_PUBLIC | ACC_STATIC);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueBool;
  val.value.v = 0;
  g_redex->set_return_value(method_a, val);
  const auto& code_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max_2:()Z")
      (move-result v1)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max_2:()Z")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (invoke-static () "LCls;.max_2:()Z")
      (move-result v1)
      (goto :end)
      (:true)
      (invoke-static () "LCls;.max_2:()Z")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, field_simple_bool) {
  DexClass* classA = create_class_local("LCls;");
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LCls;.f:J"));
  field->make_concrete(ACC_PUBLIC | ACC_STATIC,
                       DexEncodedValue::zero_for_type(field->get_type()));
  classA->add_field(field);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueBool;
  val.value.v = 1;
  g_redex->set_field_value(field, val);
  const auto& code_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (goto :end)
      (:true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (const v1 1)
      (goto :end)
      (:true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (const v1 1)
      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, field_simple_bool_with_no_rule) {
  DexClass* classA = create_class_local("LCls;");
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LCls;.f:J"));
  field->make_concrete(ACC_PUBLIC | ACC_STATIC,
                       DexEncodedValue::zero_for_type(field->get_type()));
  classA->add_field(field);
  const auto& code_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (goto :end)
      (:true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  const auto& expected_str = R"(
    (
      (const-wide v3 2)
      (const-wide v0 10)
      (if-ge v3 v0 :true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (goto :end)
      (:true)
      (sget-boolean "LCls;.f:J")
      (move-result v1)
      (:end)
      (return v1)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, method_null) {
  DexClass* classA = create_class_local("LCls;");
  auto* method = DexMethod::make_method("LCls;.config:()Ljava/lang/Object;")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(std::make_unique<IRCode>(method, 1));
  classA->add_method(method);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueNull;
  g_redex->set_return_value(method, val);
  const auto& code_str = R"(
    (
      (invoke-static () "LCls;.config:()Ljava/lang/Object;")
      (move-result-object v0)
      (return-object v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (invoke-static () "LCls;.config:()Ljava/lang/Object;")
      (const v0 0)
      (return-object v0)
    )
  )";
  test(code_str, expected_str);
}

TEST_F(ResolveProguardAssumeValuesTest, field_null) {
  DexClass* classA = create_class_local("LCls;");
  auto* field = dynamic_cast<DexField*>(
      DexField::make_field("LCls;.f:Ljava/lang/Object;"));
  field->make_concrete(ACC_PUBLIC | ACC_STATIC,
                       DexEncodedValue::zero_for_type(field->get_type()));
  classA->add_field(field);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueNull;
  g_redex->set_field_value(field, val);
  const auto& code_str = R"(
    (
      (sget-object "LCls;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )";
  const auto& expected_str = R"(
    (
      (sget-object "LCls;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (const v0 0)
      (return-object v0)
    )
  )";
  test(code_str, expected_str);
}

namespace {

// Runs the pass over `LCaller;.check:()Z`, which returns the result of
// `LCls;.isDebug:()Z`, under a `-assumevalues` rule that `isDebug()` returns
// false. Returns `check()`.
DexMethod* run_pass_on_caller(bool no_optimizations) {
  ClassCreator callee_creator(DexType::make_type("LCls;"));
  callee_creator.set_super(type::java_lang_Object());
  auto* is_debug = DexMethod::make_method("LCls;.isDebug:()Z")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                       assembler::ircode_from_string(R"((
                                         (const v0 1)
                                         (return v0)
                                       ))"),
                                       /* is_virtual */ false);
  callee_creator.add_method(is_debug);
  keep_rules::AssumeReturnValue val;
  val.value_type = keep_rules::AssumeReturnValue::ValueType::ValueBool;
  val.value.v = 0;
  g_redex->set_return_value(is_debug, val);

  ClassCreator caller_creator(DexType::make_type("LCaller;"));
  caller_creator.set_super(type::java_lang_Object());
  auto* check = DexMethod::make_method("LCaller;.check:()Z")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                    assembler::ircode_from_string(R"((
                                      (invoke-static () "LCls;.isDebug:()Z")
                                      (move-result v0)
                                      (return v0)
                                    ))"),
                                    /* is_virtual */ false);
  if (no_optimizations) {
    check->rstate.set_no_optimizations();
  }
  caller_creator.add_method(check);

  ResolveProguardAssumeValuesPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  DexStore store("classes");
  store.add_classes({callee_creator.create(), caller_creator.create()});
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  manager.run_passes(stores, config);
  return check;
}

} // namespace

TEST_F(ResolveProguardAssumeValuesTest, pass_replaces_result) {
  auto* check = run_pass_on_caller(/* no_optimizations */ false);
  auto expected = assembler::ircode_from_string(R"((
    (invoke-static () "LCls;.isDebug:()Z")
    (const v0 0)
    (return v0)
  ))");
  EXPECT_EQ(assembler::to_string(check->get_code()),
            assembler::to_string(expected.get()));
}

TEST_F(ResolveProguardAssumeValuesTest, pass_keeps_no_optimizations_method) {
  auto* check = run_pass_on_caller(/* no_optimizations */ true);
  auto expected = assembler::ircode_from_string(R"((
    (invoke-static () "LCls;.isDebug:()Z")
    (move-result v0)
    (return v0)
  ))");
  EXPECT_EQ(assembler::to_string(check->get_code()),
            assembler::to_string(expected.get()));
}
