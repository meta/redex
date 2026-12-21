/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <string>

#include <gtest/gtest.h>

#include "DexClass.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "KotlinLambdaDeduplicationPass.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Show.h"

namespace {

constexpr std::string_view kFirstLambda = "LKotlinLambdaDeduplication$first$1;";
constexpr std::string_view kSecondLambda =
    "LKotlinLambdaDeduplication$second$1;";

struct InstanceFieldRuleParam {
  std::string name;
  // The option and modifiers of a member rule for the lambdas' INSTANCE
  // fields, such as `-keepclassmembers,allowobfuscation`, or empty for no rule.
  std::string rule;
  // Whether the rule forbids renaming INSTANCE, so that the pass must leave
  // both lambdas alone; otherwise it deduplicates them.
  bool forbids_rename;
};

class KotlinLambdaDeduplicationTest
    : public RedexIntegrationTest,
      public ::testing::WithParamInterface<InstanceFieldRuleParam> {};

// Returns the field that the only sget-object of `method` reads.
DexFieldRef* get_read_field(std::string_view method) {
  auto* code = DexMethod::get_method(method)->as_def()->get_code();
  DexFieldRef* field = nullptr;
  for (const auto& mie : InstructionIterable(code)) {
    if (mie.insn->opcode() == OPCODE_SGET_OBJECT) {
      EXPECT_EQ(field, nullptr) << SHOW(code);
      field = mie.insn->get_field();
    }
  }
  EXPECT_NE(field, nullptr) << SHOW(code);
  return field;
}

} // namespace

// The pass gives the canonical lambda's INSTANCE field a new name. A keep rule
// that forbids renaming the field, such as
// `-keepclassmembers class * { static ** INSTANCE; }`, makes the pass leave
// both lambdas as they are, so `getField("INSTANCE")` still finds the field on
// each of them.
TEST_P(KotlinLambdaDeduplicationTest, KeepsInstanceFieldNameThatRulesKeep) {
  const auto& param = GetParam();
  const std::string instance = "INSTANCE";
  auto* first_field =
      DexField::get_field(std::string(kFirstLambda) + "." + instance + ":" +
                          std::string(kFirstLambda));
  auto* second_field =
      DexField::get_field(std::string(kSecondLambda) + "." + instance + ":" +
                          std::string(kSecondLambda));
  ASSERT_NE(first_field, nullptr);
  ASSERT_NE(second_field, nullptr);

  auto pg_config = process_and_get_proguard_config(
      stores[0].get_dexen(),
      param.rule.empty() ? std::string()
                         : param.rule +
                               " class KotlinLambdaDeduplication$* {"
                               " static ** INSTANCE; }");
  ASSERT_EQ(can_rename(first_field->as_def()), !param.forbids_rename);
  ASSERT_EQ(can_rename(second_field->as_def()), !param.forbids_rename);

  Json::Value json_config(Json::objectValue);
  json_config["redex"] = Json::objectValue;
  json_config["redex"]["passes"] = Json::arrayValue;
  json_config["redex"]["passes"].append("KotlinLambdaDeduplicationPass");
  json_config["KotlinLambdaDeduplicationPass"] = Json::objectValue;
  json_config["KotlinLambdaDeduplicationPass"]["min_duplicate_group_size"] = 2;

  KotlinLambdaDeduplicationPass pass;
  run_passes({&pass}, std::move(pg_config), json_config);

  auto* first_read = get_read_field(
      "LKotlinLambdaDeduplication;.first:()Lkotlin/jvm/functions/Function0;");
  auto* second_read = get_read_field(
      "LKotlinLambdaDeduplication;.second:()Lkotlin/jvm/functions/Function0;");
  if (param.forbids_rename) {
    EXPECT_EQ(first_field->get_name()->str(), instance);
    EXPECT_EQ(second_field->get_name()->str(), instance);
    EXPECT_EQ(first_read, first_field);
    EXPECT_EQ(second_read, second_field);
  } else {
    // One lambda is canonical; both methods read its renamed field.
    EXPECT_EQ(first_read, second_read);
    EXPECT_EQ(first_read->get_name()->str(),
              KotlinLambdaDeduplicationPass::kDedupedInstanceName);
  }
}

INSTANTIATE_TEST_SUITE_P(
    InstanceFieldRules,
    KotlinLambdaDeduplicationTest,
    ::testing::Values(
        InstanceFieldRuleParam{"NoRule", "", false},
        InstanceFieldRuleParam{"KeepClassMembersAllowObfuscation",
                               "-keepclassmembers,allowobfuscation", false},
        InstanceFieldRuleParam{"KeepClassMembers", "-keepclassmembers", true},
        InstanceFieldRuleParam{"KeepClassMembersAllowShrinking",
                               "-keepclassmembers,allowshrinking", true}),
    [](const ::testing::TestParamInfo<InstanceFieldRuleParam>& info) {
      return info.param.name;
    });
