/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <string_view>
#include <tuple>

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "DexUtil.h"
#include "IRList.h"
#include "IROpcode.h"
#include "InsertSourceBlocks.h"
#include "KotlinStatelessLambdaSingletonRemovalPass.h"
#include "PassManager.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "Show.h"

namespace {
using ::testing::Contains;
using ::testing::IsNull;
using ::testing::Not;
using ::testing::NotNull;

class KotlinStatelessLambdaSingletonRemovalTest : public RedexIntegrationTest {
 protected:
  void set_root_method(std::string_view full_name) {
    auto* method = DexMethod::get_method(full_name)->as_def();
    ASSERT_NE(nullptr, method);
    method->rstate.set_root();
  }

  auto find_opcode(const ir_list::ConstInstructionIterable& ii,
                   IROpcode opcode) {
    return std::find_if(ii.begin(), ii.end(),
                        [opcode](const MethodItemEntry& mie) {
                          return mie.insn->opcode() == opcode;
                        });
  }

  void check_opcode_present(const IRCode* code, IROpcode opcode) {
    const auto ii = InstructionIterable(code);
    EXPECT_NE(find_opcode(ii, opcode), ii.end())
        << "Opcode " << SHOW(opcode) << " not found in " << SHOW(code);
  }

  void check_opcode_absent(const IRCode* code, IROpcode opcode) {
    const auto ii = InstructionIterable(code);
    EXPECT_EQ(find_opcode(ii, opcode), ii.end())
        << "Opcode " << SHOW(opcode) << " found in " << SHOW(code);
  }

  // Check that instructions for creating a new instance are used.
  void check_removal_result_new_instance(const IRCode* code,
                                         std::string_view lambda_name) {
    const auto ii = InstructionIterable(code);
    const auto new_instance_instruction = std::find_if(
        ii.begin(), ii.end(), [lambda_name](const MethodItemEntry& mie) {
          return mie.insn->opcode() == OPCODE_NEW_INSTANCE &&
                 mie.insn->get_type() == DexType::get_type(lambda_name);
        });
    ASSERT_NE(new_instance_instruction, ii.end())
        << "new-instance not found in " << SHOW(code);

    const auto move_pseudo_result_instruction =
        std::next(new_instance_instruction);
    ASSERT_EQ(move_pseudo_result_instruction->insn->opcode(),
              IOPCODE_MOVE_RESULT_PSEUDO_OBJECT)
        << "move-result-pseudo-object not following new-instance in "
        << SHOW(code);
    const auto result_reg = move_pseudo_result_instruction->insn->dest();

    const auto invoke_direct_instruction =
        std::next(move_pseudo_result_instruction);
    ASSERT_EQ(invoke_direct_instruction->insn->opcode(), OPCODE_INVOKE_DIRECT)
        << "invoke-direct not following move-result-pseudo-object in "
        << SHOW(code);
    ASSERT_EQ(invoke_direct_instruction->insn->srcs_size(), 1u)
        << "Sanity check: Unexpected number of sources for invoke-direct in "
        << SHOW(code);
    ASSERT_EQ(invoke_direct_instruction->insn->src(0), result_reg)
        << "invoke-direct following move-result-pseudo-object does not apply "
           "to the dest register of move-result-pseudo-object in "
        << SHOW(code);
    ASSERT_EQ(invoke_direct_instruction->insn->get_method()->get_class()->str(),
              lambda_name)
        << "invoke-direct following move-result-pseudo-object does not apply "
           "to "
        << lambda_name << " in " << SHOW(code);
    ASSERT_EQ(invoke_direct_instruction->insn->get_method()->get_name()->str(),
              "<init>")
        << "invoke-direct following move-result-pseudo-object does not call "
           "<init> in "
        << SHOW(code);
  }

  // Runs the pass under a keep rule for the INSTANCE field of the lambda in
  // `foo` and checks that the field and its uses survive, and that
  // `kotlin_lambda_with_kept_instance` counts the lambda, exactly when the
  // rule forbids deleting the field.
  void run_with_instance_field_rule(const std::string& keep_command,
                                    bool expect_kept) {
    constexpr std::string_view lambda_class_name =
        "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
    constexpr std::string_view root_method_name =
        "LKotlinStatelessLambdaSingletonRemoval;.foo:()V";
    constexpr std::string_view clinit_method_name =
        "LKotlinStatelessLambdaSingletonRemoval$foo$1;.<clinit>:()V";
    constexpr std::string_view singleton_field_name =
        "LKotlinStatelessLambdaSingletonRemoval$foo$1;.INSTANCE:"
        "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
    set_root_method(root_method_name);

    auto* lambda_class = type_class(DexType::make_type(lambda_class_name));
    ASSERT_THAT(lambda_class, NotNull());
    auto* singleton_field = DexField::get_field(singleton_field_name);
    ASSERT_THAT(singleton_field, NotNull());

    auto pg = process_and_get_proguard_config(
        stores[0].get_dexen(),
        keep_command +
            " class KotlinStatelessLambdaSingletonRemoval$foo$1 {"
            " static ** INSTANCE; }");
    // The rule keeps the field, not its class.
    ASSERT_TRUE(can_delete(lambda_class));
    ASSERT_TRUE(can_rename(lambda_class));
    ASSERT_EQ(can_delete(singleton_field->as_def()), !expect_kept);

    auto* root_code =
        DexMethod::get_method(root_method_name)->as_def()->get_code();
    auto* clinit_method = DexMethod::get_method(clinit_method_name)->as_def();

    KotlinStatelessLambdaSingletonRemovalPass pass;
    run_passes({&pass}, std::move(pg));

    if (expect_kept) {
      EXPECT_THAT(lambda_class->get_sfields(), Contains(singleton_field))
          << "Kept singleton field " << SHOW(singleton_field)
          << " is unexpectedly deleted from " << SHOW(lambda_class);
      check_opcode_present(root_code, OPCODE_SGET_OBJECT);
      check_opcode_present(clinit_method->get_code(), OPCODE_SPUT_OBJECT);
    } else {
      EXPECT_THAT(lambda_class->get_sfields(), Not(Contains(singleton_field)));
      check_removal_result_new_instance(root_code, lambda_class_name);
      check_opcode_absent(clinit_method->get_code(), OPCODE_SPUT_OBJECT);
    }

    const auto& metrics = pass_manager->get_pass_info()[0].metrics;
    const auto kept_metric = metrics.find("kotlin_lambda_with_kept_instance");
    ASSERT_NE(kept_metric, metrics.end());
    EXPECT_EQ(kept_metric->second, expect_kept ? 1 : 0);
  }
};

TEST_F(KotlinStatelessLambdaSingletonRemovalTest, LambdaSingletonIsRemoved) {
  auto scope = build_class_scope(stores);
  constexpr std::string_view lambda_class_name =
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
  constexpr std::string_view root_method_name =
      "LKotlinStatelessLambdaSingletonRemoval;.foo:()V";
  constexpr std::string_view clinit_method_name =
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;.<clinit>:()V";
  constexpr std::string_view singleton_field_name =
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;.INSTANCE:"
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
  set_root_method(root_method_name);

  auto* lambda_class = type_class(DexType::make_type(lambda_class_name));
  ASSERT_THAT(lambda_class, NotNull());
  lambda_class->set_deobfuscated_name(lambda_class_name);

  const auto* singleton_field = DexField::get_field(singleton_field_name);
  ASSERT_THAT(singleton_field, NotNull())
      << "Sanity check failed: singleton field not found";
  ASSERT_THAT(lambda_class->get_sfields(), Contains(singleton_field))
      << "Sanity check failed: singleton field not found in "
      << SHOW(lambda_class);

  auto* root_method = DexMethod::get_method(root_method_name)->as_def();
  auto* code_root = root_method->get_code();
  ASSERT_THAT(code_root, NotNull());
  check_opcode_present(code_root, OPCODE_SGET_OBJECT);

  auto* const clinit_method =
      DexMethod::get_method(clinit_method_name)->as_def();
  auto* code_clinit = clinit_method->get_code();
  ASSERT_THAT(code_clinit, NotNull());
  check_opcode_present(code_clinit, OPCODE_SPUT_OBJECT);

  auto* klr = new KotlinStatelessLambdaSingletonRemovalPass();
  std::vector<Pass*> passes{klr};
  run_passes(passes);

  check_opcode_absent(code_root, OPCODE_SGET_OBJECT);
  check_removal_result_new_instance(code_root, lambda_class_name);
  ASSERT_THAT(lambda_class->get_sfields(), Not(Contains(singleton_field)))
      << "Singleton field " << SHOW(singleton_field)
      << " is unexpectedly not deleted from " << SHOW(lambda_class);

  code_clinit = clinit_method->get_code();
  ASSERT_THAT(code_clinit, NotNull());
  check_opcode_absent(code_clinit, OPCODE_SPUT_OBJECT);
}

// A member rule keeps INSTANCE without keeping its class: code that finds the
// field by name, such as `getField("INSTANCE")`, must still find it.
TEST_F(KotlinStatelessLambdaSingletonRemovalTest, KeptInstanceField) {
  run_with_instance_field_rule("-keepclassmembers",
                               /* expect_kept */ true);
}

// Permission to rename the field does not imply permission to delete it.
TEST_F(KotlinStatelessLambdaSingletonRemovalTest,
       KeptInstanceFieldAllowObfuscation) {
  run_with_instance_field_rule("-keepclassmembers,allowobfuscation",
                               /* expect_kept */ true);
}

// A rule that allows shrinking permits deleting the field.
TEST_F(KotlinStatelessLambdaSingletonRemovalTest, InstanceFieldAllowShrinking) {
  run_with_instance_field_rule("-keepclassmembers,allowshrinking",
                               /* expect_kept */ false);
}

TEST_F(KotlinStatelessLambdaSingletonRemovalTest, NoEffectOnNamedClass) {
  auto scope = build_class_scope(stores);
  constexpr std::string_view class_name = "LKotlinInstanceRemovalNamedEquiv;";
  constexpr std::string_view root_method =
      "LKotlinInstanceRemovalNamedEquiv;.bar:()V";
  constexpr std::string_view clinit_method_name =
      "LKotlinInstanceRemovalNamedEquiv;.<clinit>:()V";
  constexpr std::string_view singleton_field_name =
      "LKotlinInstanceRemovalNamedEquiv;.INSTANCE:"
      "LKotlinInstanceRemovalNamedEquiv;";

  auto* lambda_class = type_class(DexType::make_type(class_name));
  ASSERT_THAT(lambda_class, NotNull());
  lambda_class->set_deobfuscated_name(class_name);
  const auto* singleton_field = DexField::get_field(singleton_field_name);
  ASSERT_THAT(singleton_field, NotNull())
      << "Sanity check: Singleton is unexpectedly not found";
  ASSERT_THAT(lambda_class->get_sfields(), Contains(singleton_field))
      << "Sanity check: Singleton is unexpectedly not found in "
      << SHOW(lambda_class);

  set_root_method(root_method);
  auto* y_method = DexMethod::get_method(root_method)->as_def();
  auto* codey = y_method->get_code();
  ASSERT_THAT(codey, NotNull());
  check_opcode_present(codey, OPCODE_SGET_OBJECT);

  auto* const clinit_method =
      DexMethod::get_method(clinit_method_name)->as_def();
  auto* code_clinit = clinit_method->get_code();
  ASSERT_THAT(code_clinit, NotNull());
  check_opcode_present(code_clinit, OPCODE_SPUT_OBJECT);

  auto* klr = new KotlinStatelessLambdaSingletonRemovalPass();
  std::vector<Pass*> passes{klr};
  run_passes(passes);

  check_opcode_present(codey, OPCODE_SGET_OBJECT);
  EXPECT_THAT(lambda_class->get_sfields(), Contains(singleton_field))
      << "Singleton field is unexpectedly deleted from " << SHOW(lambda_class);

  code_clinit = clinit_method->get_code();
  ASSERT_THAT(code_clinit, NotNull());
  check_opcode_present(code_clinit, OPCODE_SPUT_OBJECT);
}

class KotlinStatelessLambdaSingletonNoopTest
    : public KotlinStatelessLambdaSingletonRemovalTest,
      public ::testing::WithParamInterface<
          std::tuple<std::string_view, std::string_view>> {};

TEST_P(KotlinStatelessLambdaSingletonNoopTest, main) {
  auto scope = build_class_scope(stores);
  const auto& class_name = std::get<0>(GetParam());
  const auto& root_method_name = std::get<1>(GetParam());

  // Ensure that the class exists so there's errors like typo in class name.
  ASSERT_THAT(type_class(DexType::make_type(class_name)), NotNull())
      << "Class " << class_name << " not found";

  std::ostringstream singleton_field_name_ss;
  singleton_field_name_ss << class_name << ".INSTANCE:" << class_name;
  const auto singleton_field_name = singleton_field_name_ss.str();

  const auto* singleton_field = DexField::get_field(singleton_field_name);
  EXPECT_THAT(singleton_field, IsNull())
      << "Sanity check: Singleton is unexpectedly found";

  auto* const root_method = DexMethod::get_method(root_method_name)->as_def();
  ASSERT_THAT(root_method->get_code(), NotNull());
  const auto code_root_pre{*root_method->get_code()};

  auto* klr = new KotlinStatelessLambdaSingletonRemovalPass();
  std::vector<Pass*> passes{klr};
  run_passes(passes);

  ASSERT_THAT(root_method->get_code(), NotNull());
  const auto code_root_post{*root_method->get_code()};

  const auto pre_iterable = InstructionIterable(code_root_pre);
  const auto post_iterable = InstructionIterable(code_root_post);
  const auto equals =
      std::equal(pre_iterable.begin(), pre_iterable.end(),
                 post_iterable.begin(), post_iterable.end(),
                 [](const MethodItemEntry& a, const MethodItemEntry& b) {
                   EXPECT_EQ(a, b) << "Instructions do not equal";
                   return a == b;
                 });
  EXPECT_TRUE(equals)
      << "Instructions have unexpctedly changed after the pass.\nPre: "
      << SHOW(&code_root_pre) << "\nPost: " << SHOW(&code_root_post);
}

INSTANTIATE_TEST_SUITE_P(
    KotlinStatelessLambdaSingletonNoopTests,
    KotlinStatelessLambdaSingletonNoopTest,
    ::testing::ValuesIn(
        std::initializer_list<std::tuple<std::string_view, std::string_view>>{
            {"LKotlinStatefulLambda;", "LKotlinStatefulLambda;.foo:()V"},
            {"LKotlinAnonymousClassImplementingFunction$foo$addfn$1;",
             "LKotlinAnonymousClassImplementingFunction;.foo:()V"}}));

TEST_F(KotlinStatelessLambdaSingletonRemovalTest,
       SourceBlockCoverageAfterRemoval) {
  auto scope = build_class_scope(stores);
  constexpr std::string_view lambda_class_name =
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
  constexpr std::string_view root_method_name =
      "LKotlinStatelessLambdaSingletonRemoval;.foo:()V";
  set_root_method(root_method_name);

  for (auto* cls : scope) {
    cls->set_deobfuscated_name(cls->get_name()->str());
    for (auto* m : cls->get_all_methods()) {
      m->set_deobfuscated_name(show(m));
    }
  }

  auto* lambda_class = type_class(DexType::make_type(lambda_class_name));
  ASSERT_THAT(lambda_class, NotNull());

  auto* isbp = new InsertSourceBlocksPass();
  auto* klr = new KotlinStatelessLambdaSingletonRemovalPass();
  std::vector<Pass*> passes{isbp, klr};
  run_passes(passes);

  auto* root_method = DexMethod::get_method(root_method_name)->as_def();
  auto* code = root_method->get_code();
  ASSERT_THAT(code, NotNull());

  check_opcode_absent(code, OPCODE_SGET_OBJECT);

  cfg::ScopedCFG cfg{code};
  bool found_invoke = false;
  for (auto* block : cfg->blocks()) {
    for (auto it = block->begin(); it != block->end(); ++it) {
      if (it->type != MFLOW_OPCODE) {
        continue;
      }
      if (it->insn->opcode() != OPCODE_INVOKE_DIRECT) {
        continue;
      }
      auto* ref = it->insn->get_method();
      if (ref->get_name()->str() != "<init>" ||
          ref->get_class() != DexType::get_type(lambda_class_name)) {
        continue;
      }
      found_invoke = true;
      bool has_sb = false;
      for (auto prev = it; prev != block->begin();) {
        --prev;
        if (prev->type == MFLOW_SOURCE_BLOCK) {
          has_sb = true;
          break;
        }
        if (prev->type == MFLOW_OPCODE) {
          break;
        }
      }
      EXPECT_TRUE(has_sb)
          << "Missing source block before INVOKE_DIRECT <init> in block B"
          << block->id() << " - uncovered throw-delineated block\n"
          << SHOW(*cfg);
    }
  }
  EXPECT_TRUE(found_invoke) << "INVOKE_DIRECT <init> not found after pass";
}

TEST_F(KotlinStatelessLambdaSingletonRemovalTest,
       ThrowDelineatedCoverageAfterInvokeDirect) {
  auto scope = build_class_scope(stores);
  constexpr std::string_view lambda_class_name =
      "LKotlinStatelessLambdaSingletonRemoval$foo$1;";
  constexpr std::string_view root_method_name =
      "LKotlinStatelessLambdaSingletonRemoval;.foo:()V";
  set_root_method(root_method_name);

  for (auto* cls : scope) {
    cls->set_deobfuscated_name(cls->get_name()->str());
    for (auto* m : cls->get_all_methods()) {
      m->set_deobfuscated_name(show(m));
    }
  }

  auto* lambda_class = type_class(DexType::make_type(lambda_class_name));
  ASSERT_THAT(lambda_class, NotNull());

  auto* isbp = new InsertSourceBlocksPass();
  auto* klr = new KotlinStatelessLambdaSingletonRemovalPass();
  std::vector<Pass*> passes{isbp, klr};
  run_passes(passes);

  auto* root_method = DexMethod::get_method(root_method_name)->as_def();
  auto* code = root_method->get_code();
  ASSERT_THAT(code, NotNull());

  cfg::ScopedCFG cfg{code};
  bool found_invoke = false;
  for (auto* block : cfg->blocks()) {
    for (auto it = block->begin(); it != block->end(); ++it) {
      if (it->type != MFLOW_OPCODE) {
        continue;
      }
      if (it->insn->opcode() != OPCODE_INVOKE_DIRECT) {
        continue;
      }
      auto* ref = it->insn->get_method();
      if (ref->get_name()->str() != "<init>" ||
          ref->get_class() != DexType::get_type(lambda_class_name)) {
        continue;
      }
      found_invoke = true;
      bool has_sb_after = false;
      for (auto check_it = std::next(it); check_it != block->end();
           ++check_it) {
        if (check_it->type == MFLOW_SOURCE_BLOCK) {
          has_sb_after = true;
          break;
        }
        if (check_it->type == MFLOW_OPCODE) {
          break;
        }
      }
      EXPECT_TRUE(has_sb_after)
          << "Missing source block after INVOKE_DIRECT <init> in block B"
          << block->id() << " - uncovered throw-delineated segment\n"
          << SHOW(*cfg);
    }
  }
  EXPECT_TRUE(found_invoke) << "INVOKE_DIRECT <init> not found after pass";
}

} // namespace
