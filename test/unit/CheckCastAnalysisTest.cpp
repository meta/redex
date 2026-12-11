/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "CheckCastAnalysis.h"
#include "CheckCastTransform.h"
#include "Creators.h"
#include "DexUtil.h"
#include "FrameworkApi.h"
#include "IRAssembler.h"
#include "IRTypeChecker.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"

struct CheckCastAnalysisTest : public RedexTest {
  CheckCastAnalysisTest() {
    // The tests need java.lang.Object to resolve to a DexClass to build a
    // proper scope.
    create_object_class();
    type_class(type::java_lang_Object())->set_external();
    if (type_class(type::java_lang_String()) == nullptr) {
      ClassCreator cc(type::java_lang_String());
      cc.set_super(type::java_lang_Object());
      cc.set_access(ACC_PUBLIC);
      cc.create();
    }
    type_class(type::java_lang_String())->set_external();
    auto* foo_cls = DexType::make_type("LFoo;");
    if (type_class(foo_cls) == nullptr) {
      ClassCreator cc(foo_cls);
      cc.set_super(type::java_lang_Object());
      cc.add_interface(DexType::make_type("LUnknownExternalInterface;"));
      cc.set_access(ACC_PUBLIC);
      cc.create();
    }
    auto* bar_cls = DexType::make_type("LBar;");
    if (type_class(bar_cls) == nullptr) {
      ClassCreator cc(bar_cls);
      cc.set_super(type::java_lang_Object());
      cc.set_access(ACC_PUBLIC);
      cc.create();
    }
  }
  static api::AndroidSDK create_empty_sdk() {
    return api::AndroidSDK(std::nullopt);
  }
};

TEST_F(CheckCastAnalysisTest, simple_string) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:()Ljava/lang/String;"
      (
        (const-string "S1")
        (move-result-pseudo-object v1)
        (check-cast v1 "Ljava/lang/String;")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = api::AndroidSDK::from_string(R"(
    Ljava/lang/String; 1 Ljava/lang/Object; 0 0 0
  )");
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "Ljava/lang/String;");
  EXPECT_EQ(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, new_instance) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:()LFoo;"
      (
        (new-instance "LFoo;")
        (move-result-pseudo-object v1)
        (check-cast v1 "LFoo;")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LFoo;");
  EXPECT_EQ(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, parameter) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LBar;)LBar;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LBar;");
  EXPECT_NE(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, array_parameter) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:([LBar;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "Ljava/lang/Object;")
        (move-result-pseudo-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "Ljava/lang/Object;");
  EXPECT_NE(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

// Every array is a Cloneable and a Serializable, at every API level, so casting
// one to either interface is redundant.
TEST_F(CheckCastAnalysisTest, array_to_cloneable_and_serializable) {
  for (const auto* name : {"Ljava/lang/Cloneable;", "Ljava/io/Serializable;"}) {
    auto* type = DexType::make_type(name);
    if (type_class(type) == nullptr) {
      ClassCreator cc(type);
      cc.set_super(type::java_lang_Object());
      cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
      cc.set_external();
      cc.create();
    }
  }
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:([LBar;[[I)V"
      (
        (load-param-object v1)
        (load-param-object v2)
        (check-cast v1 "Ljava/io/Serializable;")
        (move-result-pseudo-object v3)
        (invoke-static (v3) "LFoo;.keep:(Ljava/io/Serializable;)V")
        (check-cast v2 "Ljava/lang/Cloneable;")
        (move-result-pseudo-object v4)
        (invoke-static (v4) "LFoo;.keep:(Ljava/lang/Cloneable;)V")
        (check-cast v2 "[Ljava/lang/Cloneable;")
        (move-result-pseudo-object v5)
        (invoke-static (v5) "LFoo;.keep:([Ljava/lang/Cloneable;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = api::AndroidSDK::from_string(R"(
    Ljava/lang/Cloneable; 1537 Ljava/lang/Object; 0 0 0
    Ljava/io/Serializable; 1537 Ljava/lang/Object; 0 0 0
  )");
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 3);
  for (const auto& replacement : replacements) {
    EXPECT_NE(replacement.replacement_insn, std::nullopt);
  }
  // The code without the casts is still well typed.
  check_casts::impl::apply(method->get_code()->cfg(), replacements);
  IRTypeChecker checker(method);
  checker.run();
  EXPECT_TRUE(checker.good()) << checker.what();
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, this_parameter) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LBar;)LFoo;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v0 "LFoo;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LFoo;");
  EXPECT_EQ(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, get_field) {

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:()LBar;"
      (
        (iget-object v0 "LFoo;.b:LBar;")
        (move-result-pseudo-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v2)
        (return-object v2)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config{.weaken = false};
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LBar;");
  EXPECT_NE(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);

  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, weaken_disabled) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config{.weaken = false};
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 0);
  method->get_code()->clear_cfg();
}

// Exercises L05: returning Object needs no cast to Bar, even if it could fail.
TEST_F(CheckCastAnalysisTest, weaken_replace) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LBar;");
  EXPECT_NE(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

// Exercises L05: the return type needs only B, so a B that is not a C can pass.
TEST_F(CheckCastAnalysisTest, weaken) {
  auto* a_type = DexType::make_type("LA;");
  auto* b_type = DexType::make_type("LB;");
  auto* c_type = DexType::make_type("LC;");
  ClassCreator a_creator(a_type);
  a_creator.set_super(type::java_lang_Object());
  ClassCreator b_creator(b_type);
  b_creator.set_super(a_type);
  ClassCreator c_creator(c_type);
  c_creator.set_super(b_type);
  a_creator.create();
  b_creator.create();
  c_creator.create();

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LA;)LB;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LC;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LC;");
  EXPECT_EQ(it->replacement_insn, std::nullopt);
  EXPECT_NE(it->replacement_type, std::nullopt);
  EXPECT_EQ(*it->replacement_type, b_type);
  method->get_code()->clear_cfg();
}

// K and J both extend I, but a K need not be a J, so a cast to J could throw
// where the cast to K did not. The verifier accepts the K as the returned J
// because J is an interface (JVMS 4.10.1.2).
TEST_F(CheckCastAnalysisTest, do_not_weaken_interface_to_unrelated_interface) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  auto* j_type = DexType::make_type("LJ;");
  ClassCreator j_creator(j_type);
  j_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.set_super(type::java_lang_Object());
  j_creator.add_interface(i_type);
  auto* k_type = DexType::make_type("LK;");
  ClassCreator k_creator(k_type);
  k_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  k_creator.set_super(type::java_lang_Object());
  k_creator.add_interface(i_type);
  i_creator.create();
  j_creator.create();
  k_creator.create();

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LI;)LJ;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LK;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_TRUE(replacements.empty());
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, weaken_interface_to_interface) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  auto* j_type = DexType::make_type("LJ;");
  ClassCreator j_creator(j_type);
  j_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.set_super(type::java_lang_Object());
  j_creator.add_interface(i_type);
  auto* k_type = DexType::make_type("LK;");
  ClassCreator k_creator(k_type);
  k_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  k_creator.set_super(type::java_lang_Object());
  k_creator.add_interface(j_type);
  i_creator.create();
  j_creator.create();
  k_creator.create();

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LI;)LJ;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LK;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LK;");
  EXPECT_EQ(it->replacement_insn, std::nullopt);
  EXPECT_NE(it->replacement_type, std::nullopt);
  EXPECT_EQ(*it->replacement_type, j_type);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, weaken_replace_class_to_interface) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());

  auto* a_type = DexType::make_type("LA;");
  auto* b_type = DexType::make_type("LB;");
  ClassCreator a_creator(a_type);
  a_creator.set_super(type::java_lang_Object());
  a_creator.add_interface(i_type);
  ClassCreator b_creator(b_type);
  b_creator.set_super(a_type);
  b_creator.add_interface(i_type);
  i_creator.create();
  a_creator.create();
  b_creator.create();

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LA;)LI;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LB;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 1);
  auto it = replacements.begin();
  auto* insn = it->insn;
  EXPECT_EQ(insn->opcode(), OPCODE_CHECK_CAST);
  EXPECT_EQ(insn->get_type()->get_name()->str(), "LB;");
  EXPECT_NE(it->replacement_insn, std::nullopt);
  EXPECT_EQ(it->replacement_type, std::nullopt);
  method->get_code()->clear_cfg();
}

TEST_F(CheckCastAnalysisTest, do_not_weaken_class_to_interface) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());

  auto* a_type = DexType::make_type("LA;");
  auto* b_type = DexType::make_type("LB;");
  ClassCreator a_creator(a_type);
  a_creator.set_super(type::java_lang_Object());
  ClassCreator b_creator(b_type);
  b_creator.set_super(a_type);
  b_creator.add_interface(i_type);
  i_creator.create();
  a_creator.create();
  b_creator.create();

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LA;)LI;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LB;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 0);
}

TEST_F(CheckCastAnalysisTest, external) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:()LUnknownExternalInterface;"
      (
        (new-instance "LFoo;")
        (move-result-pseudo-object v1)
        (check-cast v1 "LUnknownExternalInterface;")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), 0);
}

namespace {

std::tuple<DexType*, DexType*, DexType*, DexType*> create_chain_of_four() {
  auto create_class = [](const char* t_name, DexType* super_type,
                         bool external) {
    auto* t_type = DexType::make_type(t_name);
    ClassCreator t_creator(t_type);
    t_creator.set_super(super_type);
    if (external) {
      t_creator.set_external();
    }
    t_creator.create();
    return t_type;
  };

  auto* t1_type = create_class("LT1;", type::java_lang_Object(), true);
  auto* t2_type = create_class("LT2;", t1_type, true);
  auto* t3_type = create_class("LT3;", t2_type, true);
  auto* t4_type = create_class("LT4;", t3_type, false);

  return std::make_tuple(t1_type, t2_type, t3_type, t4_type);
}

} // namespace

class CheckCastAnalysisSDKTest
    : public RedexTest,
      public testing::WithParamInterface<
          std::tuple<const char*, const char*, bool>> {};

TEST_P(CheckCastAnalysisSDKTest, parameter) {
  [[maybe_unused]] auto [t1_type, t2_type, t3_type, t4_type] =
      create_chain_of_four();

  auto api = api::AndroidSDK::from_string(std::get<1>(GetParam()));

  auto* method = assembler::method_from_string(R"(
    (method (public) "LFoo;.bar:(LT3;)LT1;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LT1;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  if (std::get<2>(GetParam())) {
    ASSERT_EQ(replacements.size(), 1);
    auto& rep = replacements[0];
    EXPECT_EQ(rep.insn->opcode(), OPCODE_CHECK_CAST);
    ASSERT_TRUE(rep.replacement_insn);
    EXPECT_EQ((*rep.replacement_insn)->opcode(), OPCODE_MOVE_OBJECT);
    EXPECT_EQ(rep.replacement_type, std::nullopt);
  } else {
    EXPECT_EQ(replacements.size(), 0);
  }
  method->get_code()->clear_cfg();
}

INSTANTIATE_TEST_SUITE_P(SDKCombinations,
                         CheckCastAnalysisSDKTest,
                         testing::Values(std::make_tuple("Full_Chain",
                                                         R"(
    LT1; 1 Ljava/lang/Object; 0 0 0
    LT2; 1 LT1; 0 0 0
    LT3; 1 LT2; 0 0 0
  )",
                                                         true),
                                         std::make_tuple("Hierarchy_Bypass",
                                                         R"(
    LT1; 1 Ljava/lang/Object; 0 0 0
    LT2; 1 LT1; 0 0 0
    LT3; 1 LT1; 0 0 0
  )",
                                                         true),
                                         std::make_tuple("Source_Not_In_SDK",
                                                         R"(
    LT1; 1 Ljava/lang/Object; 0 0 0
    LT2; 1 LT1; 0 0 0
  )",
                                                         false),
                                         std::make_tuple("SDK_Not_Related",
                                                         R"(
    LT1; 1 Ljava/lang/Object; 0 0 0
    LT2; 1 Ljava/lang/Object; 0 0 0
    LT3; 1 LT2; 0 0 0
  )",
                                                         false)),
                         [](const auto& info) {
                           return std::get<0>(info.param);
                         });

// A method handle call needs its argument to have the type that the call
// site's prototype gives it, so the cast stays.
TEST_F(CheckCastAnalysisTest, method_handle_call_argument) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v2)
        (invoke-polymorphic (v0 v2) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LBar;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  EXPECT_TRUE(analysis.collect_redundant_checks_replacement().empty());
  method->get_code()->clear_cfg();
}

// A method handle call needs its receiver to be a `MethodHandle`, so the cast
// stays.
TEST_F(CheckCastAnalysisTest, method_handle_call_receiver) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (check-cast v0 "Ljava/lang/invoke/MethodHandle;")
        (move-result-pseudo-object v1)
        (invoke-polymorphic (v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  EXPECT_TRUE(analysis.collect_redundant_checks_replacement().empty());
  method->get_code()->clear_cfg();
}

// A call through a call site needs its argument to have the type that the call
// site's method type gives it, so the cast stays.
TEST_F(CheckCastAnalysisTest, call_site_argument) {
  // The `invoke-static` becomes an `invoke-custom`.
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/Object;)V"
      (
        (load-param-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v2)
        (invoke-static (v2) "LFoo;.placeholder:(LBar;)V")
        (return-void)
      )
    )
  )");
  redex::make_invoke_custom(method->get_code(), "run", "(LBar;)V");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  EXPECT_TRUE(analysis.collect_redundant_checks_replacement().empty());
  method->get_code()->clear_cfg();
}

// package p: public class Child extends Base {}
//            class Base implements I, J {}  // not public
// A cast in q.Caller may not name p.Base, even where it meets every demand.
TEST_F(CheckCastAnalysisTest, do_not_weaken_to_inaccessible_class) {
  std::vector<DexType*> interfaces;
  for (const auto* name : {"Lp/I;", "Lp/J;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_super(type::java_lang_Object());
    interfaces.push_back(creator.create()->get_type());
  }
  ClassCreator base_creator(DexType::make_type("Lp/Base;"));
  base_creator.set_access(DexAccessFlags(0));
  base_creator.set_super(type::java_lang_Object());
  for (auto* t : interfaces) {
    base_creator.add_interface(t);
  }
  auto* base = base_creator.create()->get_type();
  ClassCreator child_creator(DexType::make_type("Lp/Child;"));
  child_creator.set_access(ACC_PUBLIC);
  child_creator.set_super(base);
  child_creator.create();
  for (const auto& uses : {std::string(R"(
        (invoke-static (v1) "Lp/Sink;.i:(Lp/I;)V")
        (invoke-static (v1) "Lp/Sink;.j:(Lp/J;)V")
      )"),
                           std::string(R"(
        (invoke-static (v1) "Lp/Sink;.base:(Lp/Base;)V")
      )")}) {
    auto* method = assembler::method_from_string(R"(
      (method (public static) "Lq/Caller;.call:(Ljava/lang/Object;)V"
        (
          (load-param-object v0)
          (check-cast v0 "Lp/Child;")
          (move-result-pseudo-object v1)
          )" + uses + R"(
          (return-void)
        )
      )
    )");
    method->get_code()->build_cfg();
    check_casts::CheckCastConfig config;
    auto api = create_empty_sdk();
    auto analysis =
        check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
    auto replacements = analysis.collect_redundant_checks_replacement();
    // The cast stays as it is.
    EXPECT_TRUE(replacements.empty()) << uses;
    method->get_code()->clear_cfg();
  }
}

// package p: public interface J extends H {}
//            interface H {}  // not public, and not in the input
// The cast to J's result is passed as an H. A cast in q.Caller to H would
// throw IllegalAccessError, and nothing shows that it may name H.
TEST_F(CheckCastAnalysisTest, do_not_weaken_to_class_redex_does_not_see) {
  auto* h = DexType::make_type("Lp/HMissing;");
  ClassCreator j_creator(DexType::make_type("Lp/JPublic;"));
  j_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.set_super(type::java_lang_Object());
  j_creator.add_interface(h);
  j_creator.create();
  auto* method = assembler::method_from_string(R"(
    (method (public static) "Lq/Caller;.call:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (check-cast v0 "Lp/JPublic;")
        (move-result-pseudo-object v1)
        (invoke-static (v1) "Lp/Api;.take:(Lp/HMissing;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();
  // The cast stays as it is.
  EXPECT_TRUE(replacements.empty());
  method->get_code()->clear_cfg();
}

// The verifier accepts any reference for the I parameter (JVMS 4.10.1.2), so a
// cast to I could throw for a J that is no I.
TEST_F(CheckCastAnalysisTest, do_not_weaken_to_unrelated_interface_parameter) {
  for (const auto* name : {"LI;", "LJ;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_super(type::java_lang_Object());
    creator.create();
  }
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.lenient:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (check-cast v0 "LJ;")
        (move-result-pseudo-object v1)
        (invoke-static (v1) "LFoo;.sink:(LI;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_TRUE(replacements.empty());
  method->get_code()->clear_cfg();
}

// class Base implements Cloneable, Serializable {}
// class Child extends Base {}
//
// The result of a cast to Child[][] is passed as a Cloneable[] and a
// Serializable[], as any array of arrays may be. A Base[] would meet both
// demands, but a Child[][] is no Base[]; the cast is weakened to Base[][].
TEST_F(CheckCastAnalysisTest, weaken_array_keeps_its_rank) {
  std::vector<DexType*> interfaces;
  for (const auto* name : {"Ljava/lang/Cloneable;", "Ljava/io/Serializable;"}) {
    auto* t = DexType::make_type(name);
    if (type_class(t) == nullptr) {
      ClassCreator creator(t);
      creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
      creator.set_super(type::java_lang_Object());
      creator.create();
    }
    interfaces.push_back(t);
  }
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  for (auto* t : interfaces) {
    base_creator.add_interface(t);
  }
  auto* base = base_creator.create()->get_type();
  ClassCreator child_creator(DexType::make_type("LChild;"));
  child_creator.set_super(base);
  child_creator.create();
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.rank:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (check-cast v0 "[[LChild;")
        (move-result-pseudo-object v1)
        (invoke-static (v1) "LFoo;.sinkC:([Ljava/lang/Cloneable;)V")
        (invoke-static (v1) "LFoo;.sinkS:([Ljava/io/Serializable;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  ASSERT_EQ(replacements.size(), 1);
  ASSERT_TRUE(replacements[0].replacement_type);
  EXPECT_EQ(*replacements[0].replacement_type, type::make_array_type(base, 2));
  method->get_code()->clear_cfg();
}

// A handler can stay after its throwing instructions are gone; the analysis
// of merges skips it.
TEST_F(CheckCastAnalysisTest, cast_merged_in_method_with_dead_handler) {
  if (type_class(type::java_lang_Object()) == nullptr) {
    ClassCreator object_creator(type::java_lang_Object());
    object_creator.set_external();
    object_creator.create();
  }
  ClassCreator i_creator(DexType::make_type("LDeadI;"));
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.set_super(type::java_lang_Object());
  auto* i_type = i_creator.create()->get_type();
  for (const auto* name : {"LDeadC;", "LDeadD;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_interface(i_type);
    creator.create();
  }
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.dead:(Z[LDeadC;[LDeadD;)V"
      (
        (load-param v5)
        (load-param-object v6)
        (load-param-object v7)
        (.try_start a)
        (invoke-static () "LFoo;.empty:()V")
        (.try_end a)
        (move-object v0 v7)
        (if-eqz v5 :join)
        (check-cast v6 "[LDeadI;")
        (move-result-pseudo-object v0)
        (:join)
        (invoke-static (v0) "LFoo;.sink:([LDeadI;)V")
        (return-void)
        (.catch (a))
        (move-exception v4)
        (invoke-static (v4 v0) "LFoo;.consume:(Ljava/lang/Throwable;[LDeadI;)V")
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
        mie.insn->get_method()->get_name()->str() == "empty") {
      cfg.remove_insn(cfg.find_insn(mie.insn));
      break;
    }
  }
  check_casts::CheckCastConfig config;
  auto api = create_empty_sdk();
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_TRUE(replacements.empty());
  method->get_code()->clear_cfg();
}

namespace {

// Today, `MediaMetadataRetriever` implements `AutoCloseable` (since API 29),
// and an app class extends it.
void create_retriever_classes() {
  auto* auto_closeable = DexType::make_type("Ljava/lang/AutoCloseable;");
  {
    ClassCreator cc(auto_closeable);
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    cc.set_external();
    cc.create();
  }
  auto* retriever =
      DexType::make_type("Landroid/media/MediaMetadataRetriever;");
  {
    ClassCreator cc(retriever);
    cc.set_super(type::java_lang_Object());
    cc.add_interface(auto_closeable);
    cc.set_access(ACC_PUBLIC);
    cc.set_external();
    cc.create();
  }
  {
    ClassCreator cc(DexType::make_type("LAppRetriever;"));
    cc.set_super(retriever);
    cc.set_access(ACC_PUBLIC);
    cc.create();
  }
}

} // namespace

// Parameters: name, the class instantiated, the min-SDK description, and
// whether the cast is removed.
class CheckCastAnalysisInterfaceSDKTest
    : public RedexTest,
      public testing::WithParamInterface<
          std::tuple<const char*, const char*, const char*, bool>> {};

//   try {
//     ((AutoCloseable) new <class>()).close();
//     return false;
//   } catch (ClassCastException e) {
//     return true;
//   }
//
// The cast may only go when it succeeds on every version from the min SDK on;
// where it fails, the handler observes the ClassCastException.
TEST_P(CheckCastAnalysisInterfaceSDKTest, parameter) {
  create_retriever_classes();
  std::string cls = std::get<1>(GetParam());
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.close:()Z"
      (
        (new-instance ")" + cls + R"(")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) ")" + cls + R"(.<init>:()V")
        (.try_start a)
        (check-cast v0 "Ljava/lang/AutoCloseable;")
        (move-result-pseudo-object v0)
        (invoke-interface (v0) "Ljava/lang/AutoCloseable;.close:()V")
        (.try_end a)
        (const v1 0)
        (return v1)
        (.catch (a) "Ljava/lang/ClassCastException;")
        (const v1 1)
        (return v1)
      )
    )
  )");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto api = api::AndroidSDK::from_string(std::get<2>(GetParam()));
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto replacements = analysis.collect_redundant_checks_replacement();

  EXPECT_EQ(replacements.size(), std::get<3>(GetParam()) ? 1 : 0);
  method->get_code()->clear_cfg();
}

INSTANTIATE_TEST_SUITE_P(
    SDKCombinations,
    CheckCastAnalysisInterfaceSDKTest,
    testing::Values(
        // As in API 28.
        std::make_tuple("Interface_Added_Later",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 0 0 0
  )",
                        false),
        // As in API 29.
        std::make_tuple("Interface_Present",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
  )",
                        true),
        std::make_tuple("Class_Added_Later",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
  )",
                        false),
        std::make_tuple("Interface_Of_A_Superclass_Removed_Later",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/BaseRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
    Landroid/media/MediaMetadataRetriever; 1 Landroid/media/BaseRetriever; 0 0 0
  )",
                        true),
        std::make_tuple("Superinterface_Present",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Ljava/io/Closeable; 1537 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/io/Closeable;
  )",
                        true),
        std::make_tuple("Superinterface_Added_Later",
                        "Landroid/media/MediaMetadataRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Ljava/io/Closeable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/io/Closeable;
  )",
                        false),
        std::make_tuple("App_Subclass_Interface_Added_Later",
                        "LAppRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 0 0 0
  )",
                        false),
        std::make_tuple("App_Subclass_Interface_Present",
                        "LAppRetriever;",
                        R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
  )",
                        true)),
    [](const auto& info) { return std::get<0>(info.param); });

namespace {

// Counts the casts CheckCastAnalysis removes from a method that casts its
// parameter of `param_type` to `cast_type` and returns it, at the min SDK `api`
// describes.
size_t removed_casts_of_param(const std::string& param_type,
                              const std::string& cast_type,
                              const api::AndroidSDK& api) {
  auto* method = assembler::method_from_string(
      "(method (public static) \"LFoo;.cast:(" + param_type + ")" + cast_type +
      "\" ((load-param-object v0) (check-cast v0 \"" + cast_type +
      "\") (move-result-pseudo-object v1) (return-object v1)))");
  method->get_code()->build_cfg();
  check_casts::CheckCastConfig config;
  auto analysis =
      check_casts::impl::CheckCastAnalysis::forMethod(config, method, api);
  auto removed = analysis.collect_redundant_checks_replacement().size();
  method->get_code()->clear_cfg();
  return removed;
}

} // namespace

// Arrays of a class are arrays of its interfaces only where the class
// implements them: here, as in API 28, it does not yet.
TEST_F(CheckCastAnalysisTest, array_of_class_whose_interface_came_later) {
  create_retriever_classes();
  auto api_28 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 0 0 0
  )");
  EXPECT_EQ(removed_casts_of_param("[Landroid/media/MediaMetadataRetriever;",
                                   "[Ljava/lang/AutoCloseable;", api_28),
            0);
}

// `Closeable` extends `AutoCloseable` only since API 19.
TEST_F(CheckCastAnalysisTest, interface_whose_superinterface_came_later) {
  auto* auto_closeable = DexType::make_type("Ljava/lang/AutoCloseable;");
  {
    ClassCreator cc(auto_closeable);
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    cc.set_external();
    cc.create();
  }
  {
    ClassCreator cc(DexType::make_type("Ljava/io/Closeable;"));
    cc.set_super(type::java_lang_Object());
    cc.add_interface(auto_closeable);
    cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    cc.set_external();
    cc.create();
  }
  auto api_18 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Ljava/io/Closeable; 1537 Ljava/lang/Object; 0 0 0
  )");
  auto api_19 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Ljava/io/Closeable; 1537 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
  )");
  EXPECT_EQ(removed_casts_of_param("Ljava/io/Closeable;",
                                   "Ljava/lang/AutoCloseable;", api_18),
            0);
  EXPECT_EQ(removed_casts_of_param("Ljava/io/Closeable;",
                                   "Ljava/lang/AutoCloseable;", api_19),
            1);
}
