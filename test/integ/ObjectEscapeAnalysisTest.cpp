/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <gtest/gtest.h>
#include <json/json.h>
#include <limits>
#include <memory>
#include <string>
#include <vector>

#include "BaselineProfile.h"
#include "BranchPrefixHoistingPass.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "Debug.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRList.h"
#include "IROpcode.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "NoOptimizationsMatcher.h"
#include "ObjectEscapeAnalysis.h"
#include "ObjectEscapeAnalysisImpl.h"
#include "RedexTest.h"
#include "TypeUtil.h"
#include "Walkers.h"

class ObjectEscapeAnalysisTest : public RedexIntegrationTest {
 public:
  ObjectEscapeAnalysisTest() {
    // The tests need java.lang.Object to resolve to a DexClass to build a
    // proper scope.
    create_object_class();

    auto* object_ctor = method::java_lang_Object_ctor();
    object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    object_ctor->set_external();
    type_class(type::java_lang_Object())->add_method(object_ctor);
    type_class(type::java_lang_Object())->set_external();
  }

  void run() {
    auto* config_file_env = std::getenv("config_file");
    always_assert_log(
        config_file_env,
        "Config file must be specified to ObjectEscapeAnalysisTest.\n");

    std::ifstream config_file(config_file_env, std::ifstream::binary);
    Json::Value cfg;
    config_file >> cfg;

    std::vector<Pass*> passes = {
        new BranchPrefixHoistingPass(),
        new ObjectEscapeAnalysisPass(/* register_plugins */ false),
    };

    run_passes(passes, nullptr, cfg);
  }

  sparta::s_expr get_s_expr(const char* method_name) {
    auto* method = DexMethod::get_method(method_name);
    always_assert(method);
    always_assert(method->is_def());
    auto* code = method->as_def()->get_code();
    always_assert(code);
    for (auto ii = code->begin(); ii != code->end();) {
      if (ii->type == MFLOW_DEBUG || ii->type == MFLOW_POSITION) {
        ii = code->erase(ii);
      } else {
        ii++;
      }
    }
    return assembler::to_s_expr(code);
  }

  bool contains_invoke(const char* method_name) {
    auto* method = DexMethod::get_method(method_name);
    always_assert(method);
    always_assert(method->is_def());
    auto* code = method->as_def()->get_code();
    always_assert(code);
    for (auto& mie : InstructionIterable(code)) {
      if (opcode::is_a_method_invoke(mie.insn->opcode())) {
        return true;
      }
    }
    return false;
  }
};

TEST_F(ObjectEscapeAnalysisTest, reduceTo42A) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42A:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const-string "inlinable side effect")
      (move-result-pseudo-object v8)
      (sput-object v8 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.Foo:Ljava/lang/String;")

      (const-string "another inlinable side effect")
      (move-result-pseudo-object v4)
      (sput-object v4 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.Foo:Ljava/lang/String;")

      (const-string "yet another inlinable side effect")
      (move-result-pseudo-object v6)
      (sput-object v6 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.Foo:Ljava/lang/String;")

      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42B) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42B:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42C) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42C:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v2 42)
      (return v2)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithManyBuilders) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithManyBuilders:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v4 42)
      (return v4)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42D) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42D:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithOverrides) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithOverrides:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithOverrides2) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithOverrides2:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v2 42)
      (return v2)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithInvokeSuper) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithInvokeSuper:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, doNotReduceTo42A) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.doNotReduceTo42A:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$G;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$G;.<init>:()V")
      (invoke-virtual (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$G;.getX:()I")
      (move-result v1)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, doNotReduceTo42B) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.doNotReduceTo42B:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$H;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$H;.<init>:()V")
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$G;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1 v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$G;.<init>:(Lcom/facebook/redextest/ObjectEscapeAnalysisTest$H;)V")
      (invoke-virtual (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$H;.getX:()I")
      (move-result v2)
      (return v2)
   )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, optionalReduceTo42) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceTo42:(Z)I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v2)
      (if-eqz v2 :L1)
      (const v1 42)
      (:L0)
      (return v1)
      (:L1)
      (const v1 0)
      (goto :L0)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, optionalReduceTo42Alt) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceTo42Alt:(Z)I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v2)
      (if-eqz v2 :L1)
      (const v1 42)
      (:L0)
      (return v1)
      (:L1)
      (const v1 0)
      (goto :L0)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, optionalReduceTo42Override) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceTo42Override:(Z)I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v2)
      (if-eqz v2 :L1)
      (const v1 0)
      (:L0)
      (return v1)
      (:L1)
      (const v1 42)
      (goto :L0)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

// The reduced code keeps an always-true `if-nez` on the nullness flag; the
// object is still fully reduced away, and later passes fold the branch.
TEST_F(ObjectEscapeAnalysisTest, optionalReduceTo42CheckCast) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceTo42CheckCast:(Z)I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v2)
      (const v15 1)
      (if-eqz v2 :L2)
      (:L0)
      (const v1 0)
      (:L1)
      (return v1)
      (:L2)
      (if-nez v15 :L3)
      (goto :L0)
      (:L3)
      (const v1 42)
      (goto :L1)
   )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

// Exercises L03, L05: on the null path, inlining getX() drops the call's null
// check, and its field read becomes a register move that cannot throw, so the
// method returns 0. This is tolerated, not something we have to do.
TEST_F(ObjectEscapeAnalysisTest, optionalReduceTo42SuppressNPE) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceTo42SuppressNPE:(Z)I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v2)
      (const v11 0)
      (if-eqz v2 :L0)
      (const v11 42)
      (:L0)
      (return v11)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, optionalReduceToBC) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalReduceToBC:(ZZ)Z");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v3)
      (load-param v4)
      (if-eqz v3 :L2)
      (const v9 1)
      (:L0)
      (const v10 0)
      (if-eqz v4 :L1)
      (move v10 v9)
      (:L1)
      (return v10)
      (:L2)
      (const v9 0)
      (goto :L0)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, optionalLoopyReduceTo42) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.optionalLoopyReduceTo42:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v11 0)
      (const v1 0)
      (:L0)
      (if-eqz v1 :L2)
      (const v2 2)
      (if-ne v1 v2 :L1)
      (return v11)
      (:L1)
      (const v11 42)
      (:L2)
      (add-int/lit v1 v1 1)
      (goto :L0)
   )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, loopFieldAliasing) {
  run();
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.loopFieldAliasing:()I");
  auto expected = assembler::ircode_from_string(R"((
    (const v0 0)
    (const v1 0)
    (const v2 1)
    (:L0)
    (const v3 2)
    (if-gt v2 v3 :L1)
    (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopFieldObject;")
    (move-result-pseudo-object v4)
    (invoke-direct (v4 v2) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopFieldObject;.<init>:(I)V")
    (if-ne v2 v3 :L2)
    (iget v0 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopFieldObject;.x:I")
    (move-result-pseudo v1)
    (:L1)
    (return v1)
    (:L2)
    (move-object v0 v4)
    (add-int/lit v2 v2 1)
    (goto :L0)
  ))");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, loopNullTracking) {
  run();
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.loopNullTracking:()I");
  auto expected = assembler::ircode_from_string(R"((
    (const v0 0)
    (const v1 0)
    (const v2 1)
    (:L0)
    (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopNullObject;")
    (move-result-pseudo-object v3)
    (invoke-direct (v3 v2) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopNullObject;.<init>:(I)V")
    (if-eqz v0 :L1)
    (iget v0 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopNullObject;.x:I")
    (move-result-pseudo v4)
    (mul-int/lit v4 v4 10)
    (iget v3 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$LoopNullObject;.x:I")
    (move-result-pseudo v5)
    (add-int v4 v4 v5)
    (move v1 v4)
    (:L1)
    (move-object v0 v3)
    (add-int/lit v2 v2 1)
    (const v3 2)
    (if-gt v2 v3 :L2)
    (goto :L0)
    (:L2)
    (return v1)
  ))");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, independentObjects) {
  run();
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.independentObjects:(I)I");
  EXPECT_EQ(actual.str().find("new-instance"), std::string::npos);
  EXPECT_FALSE(
      contains_invoke("Lcom/facebook/redextest/"
                      "ObjectEscapeAnalysisTest;.independentObjects:(I)I"));
  const auto& metrics = pass_manager->get_pass_info().at(1).metrics;
  const auto analyses = metrics.at("root_method_stackify_lifetime_analyses");
  EXPECT_GT(analyses, 0);
  const auto completed_or_rejected =
      metrics.at("reduced_methods_variants") +
      metrics.at("root_method_stackify_overlapping_lifetimes") +
      metrics.at("root_method_stackify_returns_objects");
  EXPECT_LE(analyses, completed_or_rejected);
}

TEST_F(ObjectEscapeAnalysisTest, independentObjectWithMultipleReturns) {
  run();
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.independentObjectWithMultipleReturns:(ZI)I");
  EXPECT_EQ(actual.str().find("new-instance"), std::string::npos);
  EXPECT_EQ(actual.str().find("iget"), std::string::npos);
  EXPECT_FALSE(contains_invoke(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.independentObjectWithMultipleReturns:(ZI)I"));
}

TEST_F(ObjectEscapeAnalysisTest, loopFieldAliasingWithCast) {
  run();
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.loopFieldAliasingWithCast:()I");
  EXPECT_NE(actual.str().find("new-instance"), std::string::npos);
  EXPECT_NE(actual.str().find("iget"), std::string::npos);
}

TEST_F(ObjectEscapeAnalysisTest, objectIsNotNull) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.objectIsNotNull:()Z");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 0) (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithCheckCast) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithCheckCast:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithReturnedArg) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithReturnedArg:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, DontOptimizeFinalInInit) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest$DontOptimizeFinalInInit;.<init>:()V");
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param-object v3)
      (invoke-direct (v3) "Ljava/lang/Object;.<init>:()V")
      (const v2 42)
      (iput v2 v3 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$DontOptimizeFinalInInit;.x:I")
      (iput v2 v3 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$DontOptimizeFinalInInit;.y:I")
      (return-void)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithInitClass) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithInitClass:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (init-class "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$K;")

      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithMonitors) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithMonitors:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithMultiples) {
  run();

  auto actual1_contains_invoke = contains_invoke(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithMultiples1:(I)I");
  ASSERT_FALSE(actual1_contains_invoke);

  auto actual2_contains_invoke = contains_invoke(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithMultiples2:(I)I");
  ASSERT_FALSE(actual2_contains_invoke);
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithExpandedCtor) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithExpandedCtor:()Lcom/facebook/"
      "redextest/ObjectEscapeAnalysisTest$N;");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;")
      (move-result-pseudo-object v0)
      (const v3 42)
      (invoke-direct (v0 v3) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;.<init>:(I)V")
      (return-object v0)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());

  auto actual_expanded_ctor = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;.<init>:(I)V");
  auto expected_expanded_ctor = assembler::ircode_from_string(R"(
   (
      (load-param-object v1)
      (load-param v3)
      (const v2 0)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (move v0 v3)
      (iput v0 v1 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;.x:I")
      (return-void)
    )
)");
  ASSERT_EQ(actual_expanded_ctor.str(),
            assembler::to_s_expr(expected_expanded_ctor.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42WithExpandedMethod) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42WithExpandedMethod:()V");
  auto expected = assembler::ircode_from_string(R"(
    (
      (const v2 42)
      (invoke-static (v2) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;.onlyUseInstanceField$oea$0:(I)V")
      (return-void)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());

  auto actual_expanded_method = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest$N;.onlyUseInstanceField$oea$0:(I)V");
  auto expected_expanded_ctor = assembler::ircode_from_string(R"(
    (
      (load-param v3)
      (const v2 0)
      (sget-object "Ljava/lang/System;.out:Ljava/io/PrintStream;")
      (move-result-pseudo-object v0)
      (move v1 v3)
      (invoke-virtual (v0 v1) "Ljava/io/PrintStream;.println:(I)V")
      (return-void)
    )
  )");
  ASSERT_EQ(actual_expanded_method.str(),
            assembler::to_s_expr(expected_expanded_ctor.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42IncompleteInlinableType) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42IncompleteInlinableType:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 42)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceTo42IncompleteInlinableTypeB) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceTo42IncompleteInlinableTypeB:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$O;")
      (move-result-pseudo-object v1)
      (const v2 16)
      (invoke-direct (v1 v2) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$O;.<init>:(I)V")
      (sput-object v1 "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$O;.instance:Lcom/facebook/redextest/ObjectEscapeAnalysisTest$O;")
      (const v1 42)
      (return v1)
   )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceIncompleteInlinableType) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceIncompleteInlinableType:(Z)I");
  // We reduce away the creation of the "O" type, but not yet the D type, as
  // that's a second-order problem...
  auto expected = assembler::ircode_from_string(R"(
   (
      (load-param v5)
      (const v6 42)
      (invoke-static (v6) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;.allocator:(I)Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;")
      (move-result-object v7)
      (invoke-virtual (v7) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;.getX:()I")
      (if-eqz v5 :L1)
      (const v23 42)
      (:L0)
      (return v23)
      (:L1)
      (const v23 23)
      (goto :L0)
   )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, doNotReduceTo42Finalize) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.doNotReduceTo42Finalize:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$P;")
      (move-result-pseudo-object v0)
      (const v1 42)
      (invoke-direct (v0 v1) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$P;.<init>:(I)V")
      (invoke-virtual (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$P;.getX:()I")
      (move-result v1)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, doNotReduceTo42FinalizeDervied) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.doNotReduceTo42FinalizeDerived:()I");
  auto expected = assembler::ircode_from_string(R"(
   (
      (new-instance "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$PDerived;")
      (move-result-pseudo-object v0)
      (const v1 42)
      (invoke-direct (v0 v1) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$PDerived;.<init>:(I)V")
      (invoke-virtual (v0) "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$PDerived;.getX:()I")
      (move-result v1)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, nothingToReduce) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.nothingToReduce:()V");
  auto expected = assembler::ircode_from_string(R"(
   (
      (invoke-static () "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$Q;.allocator:()Lcom/facebook/redextest/ObjectEscapeAnalysisTest$Q;")
      (return-void)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, expandedMethodKeepsForcedCompilation) {
  auto* source_ref = DexMethod::get_method(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;"
      ".onlyUseInstanceField:(Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest$N$Builder;)V");
  ASSERT_NE(source_ref, nullptr);
  ASSERT_TRUE(source_ref->is_def());
  auto* source = source_ref->as_def();
  source->rstate.set_force_hot_in_baseline_profile();
  baseline_profiles::BaselineProfile before;
  baseline_profiles::apply_forced_method_flags(
      {type_class(source->get_class())}, &before);
  ASSERT_TRUE(baseline_profiles::dex2oat_compiles(
      before, source, baseline_profiles::Dex2oatModel{}));

  run();

  auto* expanded_ref = DexMethod::get_method(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;"
      ".onlyUseInstanceField$oea$0:(I)V");
  ASSERT_NE(expanded_ref, nullptr);
  ASSERT_TRUE(expanded_ref->is_def());
  auto* expanded = expanded_ref->as_def();
  auto* caller = DexMethod::get_method(
                     "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;"
                     ".reduceTo42WithExpandedMethod:()V")
                     ->as_def();
  bool calls_expanded = false;
  for (const auto& mie : InstructionIterable(*caller->get_code())) {
    if (opcode::is_invoke_static(mie.insn->opcode()) &&
        mie.insn->get_method() == expanded) {
      calls_expanded = true;
    }
  }
  ASSERT_TRUE(calls_expanded);
  baseline_profiles::BaselineProfile after;
  baseline_profiles::apply_forced_method_flags(
      {type_class(expanded->get_class())}, &after);
  EXPECT_TRUE(baseline_profiles::dex2oat_compiles(
      after, expanded, baseline_profiles::Dex2oatModel{}));
  EXPECT_FALSE(expanded->rstate.force_startup_in_baseline_profile());
}

TEST_F(ObjectEscapeAnalysisTest, expandedCtorKeepsForcedHotAndStartup) {
  auto* source_ref = DexMethod::get_method(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;"
      ".<init>:(Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest$N$Builder;)V");
  ASSERT_NE(source_ref, nullptr);
  ASSERT_TRUE(source_ref->is_def());
  auto* source = source_ref->as_def();
  source->rstate.set_force_hot_in_baseline_profile();
  source->rstate.set_force_startup_in_baseline_profile();

  run();

  auto* expanded_ref = DexMethod::get_method(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$N;.<init>:(I)V");
  ASSERT_NE(expanded_ref, nullptr);
  ASSERT_TRUE(expanded_ref->is_def());
  auto* expanded = expanded_ref->as_def();
  baseline_profiles::BaselineProfile profile;
  baseline_profiles::apply_forced_method_flags(
      {type_class(expanded->get_class())}, &profile);
  EXPECT_TRUE(baseline_profiles::dex2oat_compiles(
      profile, expanded, baseline_profiles::Dex2oatModel{}));
  EXPECT_TRUE(expanded->rstate.force_startup_in_baseline_profile());
}

TEST_F(ObjectEscapeAnalysisTest, reduceInstanceOfInterface) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceInstanceOfInterface:()Z");
  auto expected = assembler::ircode_from_string(R"(
   (
      (const v1 1)
      (return v1)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

TEST_F(ObjectEscapeAnalysisTest, reduceInstanceOfUnloadedInterface) {
  run();

  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.reduceInstanceOfUnloadedInterface:()Z");
  // Whether an S3 is an AutoCloseable is unknown, so the test stays.
  EXPECT_NE(actual.str().find("instance-of"), std::string::npos)
      << actual.str();
}

// U.allocator is a root method whose return shrinking removes, so its summary
// loses the returned allocation, and so does the summary of its caller
// U.forward, which returns that allocation. Q.allocator loses its return the
// same way.
TEST_F(ObjectEscapeAnalysisTest, loseReturnsThroughShrinking) {
  run();

  const auto& metrics = pass_manager->get_pass_info().at(1).metrics;
  EXPECT_EQ(metrics.at("lost_returns_through_shrinking"), 3);
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/"
      "ObjectEscapeAnalysisTest;.loseReturnsThroughShrinking:()V");
  auto expected = assembler::ircode_from_string(R"(
   (
      (invoke-static () "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$U;.forward:()Lcom/facebook/redextest/ObjectEscapeAnalysisTest$U;")
      (return-void)
    )
)");
  ASSERT_EQ(actual.str(), assembler::to_s_expr(expected.get()).str());
}

// The code that runs for a method marked no_optimizations may differ from its
// code in the input: the app may load a different definition of its class at
// run time. So the pass must not use that code when it optimizes a caller:
//
//   interface Sink { void consume(Object o); }
//   class SinkImpl implements Sink {    // marked no_optimizations
//     public void consume(Object o) {}  // a replacement may save o
//   }
//   static int passToSink(Sink s) {
//     Payload p = new Payload();
//     s.consume(p);
//     return p.x;
//   }
//
// Each test runs twice. Without keep rules, only the no_optimizations mark
// can protect the call. With a -keepnames rule for Sink, the pass also assumes
// that a class created at run time may implement Sink.
class ObjectEscapeAnalysisNoOptimizationsTest
    : public ObjectEscapeAnalysisTest,
      public ::testing::WithParamInterface<std::string> {
 public:
  void mark_no_optimizations_and_run(const std::string& class_prefix) {
    auto scope = build_class_scope(stores);
    apply_keep_rules(scope, GetParam());
    keep_rules::process_no_optimizations_rules(
        /* no_optimizations_annos */ {}, {class_prefix}, scope);
    run();
  }
};

TEST_P(ObjectEscapeAnalysisNoOptimizationsTest, interfaceCallKeepsAllocation) {
  mark_no_optimizations_and_run(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$SinkImpl;");
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.passToSink:"
      "(Lcom/facebook/redextest/ObjectEscapeAnalysisTest$Sink;)I");
  EXPECT_NE(actual.str().find("new-instance"), std::string::npos);
  EXPECT_NE(actual.str().find(";.consume:"), std::string::npos);
}

TEST_P(ObjectEscapeAnalysisNoOptimizationsTest, staticCallKeepsAllocation) {
  mark_no_optimizations_and_run(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$Recorder;");
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.passToRecorder:()I");
  EXPECT_NE(actual.str().find("new-instance"), std::string::npos);
  EXPECT_NE(actual.str().find(";.record:"), std::string::npos);
}

TEST_P(ObjectEscapeAnalysisNoOptimizationsTest, returnedAllocationIsKept) {
  mark_no_optimizations_and_run(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$Maker;");
  auto actual = get_s_expr(
      "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.takeFromMaker:()I");
  EXPECT_NE(actual.str().find(";.make:"), std::string::npos);
}

INSTANTIATE_TEST_SUITE_P(
    ObjectEscapeAnalysisNoOptimizationsTests,
    ObjectEscapeAnalysisNoOptimizationsTest,
    ::testing::Values("",
                      "-keepnames interface "
                      "com.facebook.redextest.ObjectEscapeAnalysisTest$Sink "
                      "{ *; }"),
    [](const auto& info) {
      return info.param.empty() ? "no_keep_rule" : "keepnames_interface";
    });

namespace {

// The distinct callers that `for_each_caller` visits, in `compare_dexmethods`
// order. It may visit a caller more than once.
std::vector<DexMethod*> get_callers(
    const object_escape_analysis_impl::Dependencies& dependencies,
    DexMethod* method) {
  UnorderedSet<DexMethod*> callers;
  dependencies.for_each_caller(
      method, [&](DexMethod* caller) { callers.insert(caller); });
  return unordered_to_ordered(callers, compare_dexmethods);
}

} // namespace

TEST_F(ObjectEscapeAnalysisTest, FactoredDependencyFrontier) {
  using namespace object_escape_analysis_impl;
  // Static methods of one class, which walk::code visits in name order.
  auto* a =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42A:()I")
          ->as_def();
  auto* b =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42B:()I")
          ->as_def();
  auto* c =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42C:()I")
          ->as_def();
  Dependencies dependencies({type_class(a->get_class())});
  Callees first{{a, b}, false};
  Callees second{{b, c}, false};
  Callees unknown{{a}, true};
  Callees empty;
  dependencies.record(b, &first);
  dependencies.record(c, &first);
  dependencies.record(c, &first);
  dependencies.record(a, &second);
  dependencies.record(c, &second);
  dependencies.record(a, &unknown);
  dependencies.record(a, &empty);
  dependencies.finish();

  using Methods = std::vector<DexMethod*>;
  EXPECT_EQ(dependencies.get_initial_frontier(), (Methods{a, b, c}));
  EXPECT_EQ(dependencies.compute_next_frontier({a}), (Methods{b, c}));
  EXPECT_EQ(dependencies.compute_next_frontier({c}), (Methods{a, c}));
  EXPECT_EQ(dependencies.compute_next_frontier({a, b}), (Methods{a, b, c}));
  EXPECT_EQ(dependencies.compute_next_frontier({}), Methods{});
  EXPECT_EQ(dependencies.compute_next_frontier({nullptr}), Methods{});
  EXPECT_EQ(dependencies.compute_next_frontier({a}), (Methods{b, c}));

  // c, which was recorded twice for `first`, may be visited twice.
  EXPECT_EQ(get_callers(dependencies, a), (Methods{b, c}));
  EXPECT_EQ(get_callers(dependencies, b), (Methods{a, b, c}));
  EXPECT_EQ(get_callers(dependencies, c), (Methods{a, c}));
  EXPECT_EQ(get_callers(dependencies, nullptr), Methods{});
}

// Callees outside the scope are numbered after the methods of the scope, in
// `compare_dexmethods` order, whatever order they are recorded in.
TEST_F(ObjectEscapeAnalysisTest,
       FactoredDependencyFrontierCalleesOutsideScope) {
  using namespace object_escape_analysis_impl;
  auto* a =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42A:()I")
          ->as_def();
  auto* b =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42B:()I")
          ->as_def();
  // Methods of nested classes, which are not in the scope below, in
  // `compare_dexmethods` order.
  auto* d_allocator =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;.allocator:(I)"
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;")
          ->as_def();
  auto* d_get_x =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$D;.getX:()I")
          ->as_def();
  auto* i_get_x =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest$I;.getX:()I")
          ->as_def();
  Dependencies dependencies({type_class(a->get_class())});
  Callees outside{{i_get_x, d_get_x}, false};
  Callees mixed{{d_allocator, b, i_get_x}, false};
  dependencies.record(a, &outside);
  dependencies.record(b, &mixed);
  dependencies.finish();

  using Methods = std::vector<DexMethod*>;
  EXPECT_EQ(dependencies.get_initial_frontier(),
            (Methods{b, d_allocator, d_get_x, i_get_x}));
  EXPECT_EQ(dependencies.compute_next_frontier({i_get_x}), (Methods{a, b}));
  EXPECT_EQ(dependencies.compute_next_frontier({d_get_x}), (Methods{a}));
  EXPECT_EQ(dependencies.compute_next_frontier({d_allocator}), (Methods{b}));
  EXPECT_EQ(get_callers(dependencies, d_allocator), (Methods{b}));
  EXPECT_EQ(get_callers(dependencies, d_get_x), (Methods{a}));
  EXPECT_EQ(get_callers(dependencies, i_get_x), (Methods{a, b}));
}

namespace object_escape_analysis_impl {

struct DependenciesTestHelper {
  static void set_epoch(Dependencies& dependencies, uint32_t epoch) {
    dependencies.m_epoch = epoch;
  }
};

} // namespace object_escape_analysis_impl

// The frontier after the largest epoch wraps the epoch counter. It must still
// visit both the group of a, which the first frontier visited, and the group
// of c, which no frontier visited before.
TEST_F(ObjectEscapeAnalysisTest, FactoredDependencyFrontierWrapsEpochs) {
  using namespace object_escape_analysis_impl;
  // Static methods of one class, which walk::code visits in name order.
  auto* a =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42A:()I")
          ->as_def();
  auto* b =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42B:()I")
          ->as_def();
  auto* c =
      DexMethod::get_method(
          "Lcom/facebook/redextest/ObjectEscapeAnalysisTest;.reduceTo42C:()I")
          ->as_def();
  Dependencies dependencies({type_class(a->get_class())});
  Callees to_a{{a}, false};
  Callees to_c{{c}, false};
  dependencies.record(b, &to_a);
  dependencies.record(a, &to_c);
  dependencies.finish();

  using Methods = std::vector<DexMethod*>;
  EXPECT_EQ(dependencies.compute_next_frontier({a}), (Methods{b}));
  DependenciesTestHelper::set_epoch(dependencies,
                                    std::numeric_limits<uint32_t>::max());
  EXPECT_EQ(dependencies.compute_next_frontier({a, c}), (Methods{a, b}));
  EXPECT_EQ(dependencies.compute_next_frontier({a, c}), (Methods{a, b}));
}

// Checks what analyze_scope records against the callers of each method as
// computed directly from the callees of every invoke, that is, the expanded
// caller graph that Dependencies factors by dispatch group.
TEST_F(ObjectEscapeAnalysisTest, FactoredDependenciesMatchExpandedCallers) {
  using namespace object_escape_analysis_impl;
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  ConcurrentMap<const DexType*, Locations> new_instances;
  ConcurrentMap<DexMethod*, Locations> single_callee_invokes;
  InsertOnlyConcurrentSet<DexMethod*> multi_callee_invokes;
  Dependencies dependencies(scope);
  CalleesCache callees_cache;
  analyze_scope(scope, *method_override_graph, &new_instances,
                &single_callee_invokes, &multi_callee_invokes, &dependencies,
                &callees_cache);

  std::vector<DexMethod*> methods;
  UnorderedMap<DexMethod*, size_t> walk_positions;
  walk::code(scope, [&](DexMethod* method, IRCode&) {
    walk_positions.emplace(method, methods.size());
    methods.push_back(method);
  });
  auto in_walk_order = [&](DexMethod* x, DexMethod* y) {
    return walk_positions.at(x) < walk_positions.at(y);
  };
  UnorderedMap<DexMethod*, UnorderedSet<DexMethod*>> expected_callers;
  size_t multiple_callee_invokes = 0;
  CalleesCache expected_callees_cache;
  for (auto* caller : methods) {
    for (const auto& mie :
         cfg::InstructionIterable(caller->get_code()->cfg())) {
      if (!opcode::is_a_method_invoke(mie.insn->opcode())) {
        continue;
      }
      const auto* callees = resolve_invoke_callees(
          *method_override_graph, mie.insn, caller, &expected_callees_cache);
      if (callees->any_unknown) {
        continue;
      }
      if (callees->with_code.size() > 1) {
        multiple_callee_invokes++;
      }
      for (auto* callee : callees->with_code) {
        expected_callers[callee].insert(caller);
      }
    }
  }
  // Calls with several callees are what Dependencies factors.
  EXPECT_GT(multiple_callee_invokes, 0);

  // Names rather than pointers, so that failures are readable.
  auto show_all = [](const std::vector<DexMethod*>& methods_to_show) {
    std::vector<std::string> names;
    names.reserve(methods_to_show.size());
    for (auto* method : methods_to_show) {
      names.push_back(show(method));
    }
    return names;
  };
  auto show_in_walk_order = [&](const UnorderedSet<DexMethod*>& set) {
    return show_all(unordered_to_ordered(set, in_walk_order));
  };
  EXPECT_EQ(
      show_all(dependencies.get_initial_frontier()),
      show_all(unordered_to_ordered_keys(expected_callers, in_walk_order)));
  UnorderedSet<DexMethod*> all_callers;
  for (auto* method : methods) {
    UnorderedSet<DexMethod*> expected;
    auto it = expected_callers.find(method);
    if (it != expected_callers.end()) {
      expected = it->second;
    }
    EXPECT_EQ(show_all(dependencies.compute_next_frontier({method})),
              show_in_walk_order(expected))
        << show(method);
    UnorderedSet<DexMethod*> visited;
    dependencies.for_each_caller(
        method, [&](DexMethod* caller) { visited.insert(caller); });
    EXPECT_EQ(show_in_walk_order(visited), show_in_walk_order(expected))
        << show(method);
    insert_unordered_iterable(all_callers, expected);
  }
  EXPECT_EQ(show_all(dependencies.compute_next_frontier(
                UnorderedSet<DexMethod*>(methods.begin(), methods.end()))),
            show_in_walk_order(all_callers));
}

class ObjectEscapeAnalysisUnknownCallTest : public RedexTest {};

// interface Maker { T make(); }
// class D extends Missing implements Maker {} // Missing is not in the input
// class E extends D { T make() { return new T(); } }
// static int root(E e) { return e.make().x; }
// static void leak(D d) { Leak.f = d.make(); } // target unknown, may run
//                                              // E.make()
// A T that E.make() creates may escape through leak(), so not all uses of T
// are in root methods.
TEST_F(ObjectEscapeAnalysisUnknownCallTest,
       possibleTargetOfUnknownCallMakesTypeIncomplete) {
  create_object_class();
  auto* object_ctor = method::java_lang_Object_ctor();
  object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
  object_ctor->set_external();
  type_class(type::java_lang_Object())->add_method(object_ctor);
  type_class(type::java_lang_Object())->set_external();

  auto* t_cls = assembler::class_from_string(R"(
    (class (public final) "LT;"
      (field (public) "LT;.x:I")
      (method (public constructor) "LT;.<init>:()V"
        ((load-param-object v0)
         (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
         (const v1 42)
         (iput v1 v0 "LT;.x:I")
         (return-void)))))");
  auto* maker_cls = assembler::class_from_string(
      R"((interface (public) "LMaker;" (method "LMaker;.make:()LT;")))");
  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LMissing;"));
  d_creator.add_interface(maker_cls->get_type());
  auto* d_cls = d_creator.create();
  auto* e_cls = assembler::class_from_string(R"(
    (class (public) "LE;" extends "LD;"
      (method (public) "LE;.make:()LT;"
        ((load-param-object v0)
         (new-instance "LT;")
         (move-result-pseudo-object v1)
         (invoke-direct (v1) "LT;.<init>:()V")
         (return-object v1)))))");
  auto* root_cls = assembler::class_from_string(R"(
    (class (public) "LRoot;"
      (method (public static) "LRoot;.root:(LE;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "LE;.make:()LT;")
         (move-result-object v1)
         (iget v1 "LT;.x:I")
         (move-result-pseudo v2)
         (return v2))))
  )");
  auto* leak_cls = assembler::class_from_string(R"(
    (class (public) "LLeak;"
      (field (public static) "LLeak;.f:LT;")
      (method (public static) "LLeak;.leak:(LD;)V"
        ((load-param-object v0)
         (invoke-virtual (v0) "LD;.make:()LT;")
         (move-result-object v1)
         (sput-object v1 "LLeak;.f:LT;")
         (return-void))))
  )");

  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({t_cls, maker_cls, d_cls, e_cls, root_cls, leak_cls});
  stores.push_back(std::move(store));
  Json::Value config;
  ConfigFiles conf(config);
  conf.parse_global_config();
  ObjectEscapeAnalysisPass pass(/* register_plugins */ false);
  PassManager manager({&pass}, conf);
  manager.run_passes(stores, conf);

  const auto& metrics = manager.get_pass_info().at(0).metrics;
  EXPECT_EQ(metrics.at("candidate types CompleteSingleRoot"), 0);
  EXPECT_EQ(metrics.at("candidate types Incomplete") +
                metrics.at("root_methods_incomplete_estimated_delta_threshold_"
                           "exceeded"),
            1);
}

// class Box { int x = 42; }
// class Helper {
//   static int count;
//   private void note() { count = 1; }
//   final Box make() { note(); return new Box(); }
// }
// static int root(Helper h) { return h.make().x; }
// Reducing root() inlines make() into it, so the inlined call to the private
// note() needs note() to become public, and then static.
class ObjectEscapeAnalysisVisibilityTest : public RedexTest {
 public:
  ObjectEscapeAnalysisVisibilityTest() {
    create_object_class();
    auto* object_ctor = method::java_lang_Object_ctor();
    object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    object_ctor->set_external();
    type_class(type::java_lang_Object())->add_method(object_ctor);
    type_class(type::java_lang_Object())->set_external();

    auto* box_cls = assembler::class_from_string(R"(
      (class (public final) "LBox;"
        (field (public) "LBox;.x:I")
        (method (public constructor) "LBox;.<init>:()V"
          ((load-param-object v0)
           (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
           (const v1 42)
           (iput v1 v0 "LBox;.x:I")
           (return-void)))))");
    auto* helper_cls = assembler::class_from_string(R"(
      (class (public) "LHelper;"
        (field (public static) "LHelper;.count:I")
        (method (private) "LHelper;.note:()V"
          ((load-param-object v0)
           (const v1 1)
           (sput v1 "LHelper;.count:I")
           (return-void)))
        (method (public final) "LHelper;.make:()LBox;"
          ((load-param-object v0)
           (invoke-direct (v0) "LHelper;.note:()V")
           (new-instance "LBox;")
           (move-result-pseudo-object v1)
           (invoke-direct (v1) "LBox;.<init>:()V")
           (return-object v1)))))");
    auto* root_cls = assembler::class_from_string(R"(
      (class (public) "LRoot;"
        (method (public static) "LRoot;.root:(LHelper;)I"
          ((load-param-object v0)
           (invoke-virtual (v0) "LHelper;.make:()LBox;")
           (move-result-object v1)
           (iget v1 "LBox;.x:I")
           (move-result-pseudo v2)
           (return v2)))))");
    DexStore store("classes");
    store.add_classes({box_cls, helper_cls, root_cls});
    m_stores.push_back(std::move(store));
    m_note = DexMethod::get_method("LHelper;.note:()V")->as_def();
    m_root = DexMethod::get_method("LRoot;.root:(LHelper;)I")->as_def();
  }

  // Runs the pass and returns its metrics.
  auto run(const Json::Value& pass_config) {
    Json::Value config;
    config["ObjectEscapeAnalysisPass"] = pass_config;
    ConfigFiles conf(config);
    conf.parse_global_config();
    ObjectEscapeAnalysisPass pass(/* register_plugins */ false);
    PassManager manager({&pass}, conf);
    manager.run_passes(m_stores, conf);
    return manager.get_pass_info().at(0).metrics;
  }

  bool root_calls_make() const {
    for (const auto& mie : InstructionIterable(*m_root->get_code())) {
      if (opcode::is_a_method_invoke(mie.insn->opcode()) &&
          mie.insn->get_method()->get_name()->str() == "make") {
        return true;
      }
    }
    return false;
  }

  bool root_calls_note_statically() const {
    for (const auto& mie : InstructionIterable(*m_root->get_code())) {
      if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
          mie.insn->get_method() == m_note) {
        return true;
      }
    }
    return false;
  }

  DexStoresVector m_stores;
  DexMethod* m_note;
  DexMethod* m_root;
};

TEST_F(ObjectEscapeAnalysisVisibilityTest, keptVariantAppliesVisibility) {
  auto metrics = run(Json::Value(Json::objectValue));

  EXPECT_EQ(metrics.at("selected_reduced_methods"), 1);
  EXPECT_FALSE(root_calls_make());
  EXPECT_TRUE(is_public(m_note));
  EXPECT_TRUE(is_static(m_note));
  EXPECT_TRUE(root_calls_note_statically());
}

TEST_F(ObjectEscapeAnalysisVisibilityTest, discardedVariantLeavesVisibility) {
  Json::Value pass_config;
  pass_config["savings_threshold"] = 1000000;
  auto metrics = run(pass_config);

  EXPECT_EQ(metrics.at("reduced_methods"), 1);
  EXPECT_EQ(metrics.at("selected_reduced_methods"), 0);
  EXPECT_TRUE(root_calls_make());
  EXPECT_TRUE(is_private(m_note));
  EXPECT_FALSE(is_static(m_note));
}

// LMissing; has no definition and may declare m(LO;)V, which LD; inherits as
// its implementation of LI;.m. So a call of LI;.m may run a method other than
// LE;.m, the only implementation in the program.
TEST_F(ObjectEscapeAnalysisTest, calleesOfInterfaceMethodImplementedByMissing) {
  Scope scope;
  for (
      const auto* cls_str : {
          R"((interface (public) "LI;" (method "LI;.m:(Ljava/lang/Object;)V")))",
          R"((class (public) "LD;" extends "LMissing;" implements ("LI;")))",
          R"((class (public) "LE;" implements ("LI;")
                (method (public) "LE;.m:(Ljava/lang/Object;)V"
                  ((load-param-object v0)
                   (load-param-object v1)
                   (return-void)))))",
      }) {
    scope.push_back(assembler::class_from_string(cls_str));
  }
  auto graph = method_override_graph::build_graph(scope);
  auto insn = std::make_unique<IRInstruction>(OPCODE_INVOKE_INTERFACE);
  insn->set_method(DexMethod::get_method("LI;.m:(Ljava/lang/Object;)V"))
      ->set_srcs_size(2)
      ->set_src(0, 0)
      ->set_src(1, 1);
  object_escape_analysis_impl::CalleesCache callees_cache;
  const auto* callees = object_escape_analysis_impl::resolve_invoke_callees(
      *graph, insn.get(), /* caller */ nullptr, &callees_cache);
  EXPECT_TRUE(callees->any_unknown);
}
