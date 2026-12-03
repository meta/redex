/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ConstantPropagationTestUtil.h"
#include "Creators.h"
#include "IRAssembler.h"

using ConstantClassObjectAnalyzer =
    InstructionAnalyzerCombiner<cp::ConstantClassObjectAnalyzer,
                                cp::PrimitiveAnalyzer>;

struct ConstantClassObjectPropagationTest : public ConstantPropagationTest {
 public:
  ConstantClassObjectPropagationTest() {
    {
      ClassCreator creator(DexType::make_type("Ljava/lang/Class;"));
      creator.set_super(type::java_lang_Object());
      creator.set_external();

      auto* isInstance =
          DexMethod::make_method(
              "Ljava/lang/Class;.isInstance:(Ljava/lang/Object;)Z")
              ->make_concrete(ACC_PUBLIC, true);
      creator.add_method(isInstance);

      auto* cast =
          DexMethod::make_method(
              "Ljava/lang/Class;.cast:(Ljava/lang/Object;)Ljava/lang/Object;")
              ->make_concrete(ACC_PUBLIC, true);
      creator.add_method(cast);

      creator.create();
    }

    {
      ClassCreator creator(DexType::make_type("LA;"));
      creator.set_super(type::java_lang_Object());
      auto* a_constructor =
          DexMethod::make_method("LA;.<init>:(LA;)V")
              ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, true);
      creator.add_method(a_constructor);
      auto* a_class = DexMethod::make_method("LA;.klass:()Ljava/lang/Class;")
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
      creator.add_method(a_class);
      m_stores.front().add_classes({creator.create()});
    }
  }

  // Runs constant propagation on `code` as code of `LA;`, which may refer to
  // the classes of its own store.
  void do_const_prop_in_a(IRCode* code) {
    XStoreRefs xstores(m_stores, /* normal_primary_dex */ false);
    do_const_prop(code, ConstantClassObjectAnalyzer(nullptr, nullptr),
                  cp::Transform::Config(), ConstPropMode::DontForwardTargets,
                  &xstores, DexType::get_type("LA;"));
  }

  DexStoresVector m_stores{DexStore("classes")};
};

TEST_F(ConstantClassObjectPropagationTest, isInstanceConst) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const-class "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (invoke-virtual (v0 v1) "Ljava/lang/Class;.isInstance:(Ljava/lang/Object;)Z")
      (move-result v2)
      (return v2)
    )
)");

  // auto state = ConstantClassObjectDomain();
  do_const_prop_in_a(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const-class "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (instance-of v1 "LA;")
      (move-result-pseudo v2)
      (return v2)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantClassObjectPropagationTest, isInstanceNonConst) {
  const auto* code_str = R"(
    (
      (invoke-static () "LA;.klass:()Ljava/lang/Class;")
      (move-result-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (invoke-virtual (v0 v1) "Ljava/lang/Class;.isInstance:(Ljava/lang/Object;)Z")
      (move-result v2)
      (return v2)
    )
)";

  auto code = assembler::ircode_from_string(code_str);

  // auto state = ConstantClassObjectDomain();
  do_const_prop_in_a(code.get());

  auto expected_code = assembler::ircode_from_string(code_str);

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantClassObjectPropagationTest, castConst) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const-class "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (invoke-virtual (v0 v1) "Ljava/lang/Class;.cast:(Ljava/lang/Object;)Ljava/lang/Object;")
      (move-result-object v2)
      (return v2)
    )
)");

  // auto state = ConstantClassObjectDomain();
  do_const_prop_in_a(code.get());

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const-class "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (check-cast v1 "LA;")
      (move-result-pseudo-object v2)
      (return v2)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(ConstantClassObjectPropagationTest, castNonConst) {
  const auto* code_str = R"(
    (
      (invoke-static () "LA;.klass:()Ljava/lang/Class;")
      (move-result-object v0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:(LA;)V")
      (invoke-virtual (v0 v1) "Ljava/lang/Class;.cast:(Ljava/lang/Object;)Ljava/lang/Object;")
      (move-result-object v2)
      (return v2)
    )
)";

  auto code = assembler::ircode_from_string(code_str);

  // auto state = ConstantClassObjectDomain();
  do_const_prop_in_a(code.get());

  auto expected_code = assembler::ircode_from_string(code_str);

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}
