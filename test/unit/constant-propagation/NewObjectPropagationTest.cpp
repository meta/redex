/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ConstantPropagationAnalysis.h"

#include <gtest/gtest.h>

#include "AbstractDomainPropertyTest.h"
#include "ConstantPropagationTestUtil.h"
#include "Creators.h"
#include "IRAssembler.h"

struct Constants {
  IRInstruction* new_object_insn1 = (new IRInstruction(OPCODE_NEW_INSTANCE))
                                        ->set_type(DexType::make_type("LFoo;"));
  IRInstruction* new_object_insn2 = (new IRInstruction(OPCODE_NEW_INSTANCE))
                                        ->set_type(DexType::make_type("LFoo;"));
  IRInstruction* new_array_insn1 = (new IRInstruction(OPCODE_NEW_ARRAY))
                                       ->set_type(DexType::make_type("[LFoo;"))
                                       ->set_srcs_size(1)
                                       ->set_src(0, 0);
  IRInstruction* new_array_insn2 = (new IRInstruction(OPCODE_NEW_ARRAY))
                                       ->set_type(DexType::make_type("[LFoo;"))
                                       ->set_srcs_size(1)
                                       ->set_src(0, 0);

  NewObjectDomain new_object1{NewObjectDomain(new_object_insn1)};
  NewObjectDomain new_object2{NewObjectDomain(new_object_insn2)};
  NewObjectDomain new_array1_0{
      NewObjectDomain(new_array_insn1, SignedConstantDomain(0))};
  NewObjectDomain new_array1_1{
      NewObjectDomain(new_array_insn1, SignedConstantDomain(1))};
  NewObjectDomain new_array1_2{NewObjectDomain(
      new_array_insn1, SignedConstantDomain(sign_domain::Interval::GEZ))};
  NewObjectDomain new_array2_0{
      NewObjectDomain(new_array_insn2, SignedConstantDomain(0))};
  NewObjectDomain new_array2_1{
      NewObjectDomain(new_array_insn2, SignedConstantDomain(1))};
  NewObjectDomain new_array2_2{NewObjectDomain(
      new_array_insn2, SignedConstantDomain(sign_domain::Interval::GEZ))};
};

template <>
void AbstractDomainPropertyTest<NewObjectDomain>::SetUpTestCase() {
  g_redex = new RedexContext();
}

template <>
void AbstractDomainPropertyTest<NewObjectDomain>::TearDownTestCase() {
  delete g_redex;
}

INSTANTIATE_TYPED_TEST_SUITE_P(NewObjectDomain,
                               AbstractDomainPropertyTest,
                               NewObjectDomain);

template <>
std::vector<NewObjectDomain>
AbstractDomainPropertyTest<NewObjectDomain>::non_extremal_values() {
  Constants constants;
  return {constants.new_object1,  constants.new_object2,
          constants.new_array1_0, constants.new_array1_1,
          constants.new_array1_2, constants.new_array2_0,
          constants.new_array2_1, constants.new_array2_2};
}

using NewObjectAnalyzer =
    InstructionAnalyzerCombiner<cp::NewObjectAnalyzer, cp::PrimitiveAnalyzer>;

struct NewObjectTest : public ConstantPropagationTest {
  cp::ImmutableAttributeAnalyzerState m_immut_analyzer_state;
  NewObjectAnalyzer m_analyzer;

 public:
  NewObjectTest() {
    ClassCreator creator(DexType::make_type("Ljava/lang/String;"));
    creator.set_super(type::java_lang_Object());
    creator.set_external();

    auto* equals = DexMethod::make_method(
                       "Ljava/lang/String;.equals:(Ljava/lang/Object;)Z")
                       ->make_concrete(ACC_PUBLIC, true);
    auto* hashCode = DexMethod::make_method("Ljava/lang/String;.hashCode:()I")
                         ->make_concrete(ACC_PUBLIC, true);
    creator.add_method(equals);
    creator.add_method(hashCode);

    creator.create();

    m_analyzer = NewObjectAnalyzer(&m_immut_analyzer_state, nullptr);
  }
};

using NewObjectAnalyzer =
    InstructionAnalyzerCombiner<cp::NewObjectAnalyzer, cp::PrimitiveAnalyzer>;

TEST_F(NewObjectTest, two_new_instances_neq) {
  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (if-ne v0 v1 :exit)
      (move-object v0 v1)
      (:exit)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(NewObjectTest, same_new_instance_cannot_decide_eq) {
  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (if-eq v0 v0 :exit)
      (const v0 0)
      (:exit)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto& expected_code = code;

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(NewObjectTest, new_array_neq) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v1 10)
      (new-array v1 "[LA;")
      (move-result-pseudo-object v0)
      (new-array v1 "[LB;")
      (move-result-pseudo-object v1)
      (if-ne v0 v1 :exit)
      (move-object v0 v1)
      (:exit)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v1 10)
      (new-array v1 "[LA;")
      (move-result-pseudo-object v0)
      (new-array v1 "[LB;")
      (move-result-pseudo-object v1)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(NewObjectTest, instance_of) {
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  creator.create();

  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (instance-of v0 "LA;")
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (const v0 1)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// Every array is Serializable and Cloneable:
//   Object o = new Foo[10];
//   return o instanceof Serializable;  // true
TEST_F(NewObjectTest, array_instance_of_serializable) {
  ClassCreator creator(DexType::make_type("LFoo;"));
  creator.set_super(type::java_lang_Object());
  creator.create();

  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LFoo;")
      (move-result-pseudo-object v0)
      (instance-of v0 "Ljava/io/Serializable;")
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LFoo;")
      (move-result-pseudo-object v0)
      (const v0 1)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// class Foo2 extends LibBase2 {}  // LibBase2 is not in the input
//   Object o = new Foo2();
//   return o instanceof Runnable;  // true if LibBase2 implements Runnable
TEST_F(NewObjectTest, instance_of_through_unknown_superclass_is_not_folded) {
  ClassCreator creator(DexType::make_type("LFoo2;"));
  creator.set_super(DexType::make_type("LLibBase2;"));
  creator.create();

  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo2;")
      (move-result-pseudo-object v0)
      (instance-of v0 "Ljava/lang/Runnable;")
      (move-result-pseudo v0)
      (return v0)
    )
)");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LFoo2;")
      (move-result-pseudo-object v0)
      (instance-of v0 "Ljava/lang/Runnable;")
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// The same for an array of such a class:
//   Object o = new Foo2[10];
//   return o instanceof Runnable[];
TEST_F(NewObjectTest,
       array_instance_of_through_unknown_superclass_is_not_folded) {
  ClassCreator creator(DexType::make_type("LFoo2;"));
  creator.set_super(DexType::make_type("LLibBase2;"));
  creator.create();

  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LFoo2;")
      (move-result-pseudo-object v0)
      (instance-of v0 "[Ljava/lang/Runnable;")
      (move-result-pseudo v0)
      (return v0)
    )
)");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LFoo2;")
      (move-result-pseudo-object v0)
      (instance-of v0 "[Ljava/lang/Runnable;")
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// A known answer is still folded, a negative one included:
//   Object o = new A();
//   return o instanceof B;  // false: A extends Object
TEST_F(NewObjectTest, instance_of_known_negative_is_folded) {
  ClassCreator object_creator(type::java_lang_Object());
  object_creator.set_external();
  object_creator.create();
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  a_creator.create();
  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  b_creator.create();

  auto code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (instance-of v0 "LB;")
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (const v0 0)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(NewObjectTest, new_array_length) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LA;")
      (move-result-pseudo-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (new-array v0 "[LA;")
      (move-result-pseudo-object v0)
      (const v0 10)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(NewObjectTest, filled_new_array_length) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (filled-new-array (v0 v0 v0) "[I;")
      (move-result-pseudo-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (return v0)
    )
)");

  do_const_prop(code.get(), m_analyzer);

  auto expected_code = assembler::ircode_from_string(R"(
    (
      (const v0 10)
      (filled-new-array (v0 v0 v0) "[I;")
      (move-result-pseudo-object v0)
      (const v0 3)
      (return v0)
    )
)");

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// static int allocate(int n) {
//   int errors = 0;
//   if (n < 0) {
//     try {
//       array = new int[n];  // always throws
//     } catch (NegativeArraySizeException e) {
//       errors = 1;
//     }
//   }
//   return -errors;  // -1 for a negative n
// }
TEST_F(NewObjectTest, new_array_negative_length_keeps_handler) {
  const auto* const code_str = R"(
    (
      (load-param v0)
      (if-gez v0 :no_array)
      (.try_start a)
      (new-array v0 "[I")
      (move-result-pseudo-object v0)
      (.try_end a)
      (sput-object v0 "LFoo;.array:[I")
      (:no_array)
      (const v0 0)
      (goto :end)
      (.catch (a) "Ljava/lang/NegativeArraySizeException;")
      (const v0 1)
      (:end)
      (neg-int v0 v0)
      (return v0)
    )
)";
  auto code = assembler::ircode_from_string(code_str);
  auto expected_code = assembler::ircode_from_string(code_str);

  do_const_prop(code.get(), m_analyzer);

  EXPECT_CODE_EQ(code.get(), expected_code.get());
}
