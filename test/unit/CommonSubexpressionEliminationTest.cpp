/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <functional>
#include <map>

#include <gtest/gtest.h>

#include "CommonSubexpressionElimination.h"
#include "Creators.h"
#include "Debug.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InitClassesWithSideEffects.h"
#include "Purity.h"
#include "RedexTest.h"
#include "Shrinker.h"
#include "SourceBlocks.h"
#include "Walkers.h"

class CommonSubexpressionEliminationTest : public RedexTest {
 public:
  CommonSubexpressionEliminationTest() {
    // The tests need java.lang.Object to resolve to a DexClass to build a
    // proper scope.
    create_object_class();
  }
};

void test(const Scope& scope,
          const std::string& code_str,
          const std::string& expected_str,
          size_t expected_instructions_eliminated,
          bool is_static = true,
          bool is_init_or_clinit = false,
          DexType* declaring_type = nullptr,
          DexTypeList* args = DexTypeList::make_type_list({}),
          const UnorderedSet<const DexString*>& finalish_field_names = {},
          const std::function<void(IRCode*)>& prepare = nullptr,
          bool runtime_assertions = false) {
  [[maybe_unused]] auto* field_a =
      DexField::make_field("LFoo;.a:I")->make_concrete(ACC_PUBLIC);

  [[maybe_unused]] auto* field_b =
      DexField::make_field("LFoo;.b:I")->make_concrete(ACC_PUBLIC);

  [[maybe_unused]] auto* field_s =
      DexField::make_field("LFoo;.s:I")->make_concrete(ACC_PUBLIC | ACC_STATIC);

  [[maybe_unused]] auto* field_t =
      DexField::make_field("LFoo;.t:I")->make_concrete(ACC_PUBLIC | ACC_STATIC);

  [[maybe_unused]] auto* field_u =
      DexField::make_field("LFoo;.u:I")->make_concrete(ACC_PUBLIC | ACC_STATIC);

  [[maybe_unused]] auto* field_v =
      DexField::make_field("LFoo;.v:I")
          ->make_concrete(ACC_PUBLIC | ACC_VOLATILE);

  auto code = assembler::ircode_from_string(code_str);
  auto expected = assembler::ircode_from_string(expected_str);
  if (prepare) {
    prepare(code.get());
  }

  code->build_cfg();
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto pure_methods = get_pure_methods();
  UnorderedSet<const DexField*> finalish_fields;
  cse_impl::SharedState shared_state(pure_methods, finalish_field_names,
                                     finalish_fields);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  method::ClInitHasNoSideEffectsPredicate clinit_has_no_side_effects =
      [&](const DexType* type) {
        return init_classes_with_side_effects.refine(type) == nullptr;
      };
  shared_state.init_scope(scope, clinit_has_no_side_effects);
  cse_impl::CommonSubexpressionElimination cse(&shared_state, code->cfg(),
                                               is_static, is_init_or_clinit,
                                               declaring_type, args);
  cse.patch(runtime_assertions);
  code->clear_cfg();
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.clear_cfg(); });
  auto stats = cse.get_stats();

  EXPECT_EQ(expected_instructions_eliminated, stats.instructions_eliminated)
      << assembler::to_string(code.get()).c_str();

  EXPECT_CODE_EQ(code.get(), expected.get());
};

// Runs CSE on `code_str` and returns the first value of each source block
// left, by id
std::map<uint32_t, float> dead_edge_counts(const char* code_str, bool counts) {
  g_redex->preserve_count_integrity = counts;
  auto code = assembler::ircode_from_string(code_str);
  code->build_cfg();
  Scope scope{type_class(type::java_lang_Object())};
  auto pure_methods = get_pure_methods();
  UnorderedSet<const DexField*> finalish_fields;
  cse_impl::SharedState shared_state(pure_methods, {}, finalish_fields);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  method::ClInitHasNoSideEffectsPredicate clinit_has_no_side_effects =
      [&](const DexType* type) {
        return init_classes_with_side_effects.refine(type) == nullptr;
      };
  shared_state.init_scope(scope, clinit_has_no_side_effects);
  cse_impl::CommonSubexpressionElimination cse(
      &shared_state, code->cfg(), /* is_static */ true,
      /* is_init_or_clinit */ false, /* declaring_type */ nullptr,
      DexTypeList::make_type_list({}));
  cse.patch();
  g_redex->preserve_count_integrity = false;
  std::map<uint32_t, float> res;
  for (auto* block : code->cfg().blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(block)) {
      res[sb->id] = sb->get_val(0).value_or(-1.0f);
    }
  }
  return res;
}

TEST_F(CommonSubexpressionEliminationTest, simple) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (add-int v1 v0 v0)
      (add-int v2 v0 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (add-int v1 v0 v0)
      (move v3 v1)
      (add-int v2 v0 v0)
      (move v2 v3)
    )
  )";

  always_assert(type::java_lang_Object());
  always_assert(type_class(type::java_lang_Object()));
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, pre_values) {
  // By not initializing v0, it will start out as 'top', and a pre-value will
  // be used internally to recover from that situation and still unify the
  // add-int instructions.
  const auto* code_str = R"(
    (
      (add-int v1 v0 v0)
      (add-int v2 v0 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (add-int v1 v0 v0)
      (move v3 v1)
      (add-int v2 v0 v0)
      (move v2 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, mix) {
  const auto* code_str = R"(
    (
      (const v0 1)
      (const v1 2)
      (add-int v2 v0 v0)
      (add-int v3 v1 v1)
      (add-int v4 v0 v0)
      (add-int v5 v1 v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 1)
      (const v1 2)
      (add-int v2 v0 v0)
      (move v6 v2)
      (add-int v3 v1 v1)
      (move v7 v3)
      (add-int v4 v0 v0)
      (move v4 v6)
      (add-int v5 v1 v1)
      (move v5 v7)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, many) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (add-int v1 v0 v0)
      (add-int v2 v0 v0)
      (add-int v3 v0 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (add-int v1 v0 v0)
      (move v4 v1)
      (add-int v2 v0 v0)
      (move v2 v4)
      (add-int v3 v0 v0)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, registers_dont_matter) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (add-int v2 v0 v1)
      (add-int v3 v1 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (add-int v2 v0 v1)
      (move v4 v2)
      (add-int v3 v1 v0)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, commutative) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 1)
      (add-int v2 v0 v1)
      (add-int v3 v1 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (const v1 1)
      (add-int v2 v0 v1)
      (move v4 v2)
      (add-int v3 v1 v0)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, wide) {
  const auto* code_str = R"(
    (
      (const-wide v0 0)
      (add-long v2 v0 v0)
      (add-long v4 v0 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const-wide v0 0)
      (add-long v2 v0 v0)
      (move-wide v6 v2)
      (add-long v4 v0 v0)
      (move-wide v4 v6)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, object) {
  const auto* code_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (const-string "hello")
      (move-result-pseudo-object v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (move-object v2 v0)
      (const-string "hello")
      (move-result-pseudo-object v1)
      (move-object v1 v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, iget) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, iget_volatile) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.v:I")
      (move-result-pseudo v1)
      (iget v0 "LFoo;.v:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, affected_by_barrier) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, safe_methods_are_not_barriers) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static (v1) "Ljava/lang/Math;.abs:(I)I")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static (v1) "Ljava/lang/Math;.abs:(I)I")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest,
       safe_virtual_methods_with_exact_types_are_not_barriers) {
  ClassCreator creator(DexType::make_type("Ljava/util/ArrayList;"));
  creator.set_super(type::java_lang_Object());

  auto* method = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/util/ArrayList;.<init>:()V"));
  method->set_access(ACC_PUBLIC);
  method->set_external();
  // method->set_code(assembler::ircode_from_string("((return-void))"));
  creator.add_method(method);

  method = dynamic_cast<DexMethod*>(DexMethod::make_method(
      "Ljava/util/ArrayList;.add:(Ljava/lang/Object;)Z"));
  method->set_access(ACC_PUBLIC);
  method->set_virtual(true);
  method->set_external();
  // method->set_code(assembler::ircode_from_string("((return-void))"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (new-instance "Ljava/util/ArrayList;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "Ljava/util/ArrayList;.<init>:()V")
      (invoke-virtual (v2 v0) "Ljava/util/ArrayList;.add:(Ljava/lang/Object;)Z")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v3)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v4 v1)
      (new-instance "Ljava/util/ArrayList;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "Ljava/util/ArrayList;.<init>:()V")
      (invoke-virtual (v2 v0) "Ljava/util/ArrayList;.add:(Ljava/lang/Object;)Z")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v3)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object()), creator.create()}, code_str,
       expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, recovery_after_barrier) {
  // at a barrier, the mappings have been reset, but afterwards cse kicks in as
  // expected
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v3)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v4 v2)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v3)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, unaffected_by_barrier) {
  const auto* code_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (invoke-static () "LWhat;.ever:()V")
      (const-string "hello")
      (move-result-pseudo-object v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (const-string "hello")
      (move-result-pseudo-object v0)
      (move-object v2 v0)
      (invoke-static () "LWhat;.ever:()V")
      (const-string "hello")
      (move-result-pseudo-object v1)
      (move-object v1 v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, top_move_tracking) {
  const auto* code_str = R"(
    (
      (move-object v1 v0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v3)
    )
  )";
  const auto* expected_str = R"(
    (
      (move-object v1 v0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v4 v2)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v3)
      (move v3 v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest,
       empty_non_true_virtual_methods_are_not_barriers) {
  ClassCreator creator(DexType::make_type("LTest0;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest0;.test0:()V")
                     ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-virtual (v0) "LTest0;.test0:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-virtual (v0) "LTest0;.test0:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest,
       empty_true_virtual_methods_are_not_barriers) {

  // define base type

  ClassCreator base_creator(DexType::make_type("LTestBase;"));
  base_creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTestBase;.m:()V")
                     ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  base_creator.add_method(method);
  DexClass* base_class = base_creator.create();

  // define derived type

  ClassCreator derived_creator(DexType::make_type("LTestDerived;"));
  derived_creator.set_super(base_class->get_type());

  method = DexMethod::make_method("LTestDerived;.m:()V")
               ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  derived_creator.add_method(method);
  DexClass* derived_class = derived_creator.create();

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-virtual (v0) "LTestBase;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-virtual (v0) "LTestBase;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), base_class, derived_class},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest,
       non_empty_overriding_virtual_methods_are_barriers) {

  // define base type

  ClassCreator base_creator(DexType::make_type("LTestBase;"));
  base_creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTestBase;.m:()V")
                     ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  base_creator.add_method(method);
  DexClass* base_class = base_creator.create();

  // define derived type

  ClassCreator derived_creator(DexType::make_type("LTestDerived;"));
  derived_creator.set_super(base_class->get_type());

  method = DexMethod::make_method("LTestDerived;.m:()V")
               ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.a:I")
      (return-void)
    )
  )"));
  derived_creator.add_method(method);
  DexClass* derived_class = derived_creator.create();

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-virtual (v0) "LTestBase;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;

  test(Scope{type_class(type::java_lang_Object()), base_class, derived_class},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest,
       empty_static_methods_are_not_barriers) {
  ClassCreator creator(DexType::make_type("LTest1;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest1;.test1:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LTest1;.test1:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LTest1;.test1:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest, benign_after_inlining_once) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LA;.m:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
     (
       (const v0 0)
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v1)
       (invoke-static () "LB;.m:()V")
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v2)
     )
   )"));
  a_creator.add_method(method);

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());

  method = DexMethod::make_method("LB;.m:()V")
               ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  b_creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), a_creator.create(),
             b_creator.create()},
       code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, benign_after_inlining_twice) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LA;.m:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
     (
       (const v0 0)
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v1)
       (invoke-static () "LB;.m:()V")
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v2)
     )
   )"));
  a_creator.add_method(method);

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());

  method = DexMethod::make_method("LB;.m:()V")
               ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
     (
       (const v0 0)
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v1)
       (invoke-static () "LC;.m:()V")
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v2)
     )
   )"));
  b_creator.add_method(method);

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());

  method = DexMethod::make_method("LC;.m:()V")
               ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string("((return-void))"));
  c_creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), a_creator.create(),
             b_creator.create(), c_creator.create()},
       code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, not_benign_after_inlining_once) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LA;.m:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
     (
       (const v0 0)
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v1)
       (invoke-static () "LB;.m:()V")
       (iget v0 "LFoo;.a:I")
       (move-result-pseudo v2)
     )
   )"));
  a_creator.add_method(method);

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());

  method = DexMethod::make_method("LB;.m:()V")
               ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.a:I")
      (return-void)
    )
  )"));
  b_creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;

  test(Scope{type_class(type::java_lang_Object()), a_creator.create(),
             b_creator.create()},
       code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_relevant_i_barrier) {
  ClassCreator creator(DexType::make_type("LTest2;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest2;.test2:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.a:I")
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LTest2;.test2:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_relevant_s_barrier) {
  ClassCreator creator(DexType::make_type("LTest3;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest3;.test3:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
      (invoke-static () "LTest3;.test3:()V")
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = code_str;

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_relevant_a_barrier) {
  ClassCreator creator(DexType::make_type("LTest4;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest4;.test4:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 0)
      (aput v0 v1 v2)
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (aget v0 v1)
      (move-result-pseudo v2)
      (invoke-static () "LTest4;.test4:()V")
      (aget v0 v1)
      (move-result-pseudo v3)
    )
  )";
  const auto* expected_str = code_str;

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_irrelevant_i_barrier) {
  ClassCreator creator(DexType::make_type("LTest2;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest2;.test2:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.b:I")
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LTest2;.test2:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LTest2;.test2:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_irrelevant_s_barrier) {
  ClassCreator creator(DexType::make_type("LTest5;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest5;.test5:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (sget "LFoo;.t:I")
      (move-result-pseudo v0)
      (invoke-static () "LTest5;.test5:()V")
      (sget "LFoo;.t:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (sget "LFoo;.t:I")
      (move-result-pseudo v0)
      (move v2 v0)
      (invoke-static () "LTest5;.test5:()V")
      (sget "LFoo;.t:I")
      (move-result-pseudo v1)
      (move v1 v2)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_irrelevant_a_barrier) {
  ClassCreator creator(DexType::make_type("LTest6;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest6;.test6:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 0)
      (aput-object v0 v1 v2)
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (aget v0 v1)
      (move-result-pseudo v2)
      (invoke-static () "LTest6;.test6:()V")
      (aget v0 v1)
      (move-result-pseudo v3)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (aget v0 v1)
      (move-result-pseudo v2)
      (move v4 v2)
      (invoke-static () "LTest6;.test6:()V")
      (aget v0 v1)
      (move-result-pseudo v3)
      (move v3 v4)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest, iget_unrelated_iput) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (iput v1 v0 "LFoo;.b:I")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (iput v1 v0 "LFoo;.b:I")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, aget_unrelated_aput) {
  const auto* code_str = R"(
    (
      (aget v0 v1)
      (move-result-pseudo v2)
      (aput-object v0 v0 v1)
      (aget v0 v1)
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (aget v0 v1)
      (move-result-pseudo v2)
      (move v3 v2)
      (aput-object v0 v0 v1)
      (aget v0 v1)
      (move-result-pseudo v2)
      (move v2 v3)    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, aget_related_aput) {
  const auto* code_str = R"(
    (
      (aget v0 v1)
      (move-result-pseudo v2)
      (aput v2 v0 v3)
      (aget v0 v1)
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, aput_related_aget) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 0)
      (aput v0 v1 v2)
      (aget v1 v2)
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 0)
      (aput v0 v1 v2)
      (move v3 v0)
      (aget v1 v2)
      (move-result-pseudo v0)
      (move v0 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, aput_object_related_aget_object) {
  // We don't forward aput-object values to aget-object. (In general, a
  // check-cast instruction needs to get introduced, but that isn't implemented
  // yet.)
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (const v2 0)
      (aput-object v0 v1 v2)
      (aget-object v1 v2)
      (move-result-pseudo v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, iput_related_iget) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.a:I")
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.a:I")
      (move v2 v0)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v0)
      (move v0 v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, sput_related_sget) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (move v1 v0)
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
      (move v0 v1)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, sput_related_sget_with_barrier) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (invoke-static () "LWhat;.ever:()V")
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, volatile_iput_related_iget) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (const v1 0)
      (iput v0 v1 "LFoo;.v:I")
      (iget v1 "LFoo;.v:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, simple_with_put) {
  // The initial sget is there just so that CSE actually tracks the sput as a
  // potentially interesting operation
  const auto* code_str = R"(
    (
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
      (const v0 0)
      (add-int v1 v0 v0)
      (sput v0 "LFoo;.s:I")
      (add-int v1 v0 v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
      (const v0 0)
      (add-int v1 v0 v0)
      (move v3 v1)
      (sput v0 "LFoo;.s:I")
      (add-int v1 v0 v0)
      (move v1 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap) {
  const auto* code_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (return-wide v0)
    )
  )";

  const auto* expected_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (const-wide v0 3)
      (return-wide v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap_1) {
  const auto* code_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Number;.longValue:()J")
      (move-result-wide v0)
      (return-wide v0)
    )
  )";

  const auto* expected_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (check-cast v0 "Ljava/lang/Long;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (const-wide v0 3)
      (return-wide v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap_2) {
  const auto* code_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (const-wide v2 4)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v2)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (invoke-virtual (v2) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v2)
      (add-long v4 v0 v2)
      (return-wide v4)
    )
  )";

  const auto* expected_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (const-wide v2 4)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v2)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (const-wide v0 3)
      (invoke-virtual (v2) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v2)
      (const-wide v2 4)
      (add-long v4 v0 v2)
      (return-wide v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap_3) {
  const auto* code_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (const-wide v2 4)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v2)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (invoke-virtual (v2) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v2)
      (add-long v4 v0 v2)
      (return-wide v4)
    )
  )";

  const auto* expected_str = R"(
    (
      (const-wide v0 3)
      (invoke-static (v0) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v0)
      (const-wide v2 4)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v2)
      (invoke-virtual (v0) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v0)
      (const-wide v0 3)
      (invoke-virtual (v2) "Ljava/lang/Long;.longValue:()J")
      (move-result-wide v2)
      (const-wide v2 4)
      (add-long v4 v0 v2)
      (return-wide v4)
    )
  )";

  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap_4) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (iput-boolean v0 v4 "LX/002;.chromeVisibility:Z")
    )
  )";

  const auto* expected_str = R"(
    (
      (const v0 0)
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (const v0 0)
      (iput-boolean v0 v4 "LX/002;.chromeVisibility:Z")
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, wrap_and_unwrap_5) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 1)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (iput-boolean v0 v4 "LX/002;.chromeVisibility:Z")
    )
  )";

  const auto* expected_str = R"(
    (
      (const v0 0)
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 1)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (const v0 1)
      (iput-boolean v0 v4 "LX/002;.chromeVisibility:Z")
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

// The boxing-unboxing pattern only holds on the first iteration of the loop:
// v4 is a Long on entry, but a Double on every subsequent iteration. The
// fixpoint sees the matching pattern in its first (not yet converged) pass, so
// the unboxing rewrite must not be applied - refining the receiver to
// Long.longValue() behind a check-cast would throw ClassCastException.
// The unrelated add-int pair is there so that CSE has something to forward and
// therefore gets as far as applying the unboxing rewrites.
TEST_F(CommonSubexpressionEliminationTest, no_unwrap_across_loop_with_retype) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (const-wide v2 3)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v4)
      (const v5 7)
      (:loop)
      (invoke-virtual (v4) "Ljava/lang/Number;.longValue:()J")
      (move-result-wide v6)
      (const-wide v8 4)
      (invoke-static (v8) "Ljava/lang/Double;.valueOf:(D)Ljava/lang/Double;")
      (move-result-object v4)
      (add-int v10 v5 v5)
      (add-int v11 v5 v5)
      (add-int/lit v0 v0 -1)
      (if-gtz v0 :loop)
      (return-wide v6)
    )
  )";

  const auto* expected_str = R"(
    (
      (load-param v0)
      (const-wide v2 3)
      (invoke-static (v2) "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;")
      (move-result-object v4)
      (const v5 7)
      (:loop)
      (invoke-virtual (v4) "Ljava/lang/Number;.longValue:()J")
      (move-result-wide v6)
      (const-wide v8 4)
      (invoke-static (v8) "Ljava/lang/Double;.valueOf:(D)Ljava/lang/Double;")
      (move-result-object v4)
      (add-int v10 v5 v5)
      (move v12 v10)
      (add-int v11 v5 v5)
      (move v11 v12)
      (add-int/lit v0 v0 -1)
      (if-gtz v0 :loop)
      (return-wide v6)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str,
       /* expected_instructions_eliminated */ 1,
       /* is_static */ true,
       /* is_init_or_clinit */ false,
       /* declaring_type */ nullptr,
       DexTypeList::make_type_list({type::_int()}));
}

// The unboxing rewrite must not depend on there being an unrelated forwarding
// opportunity in the same method. Here the boxed value comes from a parameter,
// so nothing is forwardable and m_forward stays empty - the rewrite is still
// due.
TEST_F(CommonSubexpressionEliminationTest, unwrap_without_any_forwarding) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (invoke-static (v0) "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;")
      (move-result-object v1)
      (invoke-virtual (v1) "Ljava/lang/Number;.intValue:()I")
      (move-result v2)
      (return v2)
    )
  )";

  const auto* expected_str = R"(
    (
      (load-param v0)
      (invoke-static (v0) "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;")
      (move-result-object v1)
      (check-cast v1 "Ljava/lang/Integer;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v1) "Ljava/lang/Integer;.intValue:()I")
      (move-result v2)
      (return v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str,
       /* expected_instructions_eliminated */ 0,
       /* is_static */ true,
       /* is_init_or_clinit */ false,
       /* declaring_type */ nullptr,
       DexTypeList::make_type_list({type::_int()}));
}

// With runtime assertions, CSE checks the second `add-int`, which it forwards
// through a move, by splitting its block and branching to a `throw` when the
// values differ. The unboxing rewrite still guards the call to the
// implementation with a check-cast.
TEST_F(CommonSubexpressionEliminationTest, unwrap_with_runtime_assertions) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (add-int v1 v0 v0)
      (add-int v2 v0 v0)
      (invoke-static (v0) "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;")
      (move-result-object v3)
      (invoke-virtual (v3) "Ljava/lang/Number;.intValue:()I")
      (move-result v4)
      (return v4)
    )
  )";

  const auto* expected_str = R"(
    (
      (load-param v0)
      (add-int v1 v0 v0)
      (move v5 v1)
      (add-int v2 v0 v0)
      (if-ne v2 v5 :throw)
      (move v2 v5)
      (invoke-static (v0) "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;")
      (move-result-object v3)
      (check-cast v3 "Ljava/lang/Integer;")
      (move-result-pseudo-object v3)
      (invoke-virtual (v3) "Ljava/lang/Integer;.intValue:()I")
      (move-result v4)
      (return v4)
      (:throw)
      (const v6 0)
      (throw v6)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str,
       /* expected_instructions_eliminated */ 1,
       /* is_static */ true,
       /* is_init_or_clinit */ false,
       /* declaring_type */ nullptr,
       DexTypeList::make_type_list({type::_int()}),
       /* finalish_field_names */ {},
       /* prepare */ nullptr,
       /* runtime_assertions */ true);
}

TEST_F(CommonSubexpressionEliminationTest, unwrap_and_wrap) {
  const auto* code_str = R"(
    (
      (const-wide v2 0)
      (invoke-virtual (v2) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v1)
      (return-object v1)
    )
  )";

  const auto* expected_str = R"(
    (
      (const-wide v2 0)
      (invoke-virtual (v2) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v1)
      (const-wide v1 0)
      (return-object v1)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, array_length) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (new-array v0 "[I")
      (move-result-pseudo-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (move v1 v0)
      (new-array v0 "[I")
      (move-result-pseudo-object v0)
      (array-length v0)
      (move-result-pseudo v0)
      (move v0 v1)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, cmp) {
  // See T46241704. We do not want to deduplicate cmp instructions.
  const auto* code_str = R"(
    (
      (const-wide v0 0)
      (const-wide v2 0)
      (cmp-long v4 v0 v2)
      (cmp-long v5 v0 v2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, random_calls_are_distinct) {
  const auto* code_str = R"(
    (
      (invoke-static () "Ljava/lang/Math;.random:()D")
      (move-result-wide v0)
      (invoke-static () "Ljava/lang/Math;.random:()D")
      (move-result-wide v2)
      (cmpg-double v4 v0 v2)
      (if-eqz v4 :equal)
      (const v4 1)
      (return v4)
      (:equal)
      (const v4 0)
      (return v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, property_reads_observe_changes) {
  const auto* code_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-static (v0) "Ljava/lang/Boolean;.getBoolean:(Ljava/lang/String;)Z")
      (move-result v2)
      (invoke-static (v0 v1) "Ljava/lang/System;.setProperty:(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;")
      (move-result-object v3)
      (invoke-static (v0) "Ljava/lang/Boolean;.getBoolean:(Ljava/lang/String;)Z")
      (move-result v3)
      (xor-int v4 v2 v3)
      (return v4)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest,
       default_locale_reads_observe_changes) {
  for (const auto* name : {"toLowerCase", "toUpperCase"}) {
    const std::string invoke =
        std::string("(invoke-virtual (v0) \"Ljava/lang/String;.") + name +
        ":()Ljava/lang/String;\")";
    const std::string code_str =
        "((load-param-object v0) (load-param-object v1) " + invoke +
        " (move-result-object v2) "
        "(invoke-static (v1) "
        "\"Ljava/util/Locale;.setDefault:(Ljava/util/Locale;)V\") " +
        invoke +
        " (move-result-object v3) "
        "(invoke-static (v2 v3) "
        "\"LCompare;.compare:(Ljava/lang/String;Ljava/lang/String;)I\") "
        "(move-result v4) (return v4))";
    test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
  }
}

TEST_F(CommonSubexpressionEliminationTest, pure_methods) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Math;.abs:(I)I")
      (move-result v1)
      (invoke-static (v0) "Ljava/lang/Math;.abs:(I)I")
      (move-result v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Math;.abs:(I)I")
      (move-result v1)
      (move v2 v1)
      (invoke-static (v0) "Ljava/lang/Math;.abs:(I)I")
      (move-result v1)
      (move v1 v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, conditionally_pure_methods) {
  // Calling a conditionally pure method twice with no relevant writes in
  // between means that the second call can be cse'ed.
  ClassCreator o_creator(DexType::make_type("LO;"));
  o_creator.set_super(type::java_lang_Object());

  [[maybe_unused]] auto* field_x =
      DexField::make_field("LO;.x:I")->make_concrete(ACC_PRIVATE);

  auto* get_method = DexMethod::make_method("LO;.getX:()I")
                         ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  get_method->set_code(assembler::ircode_from_string(R"(
    (
      (iget v2 "LO;.x:I")
      (return v2)
    )
  )"));
  o_creator.add_method(get_method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
      (move v2 v1)
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
      (move v1 v2)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), o_creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest,
       conditionally_pure_methods_with_mutation) {
  // Calling a conditionally pure method twice with a relevant write in
  // between means that the second call can NOT be cse'ed.
  ClassCreator o_creator(DexType::make_type("LO;"));
  o_creator.set_super(type::java_lang_Object());

  [[maybe_unused]] auto* field_x =
      DexField::make_field("LO;.x:I")->make_concrete(ACC_PRIVATE);

  auto* get_method = DexMethod::make_method("LO;.getX:()I")
                         ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  get_method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (iget v0 "LO;.x:I")
      (move-result-pseudo v1)
      (return v1)
    )
  )"));
  o_creator.add_method(get_method);
  // set_method exists so that it cannot be inferred that x is finalizable
  auto* set_method = DexMethod::make_method("LO;.setX:(I)V")
                         ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  set_method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param v1)
      (iput v1 v0 "LO;.x:I")
      (return-void)
    )
  )"));
  o_creator.add_method(set_method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
      (iput v0 v0 "LO;.x:I")
      (invoke-virtual (v0) "LO;.getX:()I")
      (move-result v1)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object()), o_creator.create()},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest,
       overridden_conditionally_pure_methods) {
  // A virtual base method is not actually conditionally pure if there is an
  // overriding method in a derived class that performs writes.

  // define base type

  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());

  [[maybe_unused]] auto* field_x =
      DexField::make_field("LBase;.x:I")->make_concrete(ACC_PRIVATE);

  auto* get_method = DexMethod::make_method("LBase;.getX:()I")
                         ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  get_method->set_code(assembler::ircode_from_string(R"(
    (
      (iget v2 "LBase;.x:I")
      (return v2)
    )
  )"));
  base_creator.add_method(get_method);
  DexClass* base_class = base_creator.create();

  // define derived type

  ClassCreator derived_creator(DexType::make_type("LDerived;"));
  derived_creator.set_super(base_class->get_type());

  get_method = DexMethod::make_method("LDerived;.getX:()I")
                   ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  get_method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (iget v0 "LBase;.x:I")
      (move-result-pseudo v1)
      (const v2 1)
      (add-int v1 v1 v2)
      (iput v1 v0 "LBase;.x:I")
      (return v1)
    )
  )"));
  derived_creator.add_method(get_method);
  DexClass* derived_class = derived_creator.create();

  const auto* code_str = R"(
    (
      (const v0 0)
      (invoke-virtual (v0) "LBase;.getX:()I")
      (move-result v1)
      (invoke-virtual (v0) "LBase;.getX:()I")
      (move-result v1)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object()), base_class, derived_class},
       code_str,
       expected_str,
       0);
}

TEST_F(CommonSubexpressionEliminationTest, recursion_is_benign) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());

  auto* method = dynamic_cast<DexMethod*>(DexMethod::make_method("LA;.m:()V"));
  method->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
     (
       (invoke-static () "LA;.m:()V")
     )
   )"));
  a_creator.add_method(method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LA;.m:()V")
      (iget v0 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), a_creator.create()},
       code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest,
       invoked_static_method_with_somewhat_relevant_s_barrier) {
  ClassCreator creator(DexType::make_type("LTest7;"));
  creator.set_super(type::java_lang_Object());

  auto* method = DexMethod::make_method("LTest7;.test7:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (sput v0 "LFoo;.s:I")
      (const v0 0)
      (sput v0 "LFoo;.u:I")
      (return-void)
    )
  )"));
  creator.add_method(method);

  const auto* code_str = R"(
    (
      (sget "LFoo;.u:I")
      (move-result-pseudo v0)
      (sget "LFoo;.t:I")
      (move-result-pseudo v0)
      (invoke-static () "LTest7;.test7:()V")
      (sget "LFoo;.t:I")
      (move-result-pseudo v1)
      (sget "LFoo;.u:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (sget "LFoo;.u:I")
      (move-result-pseudo v0)
      (sget "LFoo;.t:I")
      (move-result-pseudo v0)
      (move v2 v0)
      (invoke-static () "LTest7;.test7:()V")
      (sget "LFoo;.t:I")
      (move-result-pseudo v1)
      (move v1 v2)
      (sget "LFoo;.u:I")
      (move-result-pseudo v1)
    )
  )";

  test(Scope{type_class(type::java_lang_Object()), creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest, tracked_final_field_within_clinit) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());

  DexField::make_field("LBar;.x:I")
      ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);

  const auto* code_str = R"(
    (
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
      (invoke-static () "LWhat;.ever:()V")
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = code_str;
  bool is_static = true;
  bool is_init_or_clinit = true;
  DexType* declaring_type = bar_creator.create()->get_type();
  test(Scope{type_class(type::java_lang_Object()), type_class(declaring_type)},
       code_str, expected_str, 0, is_static, is_init_or_clinit, declaring_type);
}

TEST_F(CommonSubexpressionEliminationTest,
       untracked_final_field_outside_clinit) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());

  DexField::make_field("LBar;.x:I")
      ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);

  const auto* code_str = R"(
    (
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
      (invoke-static () "LWhat;.ever:()V")
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
      (move v1 v0)
      (invoke-static () "LWhat;.ever:()V")
      (sget "LBar;.x:I")
      (move-result-pseudo v0)
      (move v0 v1)
    )
  )";
  bool is_static = true;
  bool is_init_or_clinit = false;
  DexType* declaring_type = bar_creator.create()->get_type();
  test(Scope{type_class(type::java_lang_Object()), type_class(declaring_type)},
       code_str, expected_str, 1, is_static, is_init_or_clinit, declaring_type);
}

TEST_F(CommonSubexpressionEliminationTest, tracked_final_field_within_init) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());

  DexField::make_field("LBar;.x:I")->make_concrete(ACC_PUBLIC | ACC_FINAL);

  const auto* code_str = R"(
    (
      (load-param-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = code_str;
  bool is_static = false;
  bool is_init_or_clinit = true;
  DexType* declaring_type = bar_creator.create()->get_type();
  test(Scope{type_class(type::java_lang_Object()), type_class(declaring_type)},
       code_str, expected_str, 0, is_static, is_init_or_clinit, declaring_type);
}

TEST_F(CommonSubexpressionEliminationTest, untracked_final_field_outside_init) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());

  DexField::make_field("LBar;.x:I")->make_concrete(ACC_PUBLIC | ACC_FINAL);

  const auto* code_str = R"(
    (
      (load-param-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
        (move v2 v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
      (move v1 v2)
    )
  )";
  bool is_static = false;
  bool is_init_or_clinit = false;
  DexType* declaring_type = bar_creator.create()->get_type();
  test(Scope{type_class(type::java_lang_Object()), type_class(declaring_type)},
       code_str, expected_str, 1, is_static, is_init_or_clinit, declaring_type);
}

TEST_F(CommonSubexpressionEliminationTest, phi_node) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (if-eqz v0 :L1)
      (add-int v3 v1 v2)
      (:L2)
      (add-int v5 v1 v2)
      (return v5)
      (:L1)
      (add-int v4 v1 v2)
      (goto :L2)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (if-eqz v0 :L1)
      (add-int v3 v1 v2)
      (move v6 v3)
      (:L2)
      (add-int v5 v1 v2)
      (move v5 v6)
      (return v5)
      (:L1)
      (add-int v4 v1 v2)
      (move v6 v4)
      (goto :L2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, no_phi_node) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (const v1 1)
      (const v2 2)
      (if-eqz v0 :L1)
      (add-int v3 v1 v2)
      (:L2)
      (add-int v5 v1 v2)
      (return v5)
      (:L1)
      (sub-int v4 v1 v2)
      (goto :L2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, phi_node_sget) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (return v1)
      (:L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
      (goto :L2)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
      (move v3 v0)
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (move v1 v3)
      (return v1)
      (:L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
      (move v3 v2)
      (goto :L2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, phi_node_sget_memory_barrier) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v0)
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (return v3)
      (:L1)
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
      (invoke-static () "LWhat;.ever:()V")
      (goto :L2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, phi_node_sput_sget_forwarding) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L1)
      (sput v1 "LFoo;.s:I")
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (return v1)
      (:L1)
      (sput v1 "LFoo;.s:I")
      (goto :L2)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L1)
      (sput v1 "LFoo;.s:I")
      (move v2 v1)
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (move v1 v2)
      (return v1)
      (:L1)
      (sput v1 "LFoo;.s:I")
      (move v2 v1)
      (goto :L2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, phi_node_sput_sget_forwarding_try) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L1)
      (sput v1 "LFoo;.s:I")
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (return v1)
      (.try_start foo)
      (:L1)
      (sput v1 "LFoo;.s:I")
      (goto :L2)
      (.try_end foo)
      (.catch (foo))
      (move-exception v0)
      (goto :L2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest,
       phi_node_sput_sget_forwarding_memory_barrier) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eqz v0 :L1)
      (sput v1 "LFoo;.s:I")
      (:L2)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (return v1)
      (:L1)
      (sput v1 "LFoo;.s:I")
      (invoke-static () "LWhat;.ever:()V")
      (goto :L2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, untracked_finalish_field) {
  ClassCreator bar_creator(DexType::make_type("LBar;"));
  bar_creator.set_super(type::java_lang_Object());

  auto* finalish_field =
      DexField::make_field("LBar;.x:I")->make_concrete(ACC_PUBLIC);

  const auto* code_str = R"(
    (
      (load-param-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
        (move v2 v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v1)
      (move v1 v2)
    )
  )";
  bool is_static = false;
  bool is_init_or_clinit = false;
  auto* declaring_type = bar_creator.create()->get_type();
  auto* args = DexTypeList::make_type_list({});
  const auto* finalish_field_name = finalish_field->get_name();
  test(Scope{type_class(type::java_lang_Object()), type_class(declaring_type)},
       code_str, expected_str, 1, is_static, is_init_or_clinit, declaring_type,
       args, {finalish_field_name});
}

TEST_F(CommonSubexpressionEliminationTest, finalizable) {
  // CSE still happens for finalizable fields across barriers
  ClassCreator o_creator(DexType::make_type("LO;"));
  o_creator.set_super(type::java_lang_Object());

  // CSE will infer that x is finalizable
  [[maybe_unused]] auto* field_x =
      DexField::make_field("LO;.x:I")->make_concrete(ACC_PRIVATE);

  auto* init_method =
      DexMethod::make_method("LO;.<init>:()V")
          ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, false /* is_virtual */);
  init_method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 0)
      (iput v1 v0 "LO;.x:I")
      (return-void)
    )
  )"));
  o_creator.add_method(init_method);

  const auto* code_str = R"(
    (
      (const v0 0)
      (iget v0 "LO;.x:I")
      (move-result-pseudo v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LO;.x:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const v0 0)
      (iget v0 "LO;.x:I")
      (move-result-pseudo v1)
      (move v3 v1)
      (invoke-static () "LWhat;.ever:()V")
      (iget v0 "LO;.x:I")
      (move-result-pseudo v2)
      (move v2 v3)
    )
  )";
  test(Scope{type_class(type::java_lang_Object()), o_creator.create()},
       code_str,
       expected_str,
       1);
}

TEST_F(CommonSubexpressionEliminationTest, const_regression) {
  const auto* code_str = R"(
    (
      (load-param-object v3)
      (const v0 0)
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v1)
      (invoke-virtual (v1) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param-object v3)
      (const v0 0)
      ; (move v4 v0) -- this spurious move with a non-object type, competing
      ;                 with the -object use below, must not be introduced here
      (iput-object v0 v3 "Lcom/facebook/litho/Output;.mT:Ljava/lang/Object;")
      (const v0 0)
      (invoke-static (v0) "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
      (move-result-object v1)
      (invoke-virtual (v1) "Ljava/lang/Boolean;.booleanValue:()Z")
      (move-result v0)
      (const v0 0)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, if_lt) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (if-lt v0 v1 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v0 3)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, if_ltz) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (const v1 0)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (if-ltz v0 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (const v1 0)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v0 3)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, if_eq_commutative) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eq v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (if-eq v1 v0 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-eq v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v0 3)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

// The profile has 1 of the second test's 4 executions take the edge CSE
// proves dead, as the first test already found the values equal. All 4 now go
// to the other successor, so it gets all of them.
TEST_F(CommonSubexpressionEliminationTest, deadEdgeCountMovesToKeptSuccessor) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (.src_block "LFoo;.f:(II)I" 0 (10.0 1.0))
      (if-eq v0 v1 :L1)
      (.src_block "LFoo;.f:(II)I" 1 (6.0 1.0))
      (const v0 1)
      (return v0)
    (:L1)
      (.src_block "LFoo;.f:(II)I" 2 (4.0 1.0))
      (if-eq v1 v0 :L2)
      (.src_block "LFoo;.f:(II)I" 3 (1.0 1.0))
      (const v0 2)
      (return v0)
    (:L2)
      (.src_block "LFoo;.f:(II)I" 4 (3.0 1.0))
      (const v0 3)
      (return v0)
    )
  )";
  auto counts = dead_edge_counts(code_str, /* counts */ true);
  EXPECT_EQ(counts.count(3), 0u);
  EXPECT_EQ(counts.at(4), 4.0f);
  // Coverage values are left alone
  EXPECT_EQ(dead_edge_counts(code_str, /* counts */ false).at(4), 3.0f);
}

TEST_F(CommonSubexpressionEliminationTest, if_lt_negation) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (if-ge v0 v1 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-lt v0 v1 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v0 2)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, if_ne) {
  const auto* code_str = R"(
    (
      (load-param v0)
      (if-eq v0 v0 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v0 2)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (const v0 2)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 2);
}

TEST_F(CommonSubexpressionEliminationTest, if_lt_after_join) {
  // When control-flow joints from two paths, we lose the branch conditions.
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param v1)
      (if-lt v0 v1 :L1)
    (:L1)
      (if-lt v0 v1 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, if_lt_memory) {
  // When branch condition involve memory locations that get written to, we
  // cannot eliminate branches.
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v2)
      (if-lt v0 v2 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v3 42)
      (iput v3 v1 "LFoo;.a:I")
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v2)
      (if-lt v0 v2 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v2)
      (if-lt v0 v2 :L1)
      (const v0 1)
      (return v0)
    (:L1)
      (const v3 42)
      (iput v3 v1 "LFoo;.a:I")
      (move v4 v3)
      (iget v1 "LFoo;.a:I")
      (move-result-pseudo v2)
      (move v2 v4)
      (if-lt v0 v2 :L2)
      (const v0 2)
      (return v0)
    (:L2)
      (const v0 3)
      (return v0)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 1);
}

TEST_F(CommonSubexpressionEliminationTest, invoke_polymorphic_is_barrier) {
  const auto* code_str = R"(
    (
      (const v0 0)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
    )
  )";
  const auto* expected_str = code_str;
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 0);
}

// Calling a method handle twice runs its target twice, so the second result is
// not the first one.
TEST_F(CommonSubexpressionEliminationTest, invoke_polymorphic_is_not_pure) {
  const auto* code_str = R"(
    (
      (sget-object "LFoo;.h:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()I")
      (move-result v1)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()I")
      (move-result v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

// A method that calls a method handle may do anything, so two calls to it are
// not one.
TEST_F(CommonSubexpressionEliminationTest,
       caller_of_method_handle_is_not_pure) {
  ClassCreator creator(DexType::make_type("LMethodHandleCaller;"));
  creator.set_super(type::java_lang_Object());
  auto* callee =
      DexMethod::make_method(
          "LMethodHandleCaller;.call:(Ljava/lang/invoke/MethodHandle;)I")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  callee->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()I")
      (move-result v1)
      (return v1)
    )
  )"));
  creator.add_method(callee);
  auto* cls = creator.create();
  const auto* code_str = R"(
    (
      (sget-object "LFoo;.h:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LMethodHandleCaller;.call:(Ljava/lang/invoke/MethodHandle;)I")
      (move-result v1)
      (invoke-static (v0) "LMethodHandleCaller;.call:(Ljava/lang/invoke/MethodHandle;)I")
      (move-result v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object()), cls}, code_str, code_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, distinctMethodTypeConstants) {
  const auto* code_str = R"(
    (
      (const-method-type "(I)V")
      (move-result-pseudo-object v0)
      (const-method-type "(J)Z")
      (move-result-pseudo-object v1)
      (return-object v1)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

TEST_F(CommonSubexpressionEliminationTest, distinctMethodHandleConstants) {
  const auto* code_str = R"(
    (
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v0)
      (const-method-handle invoke-static "LBar;.b:()V")
      (move-result-pseudo-object v1)
      (return-object v1)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

// A pass may merge loads of one constant (see "Object identity" in
// DexMethodHandle.h), so CSE reuses the first load's result for the second,
// and the comparison is known to hold.
TEST_F(CommonSubexpressionEliminationTest, sameMethodTypeConstants) {
  const auto* code_str = R"(
    (
      (const-method-type "(I)V")
      (move-result-pseudo-object v0)
      (const-method-type "(I)V")
      (move-result-pseudo-object v1)
      (if-eq v0 v1 :same)
      (const v2 0)
      (return v2)
      (:same)
      (const v2 1)
      (return v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const-method-type "(I)V")
      (move-result-pseudo-object v0)
      (move-object v3 v0)
      (const-method-type "(I)V")
      (move-result-pseudo-object v1)
      (move-object v1 v3)
      (const v2 1)
      (return v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 3);
}

TEST_F(CommonSubexpressionEliminationTest, sameMethodHandleConstants) {
  const auto* code_str = R"(
    (
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v0)
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v1)
      (if-eq v0 v1 :same)
      (const v2 0)
      (return v2)
      (:same)
      (const v2 1)
      (return v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v0)
      (move-object v3 v0)
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v1)
      (move-object v1 v3)
      (const v2 1)
      (return v2)
    )
  )";
  // Makes every const-method-handle in `code` hold the first one's handle
  // object, as DexIdx does for the instructions that name one method handle
  // item of a dex file.
  auto share_method_handle = [](IRCode* code) {
    DexMethodHandle* method_handle = nullptr;
    for (auto& mie : InstructionIterable(code)) {
      if (!mie.insn->has_methodhandle()) {
        continue;
      }
      if (method_handle == nullptr) {
        method_handle = mie.insn->get_methodhandle();
      } else {
        mie.insn->set_methodhandle(method_handle);
      }
    }
  };
  test(Scope{type_class(type::java_lang_Object())}, code_str, expected_str, 3,
       /* is_static */ true, /* is_init_or_clinit */ false,
       /* declaring_type */ nullptr, DexTypeList::make_type_list({}),
       /* finalish_field_names */ {}, share_method_handle);
}

// The IR parser makes a new handle object for each instruction, so these
// equal handles are two DexMethodHandle objects. CSE keeps both loads, as for
// duplicate method handle items, which the dex format says "logically
// correspond to different method handle instances".
TEST_F(CommonSubexpressionEliminationTest, equalDistinctMethodHandleObjects) {
  const auto* code_str = R"(
    (
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v0)
      (const-method-handle invoke-static "LBar;.a:()V")
      (move-result-pseudo-object v1)
      (if-eq v0 v1 :same)
      (const v2 0)
      (return v2)
      (:same)
      (const v2 1)
      (return v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object())}, code_str, code_str, 0);
}

// interface I { void m(); }
// interface J extends I { default void m() { Foo.s = 1; } }
// class C implements J {}
// A call to I.m() on a C runs J.m(), so the call is a barrier for Foo.s.
TEST_F(CommonSubexpressionEliminationTest,
       sub_interface_default_method_is_barrier) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_m =
      DexMethod::make_method("LI;.m:()V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true /* is_virtual */);
  i_creator.add_method(i_m);
  DexClass* i_class = i_creator.create();

  ClassCreator j_creator(DexType::make_type("LJ;"));
  j_creator.set_super(type::java_lang_Object());
  j_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.add_interface(i_class->get_type());
  auto* j_m = DexMethod::make_method("LJ;.m:()V")
                  ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  j_m->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 1)
      (sput v1 "LFoo;.s:I")
      (return-void)
    )
  )"));
  j_creator.add_method(j_m);
  DexClass* j_class = j_creator.create();

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());
  c_creator.add_interface(j_class->get_type());
  DexClass* c_class = c_creator.create();

  const auto* code_str = R"(
    (
      (const v0 0)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (invoke-interface (v0) "LI;.m:()V")
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object()), i_class, j_class, c_class},
       code_str,
       code_str,
       0);
}

// Same as above, but C itself implements m().
TEST_F(CommonSubexpressionEliminationTest,
       class_method_implementing_sub_interface_is_barrier) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_m =
      DexMethod::make_method("LI;.m:()V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true /* is_virtual */);
  i_creator.add_method(i_m);
  DexClass* i_class = i_creator.create();

  ClassCreator j_creator(DexType::make_type("LJ;"));
  j_creator.set_super(type::java_lang_Object());
  j_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  j_creator.add_interface(i_class->get_type());
  DexClass* j_class = j_creator.create();

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());
  c_creator.add_interface(j_class->get_type());
  auto* c_m = DexMethod::make_method("LC;.m:()V")
                  ->make_concrete(ACC_PUBLIC, true /* is_virtual */);
  c_m->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (const v1 1)
      (sput v1 "LFoo;.s:I")
      (return-void)
    )
  )"));
  c_creator.add_method(c_m);
  DexClass* c_class = c_creator.create();

  const auto* code_str = R"(
    (
      (const v0 0)
      (sget "LFoo;.s:I")
      (move-result-pseudo v1)
      (invoke-interface (v0) "LI;.m:()V")
      (sget "LFoo;.s:I")
      (move-result-pseudo v2)
    )
  )";
  test(Scope{type_class(type::java_lang_Object()), i_class, j_class, c_class},
       code_str,
       code_str,
       0);
}

// Classes C and D implement the interface I and share only Object as a
// superclass.
static Scope make_interface_and_two_implementors() {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  DexClass* i_class = i_creator.create();
  Scope scope{type_class(type::java_lang_Object()), i_class};
  for (const auto* name : {"LC;", "LD;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_interface(i_class->get_type());
    scope.push_back(creator.create());
  }
  return scope;
}

// Store-to-load forwarding gives a load of a field the verifier type of the
// stored value, which can be narrower than the field's type. ART's verifier
// merges C[] and D[] to Object[], which it does not accept as an I[], so the
// loads, which give both values the type I[], must stay. This is how javac
// compiles `sink(b ? h.items : h.other)` after storing a C[] in `h.items` and
// a D[] in `h.other`.
TEST_F(CommonSubexpressionEliminationTest,
       iput_iget_of_interface_array_not_forwarded) {
  auto scope = make_interface_and_two_implementors();
  DexField::make_field("LHolder;.items:[LI;")->make_concrete(ACC_PUBLIC);
  DexField::make_field("LHolder;.other:[LI;")->make_concrete(ACC_PUBLIC);
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (load-param-object v2)
      (load-param-object v3)
      (iput-object v2 v1 "LHolder;.items:[LI;")
      (iput-object v3 v1 "LHolder;.other:[LI;")
      (if-eqz v0 :L1)
      (iget-object v1 "LHolder;.items:[LI;")
      (move-result-pseudo-object v0)
      (:L2)
      (invoke-static (v0) "LRepro;.sink:([LI;)V")
      (return-void)
      (:L1)
      (iget-object v1 "LHolder;.other:[LI;")
      (move-result-pseudo-object v0)
      (goto :L2)
    )
  )";
  test(scope, code_str, code_str, 0);
}

// Same as above, with static fields.
TEST_F(CommonSubexpressionEliminationTest,
       sput_sget_of_interface_array_not_forwarded) {
  auto scope = make_interface_and_two_implementors();
  DexField::make_field("LRepro;.f:[LI;")
      ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  DexField::make_field("LRepro;.g:[LI;")
      ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (load-param-object v2)
      (sput-object v1 "LRepro;.f:[LI;")
      (sput-object v2 "LRepro;.g:[LI;")
      (if-eqz v0 :L1)
      (sget-object "LRepro;.f:[LI;")
      (move-result-pseudo-object v0)
      (:L2)
      (invoke-static (v0) "LRepro;.sink:([LI;)V")
      (return-void)
      (:L1)
      (sget-object "LRepro;.g:[LI;")
      (move-result-pseudo-object v0)
      (goto :L2)
    )
  )";
  test(scope, code_str, code_str, 0);
}

// A C[] stored on one path and a D[] on the other: forwarding them would merge
// them in the register that carries the stored value to the load. This is how
// javac compiles `if (b) h.items = cs; else h.items = ds; sink(h.items);`.
TEST_F(CommonSubexpressionEliminationTest,
       iput_iget_of_interface_array_stored_on_two_paths_not_forwarded) {
  auto scope = make_interface_and_two_implementors();
  DexField::make_field("LHolder;.items:[LI;")->make_concrete(ACC_PUBLIC);
  const auto* code_str = R"(
    (
      (load-param-object v0)
      (load-param v1)
      (load-param-object v2)
      (load-param-object v3)
      (if-eqz v1 :L1)
      (iput-object v2 v0 "LHolder;.items:[LI;")
      (:L2)
      (iget-object v0 "LHolder;.items:[LI;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LRepro;.sink:([LI;)V")
      (return-void)
      (:L1)
      (iput-object v3 v0 "LHolder;.items:[LI;")
      (goto :L2)
    )
  )";
  test(scope, code_str, code_str, 0);
}

/*
 * interface X {}
 * interface Y {}
 * interface I extends X, Y {}
 * class A implements X {}
 * class B extends A implements Y {}
 * class Holder { A[] f; I[] g; }
 *
 * static void merge(boolean c, Holder h, B[] bs, I[] is) {
 *   h.f = bs;
 *   h.g = is;
 *   sinkX(c ? h.f : h.g);
 * }
 *
 * The loads give the merge A[] and I[], an array of X. Forwarding `bs` would
 * give it B[] and I[] instead, and B implements Y too: a verifier that merges
 * a class and an interface to an interface of the class may pick Y[], which
 * `sinkX` does not accept. So a field of an array of a class with an
 * interface among its supertypes is not forwarded either.
 */
TEST_F(CommonSubexpressionEliminationTest,
       iput_iget_of_array_of_class_with_interface_not_forwarded) {
  auto make_type = [](const char* name, DexType* super,
                      const std::vector<DexType*>& interfaces,
                      bool is_interface) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    if (is_interface) {
      creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    }
    for (auto* interface : interfaces) {
      creator.add_interface(interface);
    }
    return creator.create();
  };
  auto* object = type::java_lang_Object();
  auto* x = make_type("LX;", object, {}, true);
  auto* y = make_type("LY;", object, {}, true);
  auto* i = make_type("LI;", object, {x->get_type(), y->get_type()}, true);
  auto* a = make_type("LA;", object, {x->get_type()}, false);
  auto* b = make_type("LB;", a->get_type(), {y->get_type()}, false);
  Scope scope{type_class(object), x, y, i, a, b};
  DexField::make_field("LHolder;.f:[LA;")->make_concrete(ACC_PUBLIC);
  DexField::make_field("LHolder;.g:[LI;")->make_concrete(ACC_PUBLIC);
  const auto* code_str = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (load-param-object v2)
      (load-param-object v3)
      (iput-object v2 v1 "LHolder;.f:[LA;")
      (iput-object v3 v1 "LHolder;.g:[LI;")
      (if-eqz v0 :L1)
      (iget-object v1 "LHolder;.f:[LA;")
      (move-result-pseudo-object v0)
      (:L2)
      (invoke-static (v0) "LRepro;.sinkX:([LX;)V")
      (return-void)
      (:L1)
      (iget-object v1 "LHolder;.g:[LI;")
      (move-result-pseudo-object v0)
      (goto :L2)
    )
  )";
  test(scope, code_str, code_str, 0);
}

// P has no interface among its supertypes: arrays of subclasses of P merge to
// an array of a class that is still a P, so a value stored in a field of type
// P[] is still forwarded.
TEST_F(CommonSubexpressionEliminationTest,
       iput_iget_of_array_of_class_without_interface_forwarded) {
  ClassCreator p_creator(DexType::make_type("LP;"));
  p_creator.set_super(type::java_lang_Object());
  Scope scope{type_class(type::java_lang_Object()), p_creator.create()};
  DexField::make_field("LHolder;.ps:[LP;")->make_concrete(ACC_PUBLIC);
  const auto* code_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (iput-object v1 v0 "LHolder;.ps:[LP;")
      (iget-object v0 "LHolder;.ps:[LP;")
      (move-result-pseudo-object v2)
      (return-object v2)
    )
  )";
  const auto* expected_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (iput-object v1 v0 "LHolder;.ps:[LP;")
      (move-object v3 v1)
      (iget-object v0 "LHolder;.ps:[LP;")
      (move-result-pseudo-object v2)
      (move-object v2 v3)
      (return-object v2)
    )
  )";
  test(scope, code_str, expected_str, 1);
}

// In a method that also returns, a closed loop whose head is a switch gets a
// ghost edge to the synthetic exit block once the exit block is calculated.
// Constant propagation calculates it and leaves it in place, and the Shrinker
// then runs CSE on the same CFG. The switch never takes the ghost edge, so no
// case condition applies to it.
namespace {

// Runs the Shrinker's constant propagation and then its CSE on `method`, the
// way passes that use the Shrinker do.
cse_impl::Stats shrink_with_const_prop_and_cse(DexMethod* method) {
  ClassCreator creator(method->get_class());
  creator.set_super(type::java_lang_Object());
  creator.add_method(method);
  DexStore store("store");
  store.add_classes({creator.create()});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  ConfigFiles conf(Json::nullValue);
  shrinker::ShrinkerConfig shrinker_config;
  shrinker_config.run_const_prop = true;
  shrinker_config.run_cse = true;
  shrinker_config.compute_pure_methods = false;
  shrinker::Shrinker shrinker(stores, scope, init_classes_with_side_effects,
                              conf, shrinker_config, /* min_sdk */ 0);
  method->get_code()->build_cfg();
  shrinker.shrink_method(method);
  return shrinker.get_cse_stats();
}

} // namespace

TEST_F(CommonSubexpressionEliminationTest, switch_loop_head_with_exit_block) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.test:(I)V"
      (
        (load-param v0)
        (if-eqz v0 :ret)
        (:loop)
        (switch v0 (:a :b))
        (invoke-static () "LFoo;.d:()V")
        (goto :loop)
        (:a 1)
        (add-int v1 v0 v0)
        (add-int v2 v0 v0)
        (invoke-static (v1 v2) "LFoo;.a:(II)V")
        (goto :loop)
        (:b 2)
        (invoke-static () "LFoo;.b:()V")
        (goto :loop)
        (:ret)
        (return-void)
      )
    )
  )");
  EXPECT_EQ(shrink_with_const_prop_and_cse(method).instructions_eliminated, 1);
}

// A closed loop whose head is an if gets a ghost edge too. CSE knows that the
// branch to :a is never taken; it removes that branch edge and keeps the ghost
// edge.
TEST_F(CommonSubexpressionEliminationTest, if_loop_head_with_exit_block) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.test:(II)V"
      (
        (load-param v0)
        (load-param v1)
        (if-eq v0 v1 :ret)
        (:loop)
        (if-eq v0 v1 :a)
        (invoke-static () "LFoo;.b:()V")
        (goto :loop)
        (:a)
        (invoke-static () "LFoo;.a:()V")
        (goto :loop)
        (:ret)
        (return-void)
      )
    )
  )");
  EXPECT_EQ(shrink_with_const_prop_and_cse(method).branches_eliminated, 1);
}

TEST_F(CommonSubexpressionEliminationTest,
       interface_method_implemented_by_missing) {
  // `LMissing;` has no definition and may declare `getX()I`, which `LD;`
  // inherits as its implementation of `LI;.getX`. It may have side effects,
  // although `LE;.getX`, the only implementation in the program, does not.
  [[maybe_unused]] auto* field_x =
      DexField::make_field("LE;.x:I")->make_concrete(ACC_PRIVATE);
  Scope scope{type_class(type::java_lang_Object())};
  for (const auto* cls_str : {
           R"((interface (public) "LI;" (method "LI;.getX:()I")))",
           R"((class (public) "LD;" extends "LMissing;" implements ("LI;")))",
           R"((class (public) "LE;" implements ("LI;")
                (method (public) "LE;.getX:()I"
                  ((load-param-object v0)
                   (iget v0 "LE;.x:I")
                   (move-result-pseudo v1)
                   (return v1)))))",
       }) {
    scope.push_back(assembler::class_from_string(cls_str));
  }

  const auto* code_str = R"(
    (
      (const v0 0)
      (invoke-interface (v0) "LI;.getX:()I")
      (move-result v1)
      (invoke-interface (v0) "LI;.getX:()I")
      (move-result v1)
    )
  )";
  test(scope, code_str, code_str, 0);
}
