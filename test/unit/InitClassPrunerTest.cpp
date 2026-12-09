/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexAsm.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InitClassPruner.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"

struct InitClassPrunerTest : public RedexTest {
  DexType* a_type;
  DexType* b_type;
  DexType* c_type;
  DexType* d_type;
  InitClassPrunerTest() {
    // The tests need java.lang.Object to resolve to a DexClass to build a
    // proper scope.
    create_object_class();

    a_type = DexType::make_type("LA;");
    b_type = DexType::make_type("LB;");
    c_type = DexType::make_type("LC;");
    d_type = DexType::make_type("LD;");
    ClassCreator a_creator(a_type);
    a_creator.set_super(type::java_lang_Object());
    ClassCreator b_creator(b_type);
    b_creator.set_super(a_type);
    ClassCreator c_creator(c_type);
    c_creator.set_super(b_type);
    ClassCreator d_creator(d_type);
    d_creator.set_super(c_type);
    a_creator.create();
    b_creator.create();
    c_creator.create();
    d_creator.create();
    add_clinit(b_type);
    add_clinit(c_type);
    add_ifield(c_type);
  }

  void add_clinit(DexType* type) {
    const auto* clinit_name = DexString::make_string("<clinit>");
    auto* void_args = DexTypeList::make_type_list({});
    auto* void_void = DexProto::make_proto(type::_void(), void_args);
    auto* clinit = dynamic_cast<DexMethod*>(
        DexMethod::make_method(type, clinit_name, void_void));
    clinit->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_CONSTRUCTOR, false);
    clinit->set_code(std::make_unique<IRCode>());
    auto* code = clinit->get_code();
    auto* method = DexMethod::make_method("Lunknown;.unknown:()V");
    code->push_back(dex_asm::dasm(OPCODE_INVOKE_STATIC, method, {}));
    code->push_back(dex_asm::dasm(OPCODE_RETURN_VOID));
    type_class(type)->add_method(clinit);
  }

  void add_ifield(DexType* type) {
    const auto* ifield_name = DexString::make_string("existing_field");
    auto* field = dynamic_cast<DexField*>(
        DexField::make_field(type, ifield_name, type::_int()));
    field->make_concrete(ACC_PUBLIC);
    type_class(type)->add_field(field);
  }

  // Runs `InitClassPruner` on `ircode` as the code of a method declared by
  // `declaring_type` (a static method if `is_static`).
  void run_init_class_pruner(
      IRCode* ircode,
      const Scope& more_classes = {},
      bool is_static = false,
      const DexType* declaring_type = type::java_lang_Object()) {
    Scope scope{type_class(type::java_lang_Object()), type_class(a_type),
                type_class(b_type), type_class(c_type), type_class(d_type)};
    scope.insert(scope.end(), more_classes.begin(), more_classes.end());
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ true);
    ircode->build_cfg();
    init_classes::InitClassPruner init_class_pruner(
        init_classes_with_side_effects, is_static, declaring_type,
        ircode->cfg());
    init_class_pruner.apply();
    ircode->clear_cfg();
  }

  ~InitClassPrunerTest() {}
};

TEST_F(InitClassPrunerTest, remove_if_no_side_effects) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LA;")
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, keep_if_side_effects) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LB;")
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (init-class "LB;")
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, refine_if_base_side_effects) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LD;")
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, remove_reundant_forward) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (init-class "LB;")
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(
    InitClassPrunerTest,
    remove_init_class_before_instruction_that_triggers_static_initialization) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(
    InitClassPrunerTest,
    remove_init_class_before_instruction_that_triggers_static_initialization2) {
  // instructions with no init-class type demand can be interspersed
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (nop)
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (nop)
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, invoke_clears_last_init_class_domain) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (invoke-static () "LD;.foo:()I")
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// invoke-polymorphic and invoke-custom run unknown code, which may observe
// whether a static initializer ran.
TEST_F(InitClassPrunerTest, method_handle_call_clears_last_init_class_domain) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (init-class "LC;")
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (new-instance "LC;")
      (move-result-pseudo-object v1)
      (return-void)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, call_site_call_clears_last_init_class_domain) {
  auto code = assembler::ircode_from_string(R"(
    (
      (init-class "LC;")
      (invoke-static () "LFoo;.placeholder:()V")
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  redex::make_invoke_custom(code.get(), "run", "()V");
  auto expected_code = std::make_unique<IRCode>(*code);

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(InitClassPrunerTest, remove_after_ifield_access) {
  auto code = assembler::ircode_from_string(R"(
    (
      (iget v0 "LC;.existing_field:I")
      (move-result-pseudo v0)
      (init-class "LC;")
      (return-void)
    )
  )");
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (iget v0 "LC;.existing_field:I")
      (move-result-pseudo v0)
      (return-void)
    )
  )");

  run_init_class_pruner(code.get());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

// `E.m()` resolves to the abstract `I.m()`, but calling it initializes only `E`
// and its superclasses, not `I`.
TEST_F(InitClassPrunerTest, keep_after_invoke_virtual_resolved_to_interface) {
  auto* i_type = DexType::make_type("LI;");
  ClassCreator i_creator(i_type);
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.add_method(DexMethod::make_method("LI;.m:()V")
                           ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true));
  auto* i_cls = i_creator.create();
  add_clinit(i_type);
  ClassCreator e_creator(DexType::make_type("LE;"));
  e_creator.set_super(type::java_lang_Object());
  e_creator.add_interface(i_type);
  auto* e_cls = e_creator.create();
  auto code = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (invoke-virtual (v0) "LE;.m:()V")
      (init-class "LI;")
      (return-void)
    )
  )");
  auto expected_code = std::make_unique<IRCode>(*code);

  run_init_class_pruner(code.get(), {i_cls, e_cls});
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

namespace {

// Creates interface `I` declaring the method that `method` (assembler text)
// describes, and returns that method; callers add `I`'s <clinit>.
DexMethod* make_interface_method(const std::string& method) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* m = assembler::method_from_string(method);
  i_creator.add_method(m);
  i_creator.create();
  return m;
}

} // namespace

// An interface's instance methods can run before the interface has started
// initializing: in `class C extends B implements I`, `B.<clinit>` may call
// `I.m()` on a `C` before `I` is initialized, so the `init-class` in `I.m()`
// must stay.
TEST_F(InitClassPrunerTest, keep_init_class_of_interface_in_default_method) {
  auto* m = make_interface_method(R"(
    (method (public) "LI;.m:()V"
     (
      (load-param-object v0)
      (init-class "LI;")
      (return-void)
     )
    )
  )");
  add_clinit(m->get_class());
  auto expected_code = std::make_unique<IRCode>(*m->get_code());

  run_init_class_pruner(m->get_code(), {type_class(m->get_class())},
                        is_static(m), m->get_class());
  EXPECT_CODE_EQ(m->get_code(), expected_code.get());
}

// The same holds for a private instance method of the interface.
TEST_F(InitClassPrunerTest, keep_init_class_of_interface_in_private_method) {
  auto* m = make_interface_method(R"(
    (method (private) "LI;.m:()V"
     (
      (load-param-object v0)
      (init-class "LI;")
      (return-void)
     )
    )
  )");
  add_clinit(m->get_class());
  auto expected_code = std::make_unique<IRCode>(*m->get_code());

  run_init_class_pruner(m->get_code(), {type_class(m->get_class())},
                        is_static(m), m->get_class());
  EXPECT_CODE_EQ(m->get_code(), expected_code.get());
}

// A static method of an interface runs only after the interface has started
// initializing.
TEST_F(InitClassPrunerTest, remove_init_class_of_interface_in_static_method) {
  auto* m = make_interface_method(R"(
    (method (public static) "LI;.m:()V"
     (
      (init-class "LI;")
      (return-void)
     )
    )
  )");
  add_clinit(m->get_class());
  auto expected_code = assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )");

  run_init_class_pruner(m->get_code(), {type_class(m->get_class())},
                        is_static(m), m->get_class());
  EXPECT_CODE_EQ(m->get_code(), expected_code.get());
}
