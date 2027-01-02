/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "TypeInference.h"
#include "TypeUtil.h"

using namespace testing;

class TypeInferenceTest : public RedexTest {};

TEST_F(TypeInferenceTest, const0) {
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.bar:()V"
     (
      (load-param-object v1) ; 'this' argument
      (iget-object v1 "LFoo;.a:LBar;")
      (move-result-pseudo-object v0)
      (const v0 0)
      (invoke-interface (v0) "LBaz;.heh:()V")  ; v0 should not be LBar type
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  type_inference::TypeInference inference(cfg);
  inference.run(method);
  auto& envs = inference.get_type_environments();
  for (auto& mie : InstructionIterable(cfg)) {
    auto* insn = mie.insn;
    if (opcode::is_a_method_invoke(insn->opcode())) {
      auto& env = envs.at(insn);
      auto dex_type = env.get_dex_type(insn->src(0));
      if (dex_type && *dex_type != type::java_lang_Object()) {
        EXPECT_TRUE(DexType::get_type("LBar;") != *dex_type);
      }
    }
  }
}

// With polymorphic_zero_constants, an int read of `const v0 0` leaves v0 the
// null reference it also is.
TEST_F(TypeInferenceTest, zeroReadAsIntStaysNull) {
  g_redex->polymorphic_zero_constants = true;
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(I)V"
     (
      (load-param v1)
      (const v0 0)
      (add-int v2 v0 v1)
      (invoke-static (v0) "LFoo;.sink:(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  type_inference::TypeInference inference(code->cfg());
  inference.run(method);
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      const auto& env = inference.get_type_environments().at(mie.insn);
      EXPECT_EQ(IRType::ZERO, env.get_type(mie.insn->src(0)).element());
      EXPECT_TRUE(env.get_type_domain(mie.insn->src(0)).is_null());
      return;
    }
  }
  ADD_FAILURE() << "no sink call";
}

/*
 * const-string and const-class either produce a reference or throw, so their
 * results are never null, and both java.lang.String and java.lang.Class are
 * final, so the inferred type is exact. That exactness is what puts them in
 * the small set domain: it is only populated for types we know precisely.
 */
TEST_F(TypeInferenceTest, constStringAndConstClassAreNotNullAndExact) {
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.bar:()V"
     (
      (load-param-object v2) ; 'this' argument
      (const-string "s")
      (move-result-pseudo-object v0)
      (const-class "LBar;")
      (move-result-pseudo-object v1)
      (invoke-static (v0 v1) "LBaz;.heh:(Ljava/lang/String;Ljava/lang/Class;)V")
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  type_inference::TypeInference inference(cfg);
  inference.run(method);
  auto& envs = inference.get_type_environments();

  bool checked = false;
  for (auto& mie : InstructionIterable(cfg)) {
    auto* insn = mie.insn;
    if (!opcode::is_a_method_invoke(insn->opcode())) {
      continue;
    }
    auto& env = envs.at(insn);
    for (auto [reg, expected] :
         {std::make_pair(insn->src(0), type::java_lang_String()),
          std::make_pair(insn->src(1), type::java_lang_Class())}) {
      auto domain = env.get_type_domain(reg);
      EXPECT_TRUE(domain.is_not_null());
      EXPECT_EQ(expected, *domain.get_dex_type());
      // Exact type, so it is tracked in the small set domain as well.
      ASSERT_FALSE(domain.get_set_domain().is_top());
      EXPECT_EQ(1, domain.get_type_set().size());
      EXPECT_TRUE(domain.get_type_set().contains(expected));
    }
    checked = true;
  }
  EXPECT_TRUE(checked);
}

// `invoke-polymorphic` passes and returns the types of its call-site
// prototype, here an int and a long.
TEST_F(TypeInferenceTest, invokePolymorphicUsesCallSiteProto) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;)V"
     (
      (load-param-object v0)
      (const v1 7)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(I)J")
      (move-result-wide v2)
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  type_inference::TypeInference inference(code->cfg());
  inference.run(method);
  bool checked = false;
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_RETURN_VOID) {
      checked = true;
      const auto& env = inference.get_type_environments().at(mie.insn);
      EXPECT_EQ(env.get_type(2), type_inference::TypeDomain(IRType::LONG1));
      EXPECT_EQ(env.get_type(3), type_inference::TypeDomain(IRType::LONG2));
    }
  }
  EXPECT_TRUE(checked);
}

// `invoke-custom` passes and returns the types of its call site's method
// type, and has no receiver.
TEST_F(TypeInferenceTest, invokeCustomUsesCallSiteMethodType) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:(J)V"
     (
      (load-param-wide v0)
      (invoke-static (v0) "LFoo;.placeholder:(J)V")
      (move-result-object v2)
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  redex::make_invoke_custom(code, "get", "(J)Ljava/util/function/Supplier;");
  code->build_cfg();
  type_inference::TypeInference inference(code->cfg());
  inference.run(method);
  bool checked = false;
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_RETURN_VOID) {
      checked = true;
      const auto& env = inference.get_type_environments().at(mie.insn);
      EXPECT_EQ(env.get_type(0), type_inference::TypeDomain(IRType::LONG1));
      EXPECT_EQ(env.get_type(2), type_inference::TypeDomain(IRType::REFERENCE));
      ASSERT_TRUE(env.get_dex_type(2));
      EXPECT_EQ(*env.get_dex_type(2),
                DexType::get_type("Ljava/util/function/Supplier;"));
    }
  }
  EXPECT_TRUE(checked);
}

// `const-method-handle` loads some subclass of MethodHandle, and
// `const-method-type` loads a MethodType, which is final, so it is that exact
// class and never null.
TEST_F(TypeInferenceTest, constMethodHandleAndType) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.bar:()V"
     (
      (const-method-handle invoke-instance "Ljava/lang/Object;.hashCode:()I")
      (move-result-pseudo-object v0)
      (const-method-type "(CSJ)Z")
      (move-result-pseudo-object v1)
      (return-void)
     )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  type_inference::TypeInference inference(code->cfg());
  inference.run(method);
  bool checked = false;
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_RETURN_VOID) {
      checked = true;
      const auto& env = inference.get_type_environments().at(mie.insn);
      ASSERT_TRUE(env.get_dex_type(0));
      ASSERT_TRUE(env.get_dex_type(1));
      EXPECT_EQ(*env.get_dex_type(0),
                DexType::get_type("Ljava/lang/invoke/MethodHandle;"));
      // Not the exact class.
      EXPECT_TRUE(env.get_type_domain(0).get_set_domain().is_top());
      const auto* method_type =
          DexType::get_type("Ljava/lang/invoke/MethodType;");
      EXPECT_EQ(*env.get_dex_type(1), method_type);
      EXPECT_TRUE(env.get_type_domain(1).is_not_null());
      EXPECT_TRUE(env.get_type_domain(1).get_type_set().contains(method_type));
    }
  }
  EXPECT_TRUE(checked);
}

/*
 * A caught exception has the join of its handler's catch types, where a
 * catch-all stands for Throwable. Where Redex cannot join them, as for two
 * classes it does not see, it is a nullable Throwable.
 */
TEST_F(TypeInferenceTest, moveExceptionTypes) {
  if (type_class(type::java_lang_Throwable()) == nullptr) {
    ClassCreator creator(type::java_lang_Throwable());
    creator.set_super(type::java_lang_Object());
    creator.set_external();
    creator.create();
  }
  ClassCreator my_exception(DexType::make_type("LMyException;"));
  my_exception.set_super(type::java_lang_Throwable());
  my_exception.create();
  for (const auto* name : {"LKnown1;", "LKnown2;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(DexType::make_type("LMyException;"));
    creator.create();
  }
  auto caught_type = [](const std::string& catches) {
    auto* method = DexMethod::make_method("LFoo;.bar:()V")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string(R"(
      (
        (.try_start a)
        (invoke-static () "LFoo;.baz:()V")
        (.try_end a)
        (.try_start b)
        (invoke-static () "LFoo;.qux:()V")
        (.try_end b)
        (return-void)
        )" + catches + R"(
        (move-exception v0)
        (invoke-static (v0) "LFoo;.sink:(Ljava/lang/Throwable;)V")
        (return-void)
      )
    )"));
    auto* code = method->get_code();
    code->build_cfg();
    type_inference::TypeInference inference(code->cfg());
    inference.run(method);
    for (auto& mie : InstructionIterable(code->cfg())) {
      if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
          mie.insn->get_method()->get_name()->str() == "sink") {
        return inference.get_type_environments().at(mie.insn).get_type_domain(
            mie.insn->src(0));
      }
    }
    ADD_FAILURE() << "no sink call";
    return DexTypeDomain::top();
  };
  const auto known =
      caught_type(R"((.catch (a) "LKnown1;") (.catch (b) "LKnown2;"))");
  EXPECT_EQ(known.get_dex_type(), DexType::get_type("LMyException;"));
  EXPECT_TRUE(known.is_nullable());
  const auto catch_all = caught_type("(.catch (a)) (.catch (b))");
  EXPECT_EQ(catch_all.get_dex_type(), type::java_lang_Throwable());
  EXPECT_TRUE(catch_all.is_nullable());
  const auto unseen = caught_type(R"((.catch (a) "LE1;") (.catch (b) "LE2;"))");
  EXPECT_EQ(unseen.get_dex_type(), type::java_lang_Throwable());
  EXPECT_TRUE(unseen.is_nullable());
}

TEST_F(TypeInferenceTest,
       return_typedef_of_interface_method_implemented_by_missing) {
  // `LMissing;` has no definition and may declare `get()I`, which `LD;`
  // inherits as its implementation of `LI;.get`. That method carries no
  // annotation, so the result of a call of `LI;.get` has no typedef, although
  // `LI;.get` itself, with no implementation in the input, is annotated.
  auto* safe_int_def = DexType::make_type("LSafeIntDef;");
  ClassCreator anno_cc(DexType::make_type("LMyIntDef;"));
  anno_cc.set_super(type::java_lang_Object());
  anno_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT |
                     ACC_ANNOTATION);
  auto* anno_cls = anno_cc.create();
  auto anno_cls_set = std::make_unique<DexAnnotationSet>();
  anno_cls_set->add_annotation(
      std::make_unique<DexAnnotation>(safe_int_def, DAV_RUNTIME));
  ASSERT_TRUE(anno_cls->attach_annotation_set(std::move(anno_cls_set)));

  auto* get = dynamic_cast<DexMethod*>(DexMethod::make_method("LI;.get:()I"));
  auto anno_set = std::make_unique<DexAnnotationSet>();
  anno_set->add_annotation(
      std::make_unique<DexAnnotation>(anno_cls->get_type(), DAV_RUNTIME));
  ASSERT_TRUE(get->attach_annotation_set(std::move(anno_set)));
  get->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  ClassCreator intf_cc(DexType::make_type("LI;"));
  intf_cc.set_super(type::java_lang_Object());
  intf_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_cc.add_method(get);
  Scope scope{
      anno_cls, intf_cc.create(),
      assembler::class_from_string(
          R"((class (public) "LD;" extends "LMissing;" implements ("LI;")))")};
  auto graph = method_override_graph::build_graph(scope);

  auto code = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (invoke-interface (v0) "LI;.get:()I")
      (move-result v1)
      (return v1)
    )
  )");
  code->build_cfg();
  type_inference::TypeInference inference(code->cfg(),
                                          /* skip_check_cast_upcasting */ false,
                                          {safe_int_def}, graph.get());
  inference.run(/* is_static */ true, DexType::make_type("LCaller;"),
                DexTypeList::make_type_list({DexType::make_type("LI;")}));
  const auto& envs = inference.get_type_environments();
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (opcode::is_a_return(mie.insn->opcode())) {
      EXPECT_EQ(envs.at(mie.insn).get_annotation(1), std::nullopt);
    }
  }
}
