/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodOverrideGraph.h"

#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "ClassHierarchy.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "Show.h"

namespace mog = method_override_graph;

class CallTargetsTest : public RedexTest {
 protected:
  // Creates `name` with superclass `super` and `methods`.
  static DexClass* make_class(const char* name,
                              const DexType* super,
                              const std::vector<DexMethod*>& methods,
                              DexAccessFlags access = ACC_PUBLIC,
                              const std::vector<const char*>& interfaces = {}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(const_cast<DexType*>(super));
    creator.set_access(access);
    for (const auto* interface : interfaces) {
      creator.add_interface(DexType::make_type(interface));
    }
    for (auto* method : methods) {
      creator.add_method(method);
    }
    return creator.create();
  }

  static DexMethod* returning_void(const std::string& name) {
    return assembler::method_from_string("(method (public) \"" + name +
                                         "\" ((load-param-object v0) "
                                         "(return-void)))");
  }

  static DexMethod* abstract(const char* name) {
    return DexMethod::make_method(name)->make_concrete(
        ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
  }

  static DexMethod* method(const char* name) {
    return DexMethod::get_method(name)->as_def();
  }

  // The targets of an `op` call of `ref` that resolves to `callee`, in
  // `scope`.
  static mog::CallTargets targets(const Scope& scope,
                                  IROpcode op,
                                  const char* ref,
                                  const char* callee) {
    auto graph = mog::build_graph(scope);
    const auto subtypes = build_subtype_maps(scope);
    return mog::resolve_call_targets(
        *graph, op, DexMethod::get_method(ref), method(callee),
        [&]() -> const SubtypeMaps& { return subtypes; });
  }

  static std::vector<std::string> names(const mog::CallTargets& targets) {
    std::vector<std::string> ret;
    ret.reserve(targets.methods.size());
    for (const auto* target : targets.methods) {
      ret.push_back(show(target));
    }
    return ret;
  }
};

// abstract class Base { abstract void m(); }
// class A extends Base { void m() {} }
// class B extends A { void m() {} }
// A call of Base.m() runs A.m() or B.m(), never the abstract Base.m().
TEST_F(CallTargetsTest, virtualCallRunsOverridesButNotAbstractCallee) {
  auto* base =
      make_class("LBase;", type::java_lang_Object(), {abstract("LBase;.m:()V")},
                 ACC_PUBLIC | ACC_ABSTRACT);
  auto* a = make_class("LA;", base->get_type(), {returning_void("LA;.m:()V")});
  auto* b = make_class("LB;", a->get_type(), {returning_void("LB;.m:()V")});

  auto result = targets({base, a, b}, OPCODE_INVOKE_VIRTUAL, "LBase;.m:()V",
                        "LBase;.m:()V");

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result),
            (std::vector<std::string>{"LA;.m:()V", "LB;.m:()V"}));
}

// class A { void m() {} }
// class B extends A { void m() {} }
// A call of B.m() runs only B.m(), and the callee comes first.
TEST_F(CallTargetsTest, virtualCallOnSubclassRunsOnlyItsMethod) {
  auto* a = make_class("LA;", type::java_lang_Object(),
                       {returning_void("LA;.m:()V")});
  auto* b = make_class("LB;", a->get_type(), {returning_void("LB;.m:()V")});

  auto result =
      targets({a, b}, OPCODE_INVOKE_VIRTUAL, "LB;.m:()V", "LB;.m:()V");

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result), (std::vector<std::string>{"LB;.m:()V"}));
}

// interface I { void m(); }
// class Base { public void m() {} }
// class Impl extends Base implements I {}
// A call of I.m() runs Base.m(), which Impl inherits.
TEST_F(CallTargetsTest, interfaceCallRunsInheritedImplementation) {
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* base = make_class("LBase;", type::java_lang_Object(),
                          {returning_void("LBase;.m:()V")});
  auto* impl = make_class("LImpl;", base->get_type(), {}, ACC_PUBLIC, {"LI;"});

  auto result = targets({i, base, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V",
                        "LI;.m:()V");

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result), (std::vector<std::string>{"LBase;.m:()V"}));
}

// interface I { void m(); }  // kept
// class Impl implements I { public void m() {} }
// A `Proxy` created at run time may implement I.
TEST_F(CallTargetsTest, callOfKeptInterfaceMethodIsUnknown) {
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  method("LI;.m:()V")->rstate.set_root();
  auto* impl =
      make_class("LImpl;", type::java_lang_Object(),
                 {returning_void("LImpl;.m:()V")}, ACC_PUBLIC, {"LI;"});

  auto result =
      targets({i, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V", "LI;.m:()V");

  ASSERT_TRUE(result.unknown);
  EXPECT_EQ(*result.unknown,
            "LI;.m:()V, which a class created at run time may implement");
}

// @interface A { int value(); }
// class Impl implements A { public int value() { return 1; } }
// The runtime creates the instances of A that reflection returns.
TEST_F(CallTargetsTest, callOfAnnotationMethodIsUnknown) {
  auto* a =
      make_class("LA;", type::java_lang_Object(), {abstract("LA;.value:()I")},
                 ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT | ACC_ANNOTATION);
  auto* impl = make_class("LImpl;", type::java_lang_Object(),
                          {assembler::method_from_string(R"(
                            (method (public) "LImpl;.value:()I"
                             ((load-param-object v0)
                              (const v1 1)
                              (return v1)))
                          )")},
                          ACC_PUBLIC, {"LA;"});

  auto result = targets({a, impl}, OPCODE_INVOKE_INTERFACE, "LA;.value:()I",
                        "LA;.value:()I");

  ASSERT_TRUE(result.unknown);
  EXPECT_EQ(*result.unknown,
            "LA;.value:()I, which a class created at run time may implement");
}

// interface I { void m(); }  // -keep interface I, which keeps no method
// class Impl implements I { public void m() {} }
// A `Proxy` created at run time may still implement I, so a call of I.m() may
// run code that is not in the app.
TEST_F(CallTargetsTest,
       callOfMethodOfRootInterfaceWithoutRootMethodsIsUnknown) {
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i->rstate.set_root();
  auto* impl =
      make_class("LImpl;", type::java_lang_Object(),
                 {returning_void("LImpl;.m:()V")}, ACC_PUBLIC, {"LI;"});

  auto result =
      targets({i, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V", "LI;.m:()V");

  EXPECT_TRUE(result.unknown);
}

// interface I { void m(); }
// interface Kept extends I {}  // a root
// class Impl implements I { public void m() {} }
// A `Proxy` for Kept implements I.m() too, so a call of I.m() may run code
// that is not in the app.
TEST_F(CallTargetsTest, callOfMethodOfInterfaceARootInterfaceExtendsIsUnknown) {
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* kept = make_class("LKept;", type::java_lang_Object(), {},
                          ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT, {"LI;"});
  kept->rstate.set_root();
  auto* impl =
      make_class("LImpl;", type::java_lang_Object(),
                 {returning_void("LImpl;.m:()V")}, ACC_PUBLIC, {"LI;"});

  auto result = targets({i, kept, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V",
                        "LI;.m:()V");

  EXPECT_TRUE(result.unknown);
}

// interface I { void m(); }
// class Impl extends LibBase implements I {}
// where the external class LibBase declares m(): a call of I.m() on an Impl
// runs an external method.
TEST_F(CallTargetsTest, implementationOutsideTheAppIsUnknown) {
  ClassCreator lib_creator(DexType::make_type("LLibBase;"));
  lib_creator.set_super(type::java_lang_Object());
  lib_creator.set_external();
  auto* lib_m =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LLibBase;.m:()V"));
  lib_m->set_access(ACC_PUBLIC);
  lib_m->set_virtual(true);
  lib_m->set_external();
  lib_creator.add_method(lib_m);
  lib_creator.create();
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* impl = make_class("LImpl;", DexType::get_type("LLibBase;"), {},
                          ACC_PUBLIC, {"LI;"});

  auto result =
      targets({i, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V", "LI;.m:()V");

  EXPECT_TRUE(result.unknown);
}

// interface I { void m(); }
// class Impl extends MissingBase implements I {}
// where MissingBase is missing from the input and may declare m(): which
// method a call of I.m() runs on an Impl is not known.
TEST_F(CallTargetsTest, receiverWithMissingSuperclassIsUnknown) {
  auto* i = make_class("LI;", type::java_lang_Object(), {abstract("LI;.m:()V")},
                       ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* impl = make_class("LImpl;", DexType::make_type("LMissingBase;"), {},
                          ACC_PUBLIC, {"LI;"});

  auto result =
      targets({i, impl}, OPCODE_INVOKE_INTERFACE, "LI;.m:()V", "LI;.m:()V");

  ASSERT_TRUE(result.unknown);
  EXPECT_EQ(*result.unknown,
            "LI;.m:()V, which on a LImpl; runs code that is not in the app");
}

// class Base { void m() {} }
// class Sub extends Base { void m() { super.m(); } }
// class SubSub extends Sub { void m() {} }
// The super call runs Base.m(); it also counts the overrides of Base.m(), and
// needs no subtypes.
TEST_F(CallTargetsTest, superCallRunsNamedMethodAndItsOverrides) {
  auto* base = make_class("LBase;", type::java_lang_Object(),
                          {returning_void("LBase;.m:()V")});
  auto* sub =
      make_class("LSub;", base->get_type(), {returning_void("LSub;.m:()V")});
  auto* sub_sub = make_class("LSubSub;", sub->get_type(),
                             {returning_void("LSubSub;.m:()V")});
  Scope scope{base, sub, sub_sub};
  auto graph = mog::build_graph(scope);

  auto result = mog::resolve_call_targets(
      *graph, OPCODE_INVOKE_SUPER, DexMethod::get_method("LBase;.m:()V"),
      method("LBase;.m:()V"), []() -> const SubtypeMaps& {
        ADD_FAILURE() << "a super call needs no subtypes";
        std::abort();
      });

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result),
            (std::vector<std::string>{"LBase;.m:()V", "LSub;.m:()V",
                                      "LSubSub;.m:()V"}));
}

// class A { void m() {} }
// class B extends A { void m() {} }
// class C extends B { void m() { super.m(); } }
// where the super call names A.m(): it runs B.m(), the method the lookup from
// C's superclass finds, and counts A.m() and its overrides too.
TEST_F(CallTargetsTest, superCallRunsMethodFoundFromSuperclass) {
  auto* a = make_class("LA;", type::java_lang_Object(),
                       {returning_void("LA;.m:()V")});
  auto* b = make_class("LB;", a->get_type(), {returning_void("LB;.m:()V")});
  auto* c = make_class("LC;", b->get_type(), {returning_void("LC;.m:()V")});
  Scope scope{a, b, c};
  auto graph = mog::build_graph(scope);
  const auto subtypes = build_subtype_maps(scope);

  auto result = mog::resolve_call_targets(
      *graph, OPCODE_INVOKE_SUPER, DexMethod::get_method("LA;.m:()V"),
      method("LB;.m:()V"), [&]() -> const SubtypeMaps& { return subtypes; });

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result),
            (std::vector<std::string>{"LB;.m:()V", "LA;.m:()V", "LC;.m:()V"}));
}

// interface J { default void m() {} }
// class Base implements J {}
// class Sub extends Base { void m() { super.m(); } }
// The super call names Base.m(), which Base inherits from J: it runs J.m(),
// and counts the overrides of J.m().
TEST_F(CallTargetsTest, superCallRunsInheritedDefaultMethod) {
  create_object_class();
  auto* j =
      make_class("LJ;", type::java_lang_Object(), {returning_void("LJ;.m:()V")},
                 ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* base =
      make_class("LBase;", type::java_lang_Object(), {}, ACC_PUBLIC, {"LJ;"});
  auto* sub =
      make_class("LSub;", base->get_type(), {returning_void("LSub;.m:()V")});
  Scope scope{j, base, sub};
  auto graph = mog::build_graph(scope);
  const auto subtypes = build_subtype_maps(scope);

  auto result = mog::resolve_call_targets(
      *graph, OPCODE_INVOKE_SUPER, DexMethod::make_method("LBase;.m:()V"),
      method("LJ;.m:()V"), [&]() -> const SubtypeMaps& { return subtypes; });

  EXPECT_FALSE(result.unknown);
  EXPECT_EQ(names(result),
            (std::vector<std::string>{"LJ;.m:()V", "LSub;.m:()V"}));
}
