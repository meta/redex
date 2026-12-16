/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include <gtest/gtest.h>

#include "ControlFlow.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "MethodDevirtualizer.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Walkers.h"

namespace {

DexClass* make_class(const std::string& name,
                     DexType* super,
                     const std::vector<std::string>& methods) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_access(ACC_PUBLIC);
  creator.set_super(super);
  for (const auto& method : methods) {
    creator.add_method(assembler::method_from_string(method));
  }
  return creator.create();
}

// `LFoo;` has the final methods `m` and `n` and the private method `p`, which
// do not use `this`, and the final method `self`, which returns it. Only the
// handles, keep rules and callers that each test adds refer to them.
class MethodDevirtualizerMethodHandleTest : public RedexTest {
 protected:
  void SetUp() override {
    create_object_class();
    m_foo = make_class("LFoo;", type::java_lang_Object(),
                       {R"((method (public final) "LFoo;.m:()V"
              ((load-param-object v0) (return-void))))",
                        R"((method (public final) "LFoo;.n:()V"
              ((load-param-object v0) (return-void))))",
                        R"((method (private) "LFoo;.p:()V"
              ((load-param-object v0) (return-void))))",
                        R"((method (public final) "LFoo;.self:()LFoo;"
              ((load-param-object v0) (return-object v0))))"});
    m_sub = make_class("LSub;", m_foo->get_type(), {});
  }

  void make_user(const std::string& code) {
    m_user = make_class(
        "LUser;", type::java_lang_Object(),
        {"(method (public static) \"LUser;.use:()V\" " + code + ")"});
  }

  // `LUser;.use(Foo foo)` calls `foo.m()` and is no_optimizations.
  void make_no_optimizations_user_calling_m() {
    m_user = make_class("LUser;", type::java_lang_Object(),
                        {R"((method (public static) "LUser;.use:(LFoo;)V"
              ((load-param-object v0)
               (invoke-virtual (v0) "LFoo;.m:()V")
               (return-void))))"});
    DexMethod::get_method("LUser;.use:(LFoo;)V")
        ->as_def()
        ->rstate.set_no_optimizations();
  }

  // The only invoke in the code of the method `descriptor`.
  static const IRInstruction* only_invoke(const char* descriptor) {
    const IRInstruction* invoke = nullptr;
    auto* method = DexMethod::get_method(descriptor)->as_def();
    for (const auto& mie :
         cfg::InstructionIterable(method->get_code()->cfg())) {
      if (opcode::is_a_method_invoke(mie.insn->opcode())) {
        EXPECT_EQ(invoke, nullptr);
        invoke = mie.insn;
      }
    }
    return invoke;
  }

  // `LUser;.use` still makes the call `invoke-virtual {v0}, LFoo;.m()V`.
  static void expect_user_calls_m_virtually() {
    const auto* invoke = only_invoke("LUser;.use:(LFoo;)V");
    ASSERT_NE(invoke, nullptr);
    EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_VIRTUAL);
    EXPECT_EQ(invoke->get_method(), DexMethod::get_method("LFoo;.m:()V"));
    EXPECT_EQ(invoke->srcs_size(), 1);
  }

  // Applies the ProGuard keep rules `rules` to the classes.
  void apply_keep_rules(const std::string& rules) {
    Scope scope{m_foo, m_sub, m_user};
    const ProguardMap pg_map;
    apply_deobfuscated_names({scope}, pg_map);
    keep_rules::ProguardConfiguration pg_config;
    std::istringstream rules_stream(rules);
    keep_rules::proguard_parser::parse(rules_stream, &pg_config);
    ASSERT_TRUE(pg_config.ok);
    keep_rules::process_proguard_rules(pg_map, scope, /* external */ {},
                                       pg_config,
                                       /* keep_all_annotation_classes */ false);
  }

  // Runs the devirtualizer with every kind of staticization enabled, on the
  // fixture's classes and `extra_classes`.
  void devirtualize(bool ignore_keep = false,
                    const std::vector<DexClass*>& extra_classes = {}) {
    Scope scope{m_foo, m_sub, m_user};
    scope.insert(scope.end(), extra_classes.begin(), extra_classes.end());
    walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
    UnorderedSet<DexType*> do_not_devirt_anno;
    MethodDevirtualizer devirtualizer(
        /* vmethods_not_using_this */ true, /* vmethods_using_this */ true,
        /* dmethods_not_using_this */ true, /* dmethods_using_this */ true,
        ignore_keep, do_not_devirt_anno);
    devirtualizer.devirtualize_methods(scope);
  }

  // Whether `LFoo;`'s method `name` is static; staticization changes its
  // prototype, so it is found by name.
  bool is_static_method(std::string_view name) const {
    for (auto* method : m_foo->get_all_methods()) {
      if (method->get_name()->str() == name) {
        return is_static(method);
      }
    }
    ADD_FAILURE() << "no method " << name;
    return false;
  }

  DexClass* m_foo{nullptr};
  DexClass* m_sub{nullptr};
  DexClass* m_user{nullptr};
};

} // namespace

// Making `m` static without `this` would leave the handle passing a receiver
// to a method that takes none.
TEST_F(MethodDevirtualizerMethodHandleTest, keepsVirtualMethodThatHandleCalls) {
  make_user(R"((
    (const-method-handle invoke-instance "LFoo;.m:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))");
  devirtualize();
  EXPECT_FALSE(is_static_method("m"));
  EXPECT_TRUE(is_static_method("n"));
}

// Making `self` static with `this` as its first parameter would give an
// invoke-static handle of it the method type (LFoo;)LFoo;, but the handle,
// which names it through the subclass, has the method type (LSub;)LFoo;.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsMethodUsingThisThatHandleCallsOnSubclass) {
  make_user(R"((
    (const-method-handle invoke-instance "LSub;.self:()LFoo;")
    (move-result-pseudo-object v0)
    (return-void)
  ))");
  devirtualize();
  EXPECT_FALSE(is_static_method("self"));
  EXPECT_TRUE(is_static_method("n"));
}

// The private method `p` is called through an invoke-direct handle in its own
// class.
TEST_F(MethodDevirtualizerMethodHandleTest, keepsPrivateMethodThatHandleCalls) {
  m_foo->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.use:()V"
      ((const-method-handle invoke-direct "LFoo;.p:()V")
       (move-result-pseudo-object v0)
       (return-void))))"));
  make_user("((return-void))");
  devirtualize();
  EXPECT_FALSE(is_static_method("p"));
  EXPECT_TRUE(is_static_method("n"));
}

// `ignore_keep` lets the devirtualizer ignore keep rules, not method handles.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsVirtualMethodThatHandleCallsWhenIgnoringKeepRules) {
  make_user(R"((
    (const-method-handle invoke-instance "LFoo;.m:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))");
  devirtualize(/* ignore_keep */ true);
  EXPECT_FALSE(is_static_method("m"));
  EXPECT_TRUE(is_static_method("n"));
}

// `-keep,allowobfuscation` lets `self` and `n` be renamed but keeps them, so
// reflection may still find them without their names, by their parameter
// types (for example `getDeclaredMethods()` filtered on
// `getParameterTypes()`), and call them on a receiver. Making `self` static
// would add the receiver to its parameters, and making `n` static would turn
// it from an instance method into a static one. `m`, which no rule keeps,
// becomes static.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsKeptObfuscatableMethodsInstanceMethods) {
  make_user("((return-void))");
  apply_keep_rules(
      "-keep,allowobfuscation class Foo { *** self(); void n(); }");
  for (const auto* descriptor : {"LFoo;.self:()LFoo;", "LFoo;.n:()V"}) {
    auto* method = DexMethod::get_method(descriptor);
    ASSERT_NE(method, nullptr) << descriptor;
    ASSERT_TRUE(root(method->as_def())) << descriptor;
    ASSERT_TRUE(can_rename(method->as_def())) << descriptor;
  }
  devirtualize();
  EXPECT_FALSE(is_static_method("self"));
  EXPECT_FALSE(is_static_method("n"));
  auto* self = DexMethod::get_method("LFoo;.self:()LFoo;");
  ASSERT_NE(self, nullptr);
  EXPECT_NE(self->as_def(), nullptr);
  EXPECT_TRUE(is_static_method("m"));
}

// class Bar implements MissingI { final void run() {} }  // MissingI is not in
// the input
// An invoke-interface handle of `MissingI.run` resolves to no method, so
// calling it may run `Bar.run`, which stays virtual.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsPossibleTargetOfUnresolvedHandle) {
  ClassCreator creator(DexType::make_type("LBar;"));
  creator.set_access(ACC_PUBLIC);
  creator.set_super(type::java_lang_Object());
  creator.add_interface(DexType::make_type("LMissingI;"));
  auto* run = assembler::method_from_string(R"(
    (method (public final) "LBar;.run:()V"
     ((load-param-object v0) (return-void))))");
  creator.add_method(run);
  auto* bar = creator.create();
  make_user(R"((
    (const-method-handle invoke-interface "LMissingI;.run:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))");
  devirtualize(/* ignore_keep */ false, {bar});
  EXPECT_FALSE(is_static(run));
  EXPECT_TRUE(is_static_method("n"));
}

// `User.use` is no_optimizations: its code stays as it is, and the `User`
// that runs may not be the one in the input (the no_optimizations blocklist
// covers it), so it still calls `m` as an instance method.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsMethodThatNoOptimizationsCodeCalls) {
  make_no_optimizations_user_calling_m();
  devirtualize();
  EXPECT_FALSE(is_static_method("m"));
  expect_user_calls_m_virtually();
  EXPECT_TRUE(is_static_method("n"));
}

// `ignore_keep` lets the devirtualizer ignore keep rules, not
// no_optimizations callers.
TEST_F(MethodDevirtualizerMethodHandleTest,
       keepsMethodThatNoOptimizationsCodeCallsWhenIgnoringKeepRules) {
  make_no_optimizations_user_calling_m();
  devirtualize(/* ignore_keep */ true);
  EXPECT_FALSE(is_static_method("m"));
  expect_user_calls_m_virtually();
  EXPECT_TRUE(is_static_method("n"));
}

// class Base extends Missing {}  // Missing is not in the input
// class Bar extends Base { final void run() {} }
// static void use(Base b) { b.run(); }
// `b.run()` resolves to no method, so it may run `Bar.run`, which stays
// virtual.
TEST_F(MethodDevirtualizerMethodHandleTest, keepsPossibleTargetOfUnknownCall) {
  auto* base = make_class("LBase;", DexType::make_type("LMissing;"), {});
  auto* bar = make_class("LBar;", base->get_type(),
                         {R"((method (public final) "LBar;.run:()V"
              ((load-param-object v0) (return-void))))"});
  m_user = make_class("LUser;", type::java_lang_Object(),
                      {R"((method (public static) "LUser;.use:(LBase;)V"
              ((load-param-object v0)
               (invoke-virtual (v0) "LBase;.run:()V")
               (return-void))))"});
  devirtualize(/* ignore_keep */ false, {base, bar});
  EXPECT_FALSE(is_static(DexMethod::get_method("LBar;.run:()V")->as_def()));
  EXPECT_TRUE(is_static_method("n"));
}
