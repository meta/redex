/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "CallGraph.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "RedexTest.h"
#include "Walkers.h"

namespace mog = method_override_graph;

namespace {

class CallGraphUnresolvedCallsTest : public RedexTest {
 protected:
  CallGraphUnresolvedCallsTest() { create_object_class(); }
};

DexMethod* add_method(ClassCreator& creator, const char* method) {
  auto* m = assembler::method_from_string(method);
  creator.add_method(m);
  return m;
}

// class Library {}
DexClass* create_library_class() {
  ClassCreator creator(DexType::make_type("LLibrary;"));
  creator.set_super(type::java_lang_Object());
  creator.set_external();
  return creator.create();
}

// Whether `graph` has an edge from its ghost entry to `method`.
bool is_root(const call_graph::Graph& graph, const DexMethod* method) {
  for (const auto* edge : graph.entry()->callees()) {
    if (edge->callee()->method() == method) {
      return true;
    }
  }
  return false;
}

// Whether the single, multiple and complete callee graphs of `scope` all make
// `method` a root.
bool is_root_of_every_graph(const mog::Graph& method_override_graph,
                            const Scope& scope,
                            const DexMethod* method) {
  return is_root(call_graph::single_callee_graph(method_override_graph, scope),
                 method) &&
         is_root(
             call_graph::multiple_callee_graph(method_override_graph, scope,
                                               /* big_override_threshold */ 5),
             method) &&
         is_root(call_graph::complete_call_graph(method_override_graph, scope),
                 method);
}

} // namespace

// class Base extends UndefinedSuper {}
// class Sub extends Base { int m(int x) }
// `UndefinedSuper` has no definition and could declare `m`, so `b.m(0)` on a
// `Base b` does not resolve, yet it runs `Sub.m` for a `Sub`. `s.m(5)` on a
// `Sub s` resolves, and a static call with an unknown target runs no method
// of the program.
TEST_F(CallGraphUnresolvedCallsTest, unresolvedCallTargetsArePossibleTargets) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LUndefinedSuper;"));
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base->get_type());
  auto* sub_m = add_method(sub_creator, R"(
    (method (public) "LSub;.m:(I)I"
     (
      (load-param-object v0)
      (load-param v1)
      (return v1)
     )
    )
  )");
  auto* sub = sub_creator.create();

  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  auto* call_base = add_method(user_creator, R"(
    (method (public static) "LUser;.callBase:(LBase;)I"
     (
      (load-param-object v0)
      (const v1 0)
      (invoke-virtual (v0 v1) "LBase;.m:(I)I")
      (move-result v2)
      (return v2)
     )
    )
  )");
  auto* call_sub = add_method(user_creator, R"(
    (method (public static) "LUser;.callSub:(LSub;)I"
     (
      (load-param-object v0)
      (const v1 5)
      (invoke-virtual (v0 v1) "LSub;.m:(I)I")
      (move-result v2)
      (invoke-static () "LUndefinedSuper;.n:()V")
      (return v2)
     )
    )
  )");
  auto* user = user_creator.create();

  Scope scope{base, sub, user};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = mog::build_graph(scope);

  call_graph::SingleCalleeStrategy single_callee(*method_override_graph, scope);
  call_graph::MultipleCalleeStrategy multiple_callee(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  for (const call_graph::BuildStrategy* strategy :
       std::initializer_list<const call_graph::BuildStrategy*>{
           &single_callee, &multiple_callee}) {
    EXPECT_EQ(strategy->get_unresolved_calls(call_base),
              std::vector<const DexMethodRef*>{
                  DexMethod::get_method("LBase;.m:(I)I")});
    EXPECT_TRUE(strategy->get_unresolved_calls(call_sub).empty());
    const auto targets = strategy->get_unresolved_call_targets();
    EXPECT_EQ(targets.size(), 1);
    EXPECT_EQ(targets.count(sub_m), 1);
  }
}

// class Library {}  // external; on the device it also declares `int m()`
// class Base extends Library {}
// class Sub extends Base { int m() { return helper(); } static int helper() }
// `b.m()` on a `Base b` does not resolve in the input, yet it runs `Sub.m` for
// a `Sub`, so every call graph makes `Sub.m` a root: an edge from the ghost
// entry. CompleteCallers reaches it too, so it lists `Sub.m` as the caller of
// `Sub.helper`. No type is missing from the input, so only the call makes
// `Sub.m` a root.
TEST_F(CallGraphUnresolvedCallsTest, unresolvedCallTargetsAreGraphRoots) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(create_library_class()->get_type());
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base->get_type());
  auto* sub_m = add_method(sub_creator, R"(
    (method (public) "LSub;.m:()I"
     (
      (load-param-object v0)
      (invoke-static () "LSub;.helper:()I")
      (move-result v1)
      (return v1)
     )
    )
  )");
  auto* helper = add_method(sub_creator, R"(
    (method (public static) "LSub;.helper:()I"
     (
      (const v0 0)
      (return v0)
     )
    )
  )");
  auto* sub = sub_creator.create();

  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  auto* call_base = add_method(user_creator, R"(
    (method (public static) "LUser;.callBase:(LBase;)I"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LBase;.m:()I")
      (move-result v1)
      (return v1)
     )
    )
  )");
  call_base->rstate.set_root();
  auto* user = user_creator.create();

  Scope scope{base, sub, user};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = mog::build_graph(scope);

  EXPECT_TRUE(is_root_of_every_graph(*method_override_graph, scope, sub_m));

  call_graph::CompleteCallers complete_callers(*method_override_graph, scope);
  const auto callers = complete_callers.get_callers(helper);
  EXPECT_EQ(callers.size(), 1);
  EXPECT_EQ(callers.count(sub_m), 1);
}

// class Library {}  // external; on the device it also declares `int m()`
// class Base extends Library {}
// class Sub extends Base { int m() }
// class User { static void use() { <invoke-instance handle of Base.m> } }
// The handle resolves to no method, so calling it may run `Sub.m`, and every
// call graph makes `Sub.m` a root, although no invoke calls it.
TEST_F(CallGraphUnresolvedCallsTest,
       methodsThatAnUnresolvedHandleMayRunAreGraphRoots) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(create_library_class()->get_type());
  auto* base = base_creator.create();

  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base->get_type());
  auto* sub_m = add_method(sub_creator, R"(
    (method (public) "LSub;.m:()I"
     (
      (load-param-object v0)
      (const v1 0)
      (return v1)
     )
    )
  )");
  auto* sub = sub_creator.create();

  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  add_method(user_creator, R"(
    (method (public static) "LUser;.use:()V"
     (
      (const-method-handle invoke-instance "LBase;.m:()I")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )");
  auto* user = user_creator.create();

  Scope scope{base, sub, user};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = mog::build_graph(scope);

  EXPECT_TRUE(is_root_of_every_graph(*method_override_graph, scope, sub_m));
}

// class A { void m() }
// class B extends A { void m() }
// class C extends B { static void use() { <invoke-direct handle of A.m> } }
// The handle pins `A.m`, which it names and which `B.m` overrides, but only
// `B.m` is a callee: on Android 9 calling it from `C` runs `B.m`. So the
// multiple and complete callee graphs make `B.m` a root, not `A.m`. (The single
// callee graph roots both, as it roots every method that is overridden or
// overrides.)
TEST_F(CallGraphUnresolvedCallsTest, handleCalleeIsRootButNamedMethodIsNot) {
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  auto* a_m = add_method(a_creator, R"(
    (method (public) "LA;.m:()V" ((load-param-object v0) (return-void)))
  )");
  auto* a = a_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(a->get_type());
  auto* b_m = add_method(b_creator, R"(
    (method (public) "LB;.m:()V" ((load-param-object v0) (return-void)))
  )");
  auto* b = b_creator.create();

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(b->get_type());
  add_method(c_creator, R"(
    (method (public static) "LC;.use:()V"
     (
      (const-method-handle invoke-direct "LA;.m:()V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )");
  auto* c = c_creator.create();

  Scope scope{a, b, c};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = mog::build_graph(scope);

  for (const auto& graph :
       {call_graph::multiple_callee_graph(*method_override_graph, scope,
                                          /* big_override_threshold */ 5),
        call_graph::complete_call_graph(*method_override_graph, scope)}) {
    EXPECT_TRUE(is_root(graph, b_m));
    EXPECT_FALSE(is_root(graph, a_m));
  }
}

// interface MissingCallback { void fire(); }  // missing from the input
// class Declaring implements MissingCallback { public void fire() {} }
// class Base { public void fire() {} }
// class Inheriting extends Base implements MissingCallback {}
// A class that is not part of the app may call `fire` through
// `MissingCallback`, which runs `Declaring.fire` or `Base.fire`. No call in the
// input names either, so every call graph makes both roots.
TEST_F(CallGraphUnresolvedCallsTest, implementationsOfAMissingTypeAreRoots) {
  auto* missing = DexType::make_type("LMissingCallback;");
  ClassCreator declaring(DexType::make_type("LDeclaring;"));
  declaring.set_super(type::java_lang_Object());
  declaring.add_interface(missing);
  auto* declaring_fire = add_method(declaring, R"(
    (method (public) "LDeclaring;.fire:()V"
     ((load-param-object v0) (return-void)))
  )");
  ClassCreator base(DexType::make_type("LBase;"));
  base.set_super(type::java_lang_Object());
  auto* base_fire = add_method(base, R"(
    (method (public) "LBase;.fire:()V" ((load-param-object v0) (return-void)))
  )");
  ClassCreator inheriting(DexType::make_type("LInheriting;"));
  inheriting.set_super(base.get_type());
  inheriting.add_interface(missing);
  Scope scope{declaring.create(), base.create(), inheriting.create()};
  auto override_graph = mog::build_graph(scope);

  EXPECT_TRUE(is_root_of_every_graph(*override_graph, scope, declaring_fire));
  EXPECT_TRUE(is_root_of_every_graph(*override_graph, scope, base_fire));
}

// interface MissingCallback { void fire(); }  // missing from the input
// class Base { public void fire() {} }
// class Inheriting extends Base implements MissingCallback {}
// class Sibling extends Base { public void fire() {} }
// A call through `MissingCallback` cannot run `Sibling.fire`: `Sibling` is not
// below the missing type. (The single callee graph roots it, as it roots every
// method that is overridden or overrides.)
TEST_F(CallGraphUnresolvedCallsTest, overrideBesideAMissingTypeIsNoRoot) {
  ClassCreator base(DexType::make_type("LBase;"));
  base.set_super(type::java_lang_Object());
  auto* base_fire = add_method(base, R"(
    (method (public) "LBase;.fire:()V" ((load-param-object v0) (return-void)))
  )");
  ClassCreator inheriting(DexType::make_type("LInheriting;"));
  inheriting.set_super(base.get_type());
  inheriting.add_interface(DexType::make_type("LMissingCallback;"));
  ClassCreator sibling(DexType::make_type("LSibling;"));
  sibling.set_super(base.get_type());
  auto* sibling_fire = add_method(sibling, R"(
    (method (public) "LSibling;.fire:()V"
     ((load-param-object v0) (return-void)))
  )");
  Scope scope{base.create(), inheriting.create(), sibling.create()};
  auto override_graph = mog::build_graph(scope);

  for (const auto& graph :
       {call_graph::multiple_callee_graph(*override_graph, scope,
                                          /* big_override_threshold */ 5),
        call_graph::complete_call_graph(*override_graph, scope)}) {
    EXPECT_TRUE(is_root(graph, base_fire));
    EXPECT_FALSE(is_root(graph, sibling_fire));
  }
}
