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

class CallGraphUnresolvedCallsTest : public RedexTest {};

DexMethod* add_method(ClassCreator& creator, const char* method) {
  auto* m = assembler::method_from_string(method);
  creator.add_method(m);
  return m;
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

// class Base extends UndefinedSuper {}
// class Sub extends Base { int m() { return helper(); } static int helper() }
// `b.m()` on a `Base b` does not resolve, yet it may run `Sub.m`, so every call
// graph makes `Sub.m` a root: an edge from the ghost entry. CompleteCallers
// reaches it too, so it lists `Sub.m` as the caller of `Sub.helper`.
TEST_F(CallGraphUnresolvedCallsTest, unresolvedCallTargetsAreGraphRoots) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LUndefinedSuper;"));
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

  auto is_root = [](const call_graph::Graph& graph, const DexMethod* method) {
    for (const auto* edge : graph.entry()->callees()) {
      if (edge->callee()->method() == method) {
        return true;
      }
    }
    return false;
  };
  EXPECT_TRUE(is_root(
      call_graph::single_callee_graph(*method_override_graph, scope), sub_m));
  EXPECT_TRUE(
      is_root(call_graph::multiple_callee_graph(*method_override_graph, scope,
                                                /* big_override_threshold */ 5),
              sub_m));
  EXPECT_TRUE(is_root(
      call_graph::complete_call_graph(*method_override_graph, scope), sub_m));

  call_graph::CompleteCallers complete_callers(*method_override_graph, scope);
  const auto callers = complete_callers.get_callers(helper);
  EXPECT_EQ(callers.size(), 1);
  EXPECT_EQ(callers.count(sub_m), 1);
}
