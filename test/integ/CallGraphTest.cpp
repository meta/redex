/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <vector>

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "CallGraph.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "RedexTest.h"
#include "Show.h"
#include "Walkers.h"

struct CallGraphTest : public RedexIntegrationTest {
 protected:
  DexMethod* clinit;
  DexMethod* extended_init;
  DexMethod* more_impl1_init;
  DexMethod* less_impl3_init;
  DexMethod* calls_returns_int;
  DexMethod* base_returns_int;
  DexMethod* base_foo;
  DexMethod* extended_returns_int;
  DexMethod* extendedextended_returns_int;
  DexMethod* more_intf_return;
  DexMethod* more_impl1_return;
  DexMethod* more_impl2_return;
  DexMethod* more_impl3_return;
  DexMethod* more_impl4_return;
  DexMethod* more_impl5_return;
  DexMethod* more_impl6_return;
  DexMethod* less_impl1_return;
  DexMethod* less_impl2_return;
  DexMethod* less_impl3_return;
  DexMethod* less_impl4_return;
  DexMethod* pure_ref_intf_return;
  DexMethod* pure_ref_3_return;
  DexMethod* pure_ref_3_init;
  DexMethod* more_than_5_class_extends_1_init;
  DexMethod* more_than_5_class_extends_1_return_super_num;
  DexMethod* more_than_5_class_return_num;

  Scope scope;
  std::unique_ptr<const method_override_graph::Graph> method_override_graph;
  std::unique_ptr<call_graph::Graph> complete_graph;
  std::unique_ptr<call_graph::Graph> multiple_graph;

 public:
  CallGraphTest() {}
  void SetUp() override {
    // Apps always define java.lang.Object. Without it, every class has a
    // superclass missing from the input.
    create_object_class();
    scope = build_class_scope(stores);
    method_override_graph = method_override_graph::build_graph(scope);
    complete_graph = std::make_unique<call_graph::Graph>(
        call_graph::complete_call_graph(*method_override_graph, scope));
    multiple_graph = std::make_unique<call_graph::Graph>(
        call_graph::multiple_callee_graph(*method_override_graph, scope, 5));
    clinit = DexMethod::get_method(
                 "Lcom/facebook/redextest/CallGraphTest;.<clinit>:()V")
                 ->as_def();

    calls_returns_int = DexMethod::get_method(
                            "Lcom/facebook/redextest/CallGraphTest;"
                            ".callsReturnsInt:(Lcom/facebook/redextest/Base;)I")
                            ->as_def();

    base_returns_int =
        DexMethod::get_method("Lcom/facebook/redextest/Base;.returnsInt:()I")
            ->as_def();
    base_foo = DexMethod::get_method("Lcom/facebook/redextest/Base;.foo:()I")
                   ->as_def();
    extended_returns_int =
        DexMethod::get_method(
            "Lcom/facebook/redextest/Extended;.returnsInt:()I")
            ->as_def();

    extendedextended_returns_int =
        DexMethod::get_method(
            "Lcom/facebook/redextest/ExtendedExtended;.returnsInt:()I")
            ->as_def();

    more_intf_return = DexMethod::get_method(
                           "Lcom/facebook/redextest/MoreThan5;.returnNum:()I")
                           ->as_def();
    more_impl1_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl1;.returnNum:()I")
            ->as_def();
    more_impl2_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl2;.returnNum:()I")
            ->as_def();
    more_impl3_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl3;.returnNum:()I")
            ->as_def();
    more_impl4_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl4;.returnNum:()I")
            ->as_def();
    more_impl5_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl5;.returnNum:()I")
            ->as_def();
    more_impl6_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Impl6;.returnNum:()I")
            ->as_def();
    less_impl1_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/LessThan5Impl1;.returnNum:()I")
            ->as_def();
    less_impl2_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/LessThan5Impl2;.returnNum:()I")
            ->as_def();
    less_impl3_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/LessThan5Impl3;.returnNum:()I")
            ->as_def();
    less_impl4_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/LessThan5Impl4;.returnNum:()I")
            ->as_def();
    extended_init =
        DexMethod::get_method("Lcom/facebook/redextest/Extended;.<init>:()V")
            ->as_def();
    less_impl3_init = DexMethod::get_method(
                          "Lcom/facebook/redextest/LessThan5Impl3;.<init>:()V")
                          ->as_def();
    more_impl1_init = DexMethod::get_method(
                          "Lcom/facebook/redextest/MoreThan5Impl1;.<init>:()V")
                          ->as_def();
    pure_ref_intf_return =
        DexMethod::get_method("Lcom/facebook/redextest/PureRef;.returnNum:()I")
            ->as_def();
    pure_ref_3_return =
        DexMethod::get_method(
            "Lcom/facebook/redextest/PureRefImpl3;.returnNum:()I")
            ->as_def();
    pure_ref_3_init = DexMethod::get_method(
                          "Lcom/facebook/redextest/PureRefImpl3;.<init>:()V")
                          ->as_def();

    more_than_5_class_extends_1_init = DexMethod::get_method(
                                           "Lcom/facebook/redextest/"
                                           "MoreThan5ClassExtends1;.<init>:()V")
                                           ->as_def();

    more_than_5_class_extends_1_return_super_num =
        DexMethod::get_method(
            "Lcom/facebook/redextest/"
            "MoreThan5ClassExtends1;.returnSuperNum:()I")
            ->as_def();

    more_than_5_class_return_num =
        DexMethod::get_method(
            "Lcom/facebook/redextest/MoreThan5Class;.returnNum:()I")
            ->as_def();
  }

  std::vector<const DexMethod*> get_callees(const call_graph::Graph& graph,
                                            const DexMethod* method) {
    return get_callees(graph.node(method));
  }

  std::vector<const DexMethod*> get_callees(const call_graph::NodeId& node) {
    auto successors = node->callees();
    std::vector<const DexMethod*> ret;
    ret.reserve(successors.size());
    for (const auto& succ : successors) {
      ret.emplace_back(succ->callee()->method());
    }
    return ret;
  }
};

TEST_F(CallGraphTest, test_resolve_static_callees) {
  IRCode* code = clinit->get_code();
  IRInstruction* invoke_insn = nullptr;
  for (const auto& mie : InstructionIterable(code)) {
    auto* insn = mie.insn;
    if (opcode::is_a_method_invoke(insn->opcode()) &&
        insn->get_method()->str() == "foo") {
      invoke_insn = mie.insn;
    }
  }
  ASSERT_NE(invoke_insn, nullptr);
  const auto& callees =
      call_graph::resolve_callees_in_graph(*complete_graph, invoke_insn);
  EXPECT_THAT(unordered_unsafe_unwrap(callees),
              ::testing::UnorderedElementsAre(base_foo));
}

TEST_F(CallGraphTest, test_resolve_virtual_callees) {
  IRCode* code = calls_returns_int->get_code();
  IRInstruction* invoke_insn = nullptr;
  for (const auto& mie : InstructionIterable(code)) {
    if (opcode::is_a_method_invoke(mie.insn->opcode())) {
      invoke_insn = mie.insn;
    }
  }
  ASSERT_NE(invoke_insn, nullptr);
  const auto& callees =
      call_graph::resolve_callees_in_graph(*complete_graph, invoke_insn);
  EXPECT_THAT(unordered_unsafe_unwrap(callees),
              ::testing::UnorderedElementsAre(base_returns_int,
                                              extended_returns_int,
                                              extendedextended_returns_int));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_entry) {
  auto entry_callees = get_callees(multiple_graph->entry());
  EXPECT_THAT(entry_callees,
              ::testing::IsSupersetOf({extended_init, less_impl3_init,
                                       more_impl1_init, pure_ref_3_init}));
  std::erase_if(entry_callees,
                [](auto* m) { return method::is_argless_init(m); });
  EXPECT_THAT(entry_callees,
              ::testing::UnorderedElementsAre(clinit,
                                              more_impl1_return,
                                              more_impl2_return,
                                              more_impl3_return,
                                              more_impl4_return,
                                              more_impl5_return,
                                              more_impl6_return));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_clinit) {
  auto clinit_callees = get_callees(*multiple_graph, clinit);
  EXPECT_THAT(clinit_callees,
              ::testing::UnorderedElementsAre(
                  calls_returns_int,
                  base_foo,
                  extended_init,
                  less_impl3_init,
                  more_impl1_init,
                  more_impl1_init,
                  more_impl1_return,
                  less_impl1_return,
                  less_impl2_return,
                  less_impl3_return,
                  less_impl4_return,
                  more_than_5_class_extends_1_init,
                  more_than_5_class_extends_1_return_super_num));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_return4) {
  auto impl4_callees = get_callees(*multiple_graph, less_impl4_return);
  EXPECT_THAT(
      impl4_callees,
      ::testing::UnorderedElementsAre(pure_ref_3_init, pure_ref_3_return));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_calls_returns_int) {
  auto calls_returns_int_callees =
      get_callees(*multiple_graph, calls_returns_int);
  EXPECT_THAT(calls_returns_int_callees,
              ::testing::UnorderedElementsAre(base_returns_int,
                                              extended_returns_int,
                                              extendedextended_returns_int));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_extended_returns_int) {
  auto extendedextended_returns_int_callees =
      get_callees(*multiple_graph, extendedextended_returns_int);
  EXPECT_THAT(extendedextended_returns_int_callees,
              ::testing::UnorderedElementsAre(extended_returns_int));
}

TEST_F(CallGraphTest, test_multiple_callee_graph_invoke_super) {
  auto callees = get_callees(*multiple_graph,
                             more_than_5_class_extends_1_return_super_num);
  EXPECT_THAT(callees,
              ::testing::UnorderedElementsAre(more_than_5_class_return_num));
}

TEST_F(CallGraphTest, test_complete_callers_inherit_virtual_callers) {
  call_graph::CompleteCallers complete_callers(*method_override_graph, scope);
  // callsReturnsInt invokes Base.returnsInt virtually, so it may run every
  // override.
  auto callers = complete_callers.get_callers(extendedextended_returns_int);
  EXPECT_THAT(unordered_to_ordered(callers, compare_dexmethods),
              ::testing::Contains(calls_returns_int));
}

TEST_F(CallGraphTest, test_complete_callers_match_complete_call_graph) {
  call_graph::CompleteCallers complete_callers(*method_override_graph, scope);
  size_t methods_with_callers = 0;
  walk::methods(scope, [&](DexMethod* method) {
    const auto& graph_callers = complete_graph->get_callers(method);
    auto expected = unordered_to_ordered(graph_callers, compare_dexmethods);
    auto callers = complete_callers.get_callers(method);
    auto actual = unordered_to_ordered(callers, compare_dexmethods);
    EXPECT_EQ(expected, actual) << show(method);
    if (!expected.empty()) {
      ++methods_with_callers;
    }
  });
  EXPECT_GT(methods_with_callers, 0);
}

// A virtual call whose callee does not resolve may run any method with its
// signature that a possible receiver declares or inherits, so CompleteCallers
// reaches those methods, as the call graph does, and lists the call's method
// among their callers:
//
// class UnresolvedBase extends MissingLibraryClass {} // missing from the input
// class UnresolvedSub extends UnresolvedBase {
//   int m() { return helper(); }
//   static int helper() { return 0; }
// }
// class UnresolvedUser { static int run(UnresolvedBase b) { return b.m(); } }
TEST_F(CallGraphTest, test_complete_callers_reach_unresolved_call_targets) {
  auto* base = assembler::class_from_string(R"(
    (class (public) "Lcom/facebook/redextest/UnresolvedBase;"
      extends "Lcom/facebook/redextest/MissingLibraryClass;")
  )");
  auto* sub = assembler::class_from_string(R"(
    (class (public) "Lcom/facebook/redextest/UnresolvedSub;"
      extends "Lcom/facebook/redextest/UnresolvedBase;"
      (method (public) "Lcom/facebook/redextest/UnresolvedSub;.m:()I"
        ((load-param-object v0)
         (invoke-static () "Lcom/facebook/redextest/UnresolvedSub;.helper:()I")
         (move-result v1)
         (return v1)))
      (method (public static) "Lcom/facebook/redextest/UnresolvedSub;.helper:()I"
        ((const v0 0)
         (return v0)))
    )
  )");
  auto* user = assembler::class_from_string(R"(
    (class (public) "Lcom/facebook/redextest/UnresolvedUser;"
      (method (public static) "Lcom/facebook/redextest/UnresolvedUser;.run:(Lcom/facebook/redextest/UnresolvedBase;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "Lcom/facebook/redextest/UnresolvedBase;.m:()I")
         (move-result v1)
         (return v1)))
    )
  )");
  auto* run = DexMethod::get_method(
                  "Lcom/facebook/redextest/UnresolvedUser;.run:(Lcom/facebook/"
                  "redextest/UnresolvedBase;)I")
                  ->as_def();
  run->rstate.set_root();
  auto* sub_m =
      DexMethod::get_method("Lcom/facebook/redextest/UnresolvedSub;.m:()I")
          ->as_def();
  auto* helper =
      DexMethod::get_method("Lcom/facebook/redextest/UnresolvedSub;.helper:()I")
          ->as_def();
  Scope extended_scope = scope;
  extended_scope.push_back(base);
  extended_scope.push_back(sub);
  extended_scope.push_back(user);
  auto mog = method_override_graph::build_graph(extended_scope);
  auto graph = call_graph::complete_call_graph(*mog, extended_scope);
  call_graph::CompleteCallers complete_callers(*mog, extended_scope);

  auto callers = complete_callers.get_callers(helper);
  EXPECT_THAT(unordered_to_ordered(callers, compare_dexmethods),
              ::testing::ElementsAre(sub_m));
  auto sub_m_callers = complete_callers.get_callers(sub_m);
  EXPECT_THAT(unordered_to_ordered(sub_m_callers, compare_dexmethods),
              ::testing::ElementsAre(run));
  for (const auto* cls : {base, sub, user}) {
    for (const auto* method : cls->get_all_methods()) {
      const auto& graph_callers = graph.get_callers(method);
      auto expected = unordered_to_ordered(graph_callers, compare_dexmethods);
      if (method == sub_m) {
        // The graph makes `Sub.m()` a root rather than a callee of `run`.
        EXPECT_TRUE(expected.empty());
        continue;
      }
      auto method_callers = complete_callers.get_callers(method);
      auto actual = unordered_to_ordered(method_callers, compare_dexmethods);
      EXPECT_EQ(expected, actual) << show(method);
    }
  }
}

// As above, with the method that the call may run in an interface of the
// class the call names:
//
// interface UnresolvedIntf {
//   default int m() { return helper(); }
//   static int helper() { return 0; }
// }
// class UnresolvedImpl extends MissingLibraryClass implements UnresolvedIntf {}
// class UnresolvedImplUser {
//   static int run(UnresolvedImpl b) { return b.m(); }
// }
TEST_F(CallGraphTest,
       test_complete_callers_reach_unresolved_call_targets_in_interfaces) {
  ClassCreator intf_creator(
      DexType::make_type("Lcom/facebook/redextest/UnresolvedIntf;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.add_method(assembler::method_from_string(R"(
    (method (public) "Lcom/facebook/redextest/UnresolvedIntf;.m:()I"
      ((load-param-object v0)
       (invoke-static () "Lcom/facebook/redextest/UnresolvedIntf;.helper:()I")
       (move-result v1)
       (return v1)))
  )"));
  intf_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "Lcom/facebook/redextest/UnresolvedIntf;.helper:()I"
      ((const v0 0)
       (return v0)))
  )"));
  auto* intf = intf_creator.create();
  auto* impl = assembler::class_from_string(R"(
    (class (public) "Lcom/facebook/redextest/UnresolvedImpl;"
      extends "Lcom/facebook/redextest/MissingLibraryClass;"
      implements "Lcom/facebook/redextest/UnresolvedIntf;")
  )");
  auto* user = assembler::class_from_string(R"(
    (class (public) "Lcom/facebook/redextest/UnresolvedImplUser;"
      (method (public static) "Lcom/facebook/redextest/UnresolvedImplUser;.run:(Lcom/facebook/redextest/UnresolvedImpl;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "Lcom/facebook/redextest/UnresolvedImpl;.m:()I")
         (move-result v1)
         (return v1)))
    )
  )");
  auto* run = DexMethod::get_method(
                  "Lcom/facebook/redextest/UnresolvedImplUser;.run:(Lcom/"
                  "facebook/redextest/UnresolvedImpl;)I")
                  ->as_def();
  run->rstate.set_root();
  auto* intf_m =
      DexMethod::get_method("Lcom/facebook/redextest/UnresolvedIntf;.m:()I")
          ->as_def();
  auto* helper = DexMethod::get_method(
                     "Lcom/facebook/redextest/UnresolvedIntf;.helper:()I")
                     ->as_def();
  Scope extended_scope = scope;
  extended_scope.push_back(intf);
  extended_scope.push_back(impl);
  extended_scope.push_back(user);
  auto mog = method_override_graph::build_graph(extended_scope);
  call_graph::CompleteCallers complete_callers(*mog, extended_scope);

  auto callers = complete_callers.get_callers(helper);
  EXPECT_THAT(unordered_to_ordered(callers, compare_dexmethods),
              ::testing::ElementsAre(intf_m));
  auto intf_m_callers = complete_callers.get_callers(intf_m);
  EXPECT_THAT(unordered_to_ordered(intf_m_callers, compare_dexmethods),
              ::testing::ElementsAre(run));
}

namespace {

// A single-callee graph rooted at one method.
class RootedSingleCalleeStrategy final
    : public call_graph::SingleCalleeStrategy {
 public:
  RootedSingleCalleeStrategy(
      std::function<const method_override_graph::Graph&()>
          method_override_graph,
      const Scope& scope,
      DexMethod* root)
      : SingleCalleeStrategy(std::move(method_override_graph), scope),
        m_root(root) {}

  call_graph::RootAndDynamic get_roots() const override {
    call_graph::RootAndDynamic root_and_dynamic;
    root_and_dynamic.roots.insert(m_root);
    return root_and_dynamic;
  }

 private:
  DexMethod* m_root;
};

} // namespace

// `Base.foo` makes no call, so the graph never needs to know which methods
// are true virtuals: the override graph is never asked for, and the graph
// links `Base.foo` as one built with the override graph up front does.
TEST_F(CallGraphTest, test_single_callee_graph_without_virtual_call) {
  size_t queries = 0;
  call_graph::Graph graph(RootedSingleCalleeStrategy(
      [&]() -> const method_override_graph::Graph& {
        ++queries;
        return *method_override_graph;
      },
      scope, base_foo));
  EXPECT_EQ(queries, 0);
  auto single_graph =
      call_graph::single_callee_graph(*method_override_graph, scope);
  EXPECT_EQ(get_callees(graph, base_foo), get_callees(single_graph, base_foo));
}

// `callsReturnsInt` calls `Base.returnsInt`, which others override: the graph
// asks for the override graph once and gives the call the same callees as a
// graph built with the override graph up front.
TEST_F(CallGraphTest, test_single_callee_graph_with_virtual_call) {
  size_t queries = 0;
  call_graph::Graph graph(RootedSingleCalleeStrategy(
      [&]() -> const method_override_graph::Graph& {
        ++queries;
        return *method_override_graph;
      },
      scope, calls_returns_int));
  EXPECT_EQ(queries, 1);
  auto single_graph =
      call_graph::single_callee_graph(*method_override_graph, scope);
  EXPECT_EQ(get_callees(graph, calls_returns_int),
            get_callees(single_graph, calls_returns_int));
}

// `Leaf.callsValue` calls `Leaf.value`, which nothing overrides: the graph
// asks for the override graph once, and links the call to `Leaf.value`.
TEST_F(CallGraphTest, test_single_callee_graph_links_call_of_non_true_virtual) {
  auto* calls_value =
      DexMethod::get_method(
          "Lcom/facebook/redextest/Leaf;.callsValue:(Lcom/facebook/redextest/"
          "Leaf;)I")
          ->as_def();
  auto* value = DexMethod::get_method("Lcom/facebook/redextest/Leaf;.value:()I")
                    ->as_def();
  ASSERT_NE(calls_value, nullptr);
  ASSERT_NE(value, nullptr);
  size_t queries = 0;
  call_graph::Graph graph(RootedSingleCalleeStrategy(
      [&]() -> const method_override_graph::Graph& {
        ++queries;
        return *method_override_graph;
      },
      scope, calls_value));
  EXPECT_EQ(queries, 1);
  EXPECT_THAT(get_callees(graph, calls_value),
              ::testing::UnorderedElementsAre(value));
}

TEST_F(CallGraphTest,
       test_kRoots_does_not_root_constructors_just_for_having_no_arguments) {
  using Strategy = call_graph::CompleteCallGraphStrategy;
  auto all = Strategy(*method_override_graph, scope).get_roots().roots;
  auto roots_only = Strategy(*method_override_graph, scope,
                             Strategy::ArglessConstructors::kRoots)
                        .get_roots()
                        .roots;
  // No keep rule makes Extended's constructor a root, so only `kAll` counts
  // it among the call graph's roots.
  EXPECT_TRUE(all.count(extended_init));
  EXPECT_FALSE(roots_only.count(extended_init));
  EXPECT_TRUE(roots_only.count(clinit));
}
