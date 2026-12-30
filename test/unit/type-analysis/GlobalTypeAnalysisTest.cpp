/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "GlobalTypeAnalyzer.h"

#include "CallGraph.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "RedexTest.h"
#include "TypeAnalysisTransform.h"
#include "Walkers.h"

using namespace type_analyzer;
using namespace type_analyzer::global;

struct GlobalTypeAnalysisTest : public RedexTest {
 public:
  GlobalTypeAnalysisTest() {
    auto* cls_o = DexType::make_type("LO;");
    ClassCreator creator(cls_o);
    creator.set_super(type::java_lang_Object());

    auto* m_init = assembler::method_from_string(R"(
      (method (public constructor) "LO;.<init>:()V"
       (
        (return-void)
       )
      )
    )");
    creator.add_method(m_init);
    m_cls_o = creator.create();
  }

 protected:
  void prepare_scope(Scope& scope) { scope.push_back(m_cls_o); }

  DexTypeDomain get_type_domain(const std::string& type_name) {
    return DexTypeDomain::create_not_null(
        DexType::make_type(DexString::make_string(type_name)));
  }

  SingletonDexTypeDomain get_singleton_type_domain(
      const std::string& type_name) {
    return SingletonDexTypeDomain(
        DexType::make_type(DexString::make_string(type_name)));
  }

  DexClass* m_cls_o;
};

TEST_F(GlobalTypeAnalysisTest, SimpleArgumentPassingTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:(LO;)V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (invoke-static (v0) "LA;.bar:(LO;)V")
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  auto cg = std::make_shared<call_graph::Graph>(call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope));
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  GlobalTypeAnalyzer gta(cg);
  gta.run(ArgumentTypePartition{
      {CURRENT_PARTITION_LABEL, ArgumentTypeEnvironment()}});

  const auto& graph = gta.get_call_graph();

  auto foo_arg_env =
      gta.get_entry_state_at(graph.node(meth_foo)).get(CURRENT_PARTITION_LABEL);
  EXPECT_TRUE(foo_arg_env.is_top());
  auto bar_arg_env =
      gta.get_entry_state_at(graph.node(meth_bar)).get(CURRENT_PARTITION_LABEL);
  EXPECT_EQ(bar_arg_env,
            ArgumentTypeEnvironment({{0, get_type_domain("LO;")}}));
}

TEST_F(GlobalTypeAnalysisTest, ArgumentPassingJoinWithNullTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:(LO;LO;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (return-void)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (const v0 0)
      (const v1 0)
      (new-instance "LO;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "LO;.<init>:()V")

      (if-eqz v0 :lb0)
      (new-instance "LO;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LO;.<init>:()V")
      (goto :lb0)

      (:lb0)
      (invoke-static (v1 v2) "LA;.bar:(LO;LO;)V")
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  auto cg = std::make_shared<call_graph::Graph>(call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope));
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  GlobalTypeAnalyzer gta(cg);
  gta.run(ArgumentTypePartition{
      {CURRENT_PARTITION_LABEL, ArgumentTypeEnvironment()}});

  const auto& graph = gta.get_call_graph();

  auto foo_arg_env =
      gta.get_entry_state_at(graph.node(meth_foo)).get(CURRENT_PARTITION_LABEL);
  EXPECT_TRUE(foo_arg_env.is_top());
  auto bar_arg_env =
      gta.get_entry_state_at(graph.node(meth_bar)).get(CURRENT_PARTITION_LABEL);
  auto arg0 = bar_arg_env.get(0);
  EXPECT_FALSE(arg0.is_top());
  EXPECT_EQ(arg0.get_single_domain(), get_singleton_type_domain("LO;"));
  EXPECT_TRUE(arg0.is_nullable());
  auto arg1 = bar_arg_env.get(1);
  EXPECT_EQ(arg1, get_type_domain("LO;"));
}

TEST_F(GlobalTypeAnalysisTest, ReturnTypeTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:()LO;"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LO;.<init>:()V")
      (return-object v1)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (invoke-static () "LA;.bar:()LO;")
      (move-result-object v0)
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  call_graph::Graph cg = call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  GlobalTypeAnalysis analysis;
  auto gta = analysis.analyze(scope);
  auto wps = gta->get_whole_program_state();
  EXPECT_EQ(wps.get_return_type(meth_bar), get_type_domain("LO;"));

  auto lta = gta->get_replayable_local_analysis(meth_foo);
  auto* code = meth_foo->get_code();
  auto bar_exit_env = lta->get_exit_state_at(code->cfg().exit_block());
  EXPECT_EQ(bar_exit_env.get_reg_environment().get(0), get_type_domain("LO;"));
}

TEST_F(GlobalTypeAnalysisTest, SimpleFieldTypeTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* field_1 = DexField::make_field("LA;.f1:LO;")->make_concrete(ACC_PUBLIC);
  creator.add_field(field_1);

  auto* meth_init = assembler::method_from_string(R"(
    (method (public constructor) "LA;.<init>:()V"
     (
      (load-param-object v1) ; 'this' argument
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (iput-object v0 v1 "LA;.f1:LO;")
      (return-void)
     )
    )
  )");
  creator.add_method(meth_init);

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public) "LA;.bar:()LO;"
     (
      (load-param-object v1) ; 'this' argument
      (iget-object v1 "LA;.f1:LO;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (invoke-virtual (v0) "LA;.bar:()LO;")
      (move-result-object v1)
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  call_graph::Graph cg = call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  GlobalTypeAnalysis analysis;
  auto gta = analysis.analyze(scope);
  auto wps = gta->get_whole_program_state();
  EXPECT_EQ(wps.get_field_type(field_1),
            get_type_domain("LO;").join(DexTypeDomain::null()));
  EXPECT_EQ(wps.get_return_type(meth_bar),
            get_type_domain("LO;").join(DexTypeDomain::null()));
  auto lta = gta->get_replayable_local_analysis(meth_foo);
  auto* code = meth_foo->get_code();
  auto foo_exit_env = lta->get_exit_state_at(code->cfg().exit_block());
  EXPECT_EQ(foo_exit_env.get_reg_environment().get(1),
            get_type_domain("LO;").join(DexTypeDomain::null()));
}

TEST_F(GlobalTypeAnalysisTest, ClinitSimpleTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* field_1 = DexField::make_field("LA;.f1:LO;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  creator.add_field(field_1);

  auto* meth_clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LA;.<clinit>:()V"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (sput-object v0 "LA;.f1:LO;")
      (return-void)
     )
    )
  )");
  creator.add_method(meth_clinit);

  auto* meth_init = assembler::method_from_string(R"(
    (method (public constructor) "LA;.<init>:()V"
     (
      (load-param-object v1) ; 'this' argument
      (return-void)
     )
    )
  )");
  creator.add_method(meth_init);

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public) "LA;.bar:()LO;"
     (
      (load-param-object v1) ; 'this' argument
      (sget-object "LA;.f1:LO;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (invoke-virtual (v0) "LA;.bar:()LO;")
      (move-result-object v1)
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  call_graph::Graph cg = call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  GlobalTypeAnalysis analysis;
  auto gta = analysis.analyze(scope);
  auto wps = gta->get_whole_program_state();
  EXPECT_TRUE(wps.get_field_type(field_1).is_top());
  EXPECT_TRUE(wps.get_return_type(meth_bar).is_top());
  auto lta = gta->get_replayable_local_analysis(meth_foo);
  auto* code = meth_foo->get_code();
  auto foo_exit_env = lta->get_exit_state_at(code->cfg().exit_block());
  EXPECT_TRUE(foo_exit_env.get_reg_environment().get(1).is_top());
}

TEST_F(GlobalTypeAnalysisTest, StaticFieldWithEncodedValueTest) {
  Scope scope;
  prepare_scope(scope);

  auto* cls_a = DexType::make_type("LA;");
  ClassCreator creator(cls_a);
  creator.set_super(type::java_lang_Object());

  auto* field_1 =
      DexField::make_field("LA;.f1:LO;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                          std::unique_ptr<DexEncodedValue>(
                              new DexEncodedValueBit(DEVT_NULL, false)));
  creator.add_field(field_1);

  auto* field_2 =
      DexField::make_field("LA;.f2:Ljava/lang/String;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::unique_ptr<DexEncodedValue>(
                  new DexEncodedValueString(DexString::make_string("yoyo"))));
  creator.add_field(field_2);

  auto* field_3 =
      DexField::make_field("LA;.f3:Ljava/lang/Class;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::unique_ptr<DexEncodedValue>(
                  new DexEncodedValueType(DexType::make_type("L0"))));
  creator.add_field(field_3);

  // No clinit
  auto* meth_init = assembler::method_from_string(R"(
    (method (public constructor) "LA;.<init>:()V"
     (
      (load-param-object v1) ; 'this' argument
      (return-void)
     )
    )
  )");
  creator.add_method(meth_init);

  auto* meth_bar = assembler::method_from_string(R"(
    (method (public) "LA;.bar:()LO;"
     (
      (load-param-object v1) ; 'this' argument
      (sget-object "LA;.f1:LO;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(meth_bar);

  auto* meth_baz = assembler::method_from_string(R"(
    (method (public) "LA;.baz:()Ljava/lang/String;"
     (
      (load-param-object v1) ; 'this' argument
      (sget-object "LA;.f2:Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(meth_baz);

  auto* meth_buk = assembler::method_from_string(R"(
    (method (public) "LA;.buk:()Ljava/lang/Class;"
     (
      (load-param-object v1) ; 'this' argument
      (sget-object "LA;.f3:Ljava/lang/Class;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(meth_buk);

  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (invoke-virtual (v0) "LA;.bar:()LO;")
      (move-result-object v1)
      (invoke-virtual (v0) "LA;.baz:()Ljava/lang/String;")
      (move-result-object v2)
      (invoke-virtual (v0) "LA;.buk:()Ljava/lang/Class;")
      (move-result-object v3)
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  call_graph::Graph cg = call_graph::single_callee_graph(
      *method_override_graph::build_graph(scope), scope);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  GlobalTypeAnalysis analysis;
  auto gta = analysis.analyze(scope);
  auto wps = gta->get_whole_program_state();
  EXPECT_EQ(wps.get_field_type(field_1), DexTypeDomain::null());
  EXPECT_EQ(wps.get_return_type(meth_bar), DexTypeDomain::null());

  EXPECT_EQ(wps.get_field_type(field_2),
            DexTypeDomain::create_not_null(type::java_lang_String())
                .join(DexTypeDomain::null()));
  EXPECT_EQ(wps.get_return_type(meth_baz),
            DexTypeDomain::create_not_null(type::java_lang_String())
                .join(DexTypeDomain::null()));

  EXPECT_EQ(wps.get_field_type(field_3),
            DexTypeDomain::create_not_null(type::java_lang_Class())
                .join(DexTypeDomain::null()));
  EXPECT_EQ(wps.get_return_type(meth_buk),
            DexTypeDomain::create_not_null(type::java_lang_Class())
                .join(DexTypeDomain::null()));
}

// A method marked `no_optimizations` may run different code at run time from
// the body Redex sees, so the analysis propagates no types out of its body.
// Each test runs once with the method marked and once without; the unmarked
// run shows what the analysis concludes when it trusts the body.
class GlobalTypeAnalysisNoOptimizationsTest
    : public GlobalTypeAnalysisTest,
      public ::testing::WithParamInterface<bool> {
 protected:
  bool excluded() const { return GetParam(); }

  DexMethod* maybe_exclude(DexMethod* method) const {
    if (excluded()) {
      method->rstate.set_no_optimizations();
    }
    return method;
  }

  // Analyzes `scope` as GlobalTypeAnalysisPass does by default.
  static std::unique_ptr<GlobalTypeAnalyzer> analyze(const Scope& scope) {
    walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
    GlobalTypeAnalysis analysis(/* max_global_analysis_iteration */ 10,
                                /* use_multiple_callee_callgraph */ true);
    return analysis.analyze(scope);
  }

  DexTypeDomain expected(DexTypeDomain known) const {
    return excluded() ? DexTypeDomain::top() : std::move(known);
  }
};

INSTANTIATE_TEST_SUITE_P(Excluded,
                         GlobalTypeAnalysisNoOptimizationsTest,
                         ::testing::Bool());

// Java: static O make() { return new O(); }
//       static void foo() { bar(make()); }
// At run time, `make` may return null or an instance of a subclass of O.
TEST_P(GlobalTypeAnalysisNoOptimizationsTest, ReturnTypeTest) {
  Scope scope;
  prepare_scope(scope);
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  auto* meth_make = maybe_exclude(assembler::method_from_string(R"(
    (method (public static) "LA;.make:()LO;"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (return-object v0)
     )
    )
  )"));
  creator.add_method(meth_make);
  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:(LO;)V"
     ((load-param-object v0) (return-void)))
  )");
  creator.add_method(meth_bar);
  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (invoke-static () "LA;.make:()LO;")
      (move-result-object v0)
      (invoke-static (v0) "LA;.bar:(LO;)V")
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  auto gta = analyze(scope);
  EXPECT_EQ(gta->get_whole_program_state().get_return_type(meth_make),
            expected(get_type_domain("LO;")));
  const auto& graph = gta->get_call_graph();
  EXPECT_EQ(gta->get_entry_state_at(graph.node(meth_bar))
                .get(CURRENT_PARTITION_LABEL)
                .get(0),
            expected(get_type_domain("LO;")));
}

// Java: class M extends O {}
//       abstract class Base { abstract O get(); }
//       class Sub1 extends Base { O get() { return new M(); } }
//       class Sub2 extends Base { O get() { throw new RuntimeException(); } }
//       static void foo(Base b) { bar(b.get()); }
// The call graph resolves `b.get()` to both overrides. At run time, `Sub2.get`
// may return a plain O, or null.
TEST_P(GlobalTypeAnalysisNoOptimizationsTest, NeverReturningOverrideTest) {
  Scope scope;
  prepare_scope(scope);
  ClassCreator m_creator(DexType::make_type("LM;"));
  m_creator.set_super(DexType::make_type("LO;"));
  m_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LM;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (return-void)
     )
    )
  )"));
  scope.push_back(m_creator.create());
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  base_creator.add_method(DexMethod::make_method("LBase;.get:()LO;")
                              ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                              /* is_virtual */ true));
  scope.push_back(base_creator.create());
  ClassCreator sub1_creator(DexType::make_type("LSub1;"));
  sub1_creator.set_super(DexType::make_type("LBase;"));
  sub1_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LSub1;.get:()LO;"
     (
      (load-param-object v1)
      (new-instance "LM;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LM;.<init>:()V")
      (return-object v0)
     )
    )
  )"));
  scope.push_back(sub1_creator.create());
  ClassCreator sub2_creator(DexType::make_type("LSub2;"));
  sub2_creator.set_super(DexType::make_type("LBase;"));
  sub2_creator.add_method(maybe_exclude(assembler::method_from_string(R"(
    (method (public) "LSub2;.get:()LO;"
     (
      (load-param-object v1)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v0)
     )
    )
  )")));
  scope.push_back(sub2_creator.create());
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:(LO;)V"
     ((load-param-object v0) (return-void)))
  )");
  creator.add_method(meth_bar);
  auto* meth_foo = assembler::method_from_string(R"(
    (method (public static) "LA;.foo:(LBase;)V"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LBase;.get:()LO;")
      (move-result-object v1)
      (invoke-static (v1) "LA;.bar:(LO;)V")
      (return-void)
     )
    )
  )");
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  auto gta = analyze(scope);
  const auto& graph = gta->get_call_graph();
  EXPECT_EQ(gta->get_entry_state_at(graph.node(meth_bar))
                .get(CURRENT_PARTITION_LABEL)
                .get(0),
            expected(get_type_domain("LM;")));
}

// Java: static void foo() { bar(new O()); }
// At run time, `foo` may pass `bar` null or an instance of a subclass of O.
TEST_P(GlobalTypeAnalysisNoOptimizationsTest, ArgumentTypeTest) {
  Scope scope;
  prepare_scope(scope);
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  auto* meth_bar = assembler::method_from_string(R"(
    (method (public static) "LA;.bar:(LO;)V"
     ((load-param-object v0) (return-void)))
  )");
  creator.add_method(meth_bar);
  auto* meth_foo = maybe_exclude(assembler::method_from_string(R"(
    (method (public static) "LA;.foo:()V"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (invoke-static (v0) "LA;.bar:(LO;)V")
      (return-void)
     )
    )
  )"));
  meth_foo->rstate.set_root();
  creator.add_method(meth_foo);
  scope.push_back(creator.create());

  auto gta = analyze(scope);
  const auto& graph = gta->get_call_graph();
  EXPECT_EQ(gta->get_entry_state_at(graph.node(meth_bar))
                .get(CURRENT_PARTITION_LABEL)
                .get(0),
            expected(get_type_domain("LO;")));
}

// Java: static O f1;
//       static void init() { f1 = new O(); }
// At run time, `init` may store an instance of a subclass of O.
TEST_P(GlobalTypeAnalysisNoOptimizationsTest, FieldTypeTest) {
  Scope scope;
  prepare_scope(scope);
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  auto* field_1 = DexField::make_field("LA;.f1:LO;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  creator.add_field(field_1);
  auto* meth_init = maybe_exclude(assembler::method_from_string(R"(
    (method (public static) "LA;.init:()V"
     (
      (new-instance "LO;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (sput-object v0 "LA;.f1:LO;")
      (return-void)
     )
    )
  )"));
  meth_init->rstate.set_root();
  creator.add_method(meth_init);
  scope.push_back(creator.create());

  auto gta = analyze(scope);
  EXPECT_EQ(gta->get_whole_program_state().get_field_type(field_1),
            expected(get_type_domain("LO;").join(DexTypeDomain::null())));
}

// Java: class M extends O {}
//       static O make() { return new M(); }
//       static boolean isM() { return make() instanceof M; }
// GlobalTypeAnalysisPass folds the `instance-of` only when it may take the
// type from the body of `make`, which at run time may return a plain O, or
// null.
TEST_P(GlobalTypeAnalysisNoOptimizationsTest, InstanceOfOnResultTest) {
  Scope scope;
  prepare_scope(scope);
  ClassCreator m_creator(DexType::make_type("LM;"));
  m_creator.set_super(DexType::make_type("LO;"));
  m_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LM;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LO;.<init>:()V")
      (return-void)
     )
    )
  )"));
  scope.push_back(m_creator.create());
  ClassCreator creator(DexType::make_type("LA;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(maybe_exclude(assembler::method_from_string(R"(
    (method (public static) "LA;.make:()LO;"
     (
      (new-instance "LM;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LM;.<init>:()V")
      (return-object v0)
     )
    )
  )")));
  auto* meth_is_m = assembler::method_from_string(R"(
    (method (public static) "LA;.isM:()Z"
     (
      (invoke-static () "LA;.make:()LO;")
      (move-result-object v0)
      (instance-of v0 "LM;")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )");
  meth_is_m->rstate.set_root();
  creator.add_method(meth_is_m);
  scope.push_back(creator.create());

  auto gta = analyze(scope);
  Transform transform;
  auto stats = transform.apply(*gta->get_replayable_local_analysis(meth_is_m),
                               gta->get_whole_program_state(), meth_is_m,
                               /* null_assertion_set */ {});
  EXPECT_EQ(stats.type_check_removed, excluded() ? 0u : 1u);
}
