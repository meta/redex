/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StaticFieldAccessAnalysis.h"

#include <sstream>
#include <string>

#include <gtest/gtest.h>

#include "Creators.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "Walkers.h"

namespace cp = constant_propagation;

struct StaticFieldAccessAnalysisTest : public RedexTest {};

namespace {

void add_static_field(const char* name, ClassCreator* creator) {
  auto* field = DexField::make_field(name)->make_concrete(
      ACC_PUBLIC | ACC_STATIC, DexEncodedValue::zero_for_type(type::_int()));
  creator->add_field(field);
}

// What the code that the only invoke in the class initializer of `cls` runs
// may write, as `analyze_clinit_writes` finds it.
cp::StaticFieldAccessAnalysis::Result writes_at_invoke(
    cp::StaticFieldAccessAnalysis& analysis, const DexClass* cls) {
  auto* code = cls->get_clinit()->get_code();
  cfg::ScopedCFG cfg(code);
  auto writes = analysis.analyze_clinit_writes(cls);
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (opcode::is_an_invoke(mie.insn->opcode())) {
      auto it = writes.find(mie.insn);
      if (it != writes.end()) {
        return it->second;
      }
    }
  }
  ADD_FAILURE() << "no write summary for an invoke of " << show(cls);
  return cp::StaticFieldAccessAnalysis::Result();
}

} // namespace

// `LFoo;.<clinit>` calls `d0`, and each `di` calls `ai` and `bi`, which both
// call `d(i+1)`. Every method is analyzed once, not once per path to it.
TEST_F(StaticFieldAccessAnalysisTest, AnalyzesSharedCalleesOnce) {
  constexpr size_t kLevels = 10;
  ClassCreator creator(DexType::make_type("LFoo;"));
  creator.set_super(type::java_lang_Object());
  add_static_field("LFoo;.x:I", &creator);
  creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.d0:()V")
        (return-void)
      )
    )
  )"));
  for (size_t i = 0; i < kLevels; ++i) {
    auto next = std::to_string(i + 1);
    auto level = std::to_string(i);
    creator.add_method(assembler::method_from_string(
        "(method (public static) \"LFoo;.d" + level +
        ":()V\" ((invoke-static () \"LFoo;.a" + level +
        ":()V\") (invoke-static () \"LFoo;.b" + level +
        ":()V\") (return-void)))"));
    for (const auto* name : {"a", "b"}) {
      creator.add_method(assembler::method_from_string(
          "(method (public static) \"LFoo;." + std::string(name) + level +
          ":()V\" ((invoke-static () \"LFoo;.d" + next +
          ":()V\") (return-void)))"));
    }
  }
  creator.add_method(assembler::method_from_string(
      "(method (public static) \"LFoo;.d" + std::to_string(kLevels) +
      ":()V\" ((sget \"LFoo;.x:I\") (move-result-pseudo v0) "
      "(return-void)))"));
  auto* cls = creator.create();
  Scope scope{cls};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto graph = cp::build_class_init_graph(scope);
  auto method_override_graph = method_override_graph::build_graph(scope);
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto reads = analysis.analyze_reads(cls->get_clinit());

  EXPECT_TRUE(reads.contains(DexField::get_field("LFoo;.x:I")->as_def()));
  // The initializer, `d0` to `d10`, and `a0` to `a9` and `b0` to `b9`.
  EXPECT_EQ(analysis.num_method_analyses(), 3 * kLevels + 2);
}

// `LFoo;.<clinit>` calls `m0`, and each `mi` calls `m(i+1)`, 100,000 deep;
// the last one reads and writes `x`. The analysis follows the chain without
// running out of stack, for reads and for writes.
TEST_F(StaticFieldAccessAnalysisTest, FollowsDeepCallChains) {
  constexpr size_t kDepth = 100000;
  ClassCreator creator(DexType::make_type("LFoo;"));
  creator.set_super(type::java_lang_Object());
  add_static_field("LFoo;.x:I", &creator);
  creator.add_method(assembler::method_from_string(R"(
    (method (public static constructor) "LFoo;.<clinit>:()V"
      (
        (invoke-static () "LFoo;.m0:()V")
        (return-void)
      )
    )
  )"));
  for (size_t i = 0; i < kDepth; ++i) {
    creator.add_method(assembler::method_from_string(
        "(method (public static) \"LFoo;.m" + std::to_string(i) +
        ":()V\" ((invoke-static () \"LFoo;.m" + std::to_string(i + 1) +
        ":()V\") (return-void)))"));
  }
  creator.add_method(assembler::method_from_string(
      "(method (public static) \"LFoo;.m" + std::to_string(kDepth) +
      ":()V\" ((sget \"LFoo;.x:I\") (move-result-pseudo v0) "
      "(sput v0 \"LFoo;.x:I\") (return-void)))"));
  auto* cls = creator.create();
  Scope scope{cls};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto graph = cp::build_class_init_graph(scope);
  auto method_override_graph = method_override_graph::build_graph(scope);
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto reads = analysis.analyze_reads(cls->get_clinit());

  auto* field_x = DexField::get_field("LFoo;.x:I")->as_def();
  EXPECT_TRUE(reads.contains(field_x));
  EXPECT_EQ(analysis.num_method_analyses(), kDepth + 2);
  auto writes = writes_at_invoke(analysis, cls);
  EXPECT_FALSE(writes.is_top());
  EXPECT_TRUE(writes.contains(field_x));
}

// `Adapter` implements the app interface method `IInh.run` with the method
// it inherits from `LibBase`, which is not part of the app, so the call graph
// lists `IInh.run` as dynamic: it cannot list every method the call may run.
// The analysis gives up on such a call, although its only callee in the app,
// `AppInh.run`, writes nothing.
TEST_F(StaticFieldAccessAnalysisTest,
       CallsOfMethodsImplementedByInheritedExternalMethodsWriteAny) {
  ClassCreator intf_creator(DexType::make_type("LIInh;"));
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.set_super(type::java_lang_Object());
  auto* run = DexMethod::make_method("LIInh;.run:()V")
                  ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                  /* is_virtual */ true);
  intf_creator.add_method(run);
  auto* intf = intf_creator.create();
  ClassCreator lib_creator(DexType::make_type("LLibBase;"));
  lib_creator.set_super(type::java_lang_Object());
  lib_creator.set_external();
  auto* lib_run =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LLibBase;.run:()V"));
  lib_run->set_access(ACC_PUBLIC);
  lib_run->set_virtual(true);
  lib_run->set_external();
  lib_creator.add_method(lib_run);
  lib_creator.create();
  auto* adapter = assembler::class_from_string(R"(
    (class (public) "LAdapter;" extends "LLibBase;" implements "LIInh;"
    )
  )");
  auto* impl = assembler::class_from_string(R"(
    (class (public) "LAppInh;" implements "LIInh;"
      (method (public) "LAppInh;.run:()V"
        ((return-void)))
    )
  )");
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooInh;"
      (field (public static) "LFooInh;.r:LIInh;")
      (method (public static constructor) "LFooInh;.<clinit>:()V"
        (
          (sget-object "LFooInh;.r:LIInh;")
          (move-result-pseudo-object v0)
          (invoke-interface (v0) "LIInh;.run:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{intf, adapter, impl, foo};
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::multiple_callee_graph(*method_override_graph, scope,
                                        /* big_override_threshold */ 5);
  ASSERT_FALSE(root(run));
  ASSERT_TRUE(can_rename(run));
  ASSERT_EQ(graph.get_dynamic_methods().count(run), 1);
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, foo).is_top());
}

// `IRunObf.run` is kept with `allowobfuscation`: renamable, but still a root,
// so a `Proxy` may implement it as well as the only implementation in the
// app, which writes nothing.
TEST_F(StaticFieldAccessAnalysisTest,
       CallsOfRenamableKeptInterfaceMethodsWriteAny) {
  ClassCreator intf_creator(DexType::make_type("LIRunObf;"));
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.set_super(type::java_lang_Object());
  auto* run = DexMethod::make_method("LIRunObf;.run:()V")
                  ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                  /* is_virtual */ true);
  intf_creator.add_method(run);
  auto* intf = intf_creator.create();
  auto* impl = assembler::class_from_string(R"(
    (class (public) "LRunObfImpl;" implements "LIRunObf;"
      (method (public) "LRunObfImpl;.run:()V"
        ((return-void)))
    )
  )");
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooRunObf;"
      (field (public static) "LFooRunObf;.r:LIRunObf;")
      (method (public static constructor) "LFooRunObf;.<clinit>:()V"
        (
          (sget-object "LFooRunObf;.r:LIRunObf;")
          (move-result-pseudo-object v0)
          (invoke-interface (v0) "LIRunObf;.run:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{intf, impl, foo};
  keep_rules::ProguardConfiguration pg_config;
  std::istringstream pg_config_text(
      "-keep,allowobfuscation interface IRunObf { *; }");
  keep_rules::proguard_parser::parse(pg_config_text, &pg_config);
  ProguardMap proguard_map;
  apply_deobfuscated_names({DexClasses(scope.begin(), scope.end())},
                           proguard_map);
  process_proguard_rules(proguard_map, scope, /* external_classes */ {},
                         pg_config, /* keep_all_annotation_classes */ true);
  ASSERT_TRUE(root(run));
  ASSERT_TRUE(can_rename(run));
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::multiple_callee_graph(*method_override_graph, scope,
                                        /* big_override_threshold */ 5);
  // Not dynamic in the graph, so only the check of runtime implementations
  // makes the call unknown.
  ASSERT_EQ(graph.get_dynamic_methods().count(run), 0);
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, foo).is_top());
}

// A kept interface method with a default implementation can be implemented by
// a `Proxy` whose handler writes the field.
TEST_F(StaticFieldAccessAnalysisTest, CallsOfKeptDefaultMethodsWriteAny) {
  ClassCreator intf_creator(DexType::make_type("LIDefault;"));
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LIDefault;.run:()V"
      ((return-void)))
  )"));
  auto* intf = intf_creator.create();
  auto* run = DexMethod::get_method("LIDefault;.run:()V")->as_def();
  run->rstate.set_root();
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooDefault;"
      (field (public static) "LFooDefault;.r:LIDefault;")
      (method (public static constructor) "LFooDefault;.<clinit>:()V"
        (
          (sget-object "LFooDefault;.r:LIDefault;")
          (move-result-pseudo-object v0)
          (invoke-interface (v0) "LIDefault;.run:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{intf, foo};
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, foo).is_top());
}

// Java:
//   class RCycle {
//     static int a = Helper.compute();
//   }
//   class Helper { static int compute() { return RCycle.a + 1; } }
// `compute` reads `RCycle.a`, which would start the initializer of `RCycle`,
// which writes `a`. But `RCycle` has started initializing when its initializer
// calls `compute`, so the call writes nothing.
TEST_F(StaticFieldAccessAnalysisTest,
       InitializerThatHasStartedDoesNotRunAgain) {
  auto* helper = assembler::class_from_string(R"(
    (class (public) "LHelper;"
      (method (public static) "LHelper;.compute:()I"
        (
          (sget "LRCycle;.a:I")
          (move-result-pseudo v0)
          (add-int/lit v0 v0 1)
          (return v0)
        )
      )
    )
  )");
  auto* r_cycle = assembler::class_from_string(R"(
    (class (public) "LRCycle;"
      (field (public static) "LRCycle;.a:I")
      (method (public static constructor) "LRCycle;.<clinit>:()V"
        (
          (invoke-static () "LHelper;.compute:()I")
          (move-result v0)
          (sput v0 "LRCycle;.a:I")
          (return-void)
        )
      )
    )
  )");
  Scope scope{helper, r_cycle};
  for (auto* cls : scope) {
    for (auto* m : cls->get_all_methods()) {
      m->get_code()->build_cfg();
    }
  }
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, r_cycle).empty());
}

// `ShimW.call` is excluded from optimization: the code it runs at run time may
// differ from the code Redex sees, which writes nothing, so it may write any
// field.
TEST_F(StaticFieldAccessAnalysisTest, WritesOfMethodNotOptimizedAreAny) {
  auto* shim = assembler::class_from_string(R"(
    (class (public) "LShimW;"
      (method (public static) "LShimW;.call:()V"
        ((return-void)))
    )
  )");
  shim->find_method_from_simple_deobfuscated_name("call")
      ->rstate.set_no_optimizations();
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooShimW;"
      (field (public static) "LFooShimW;.x:I")
      (method (public static constructor) "LFooShimW;.<clinit>:()V"
        (
          (invoke-static () "LShimW;.call:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{shim, foo};
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, foo).is_top());
}

// `System.currentTimeMillis` is a method of a class that is not part of the
// app, so it writes no static field of the app.
TEST_F(StaticFieldAccessAnalysisTest, WritesOfCallsThatRunNoAppCodeAreNone) {
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooTime;"
      (field (public static) "LFooTime;.x:I")
      (method (public static constructor) "LFooTime;.<clinit>:()V"
        (
          (invoke-static () "Ljava/lang/System;.currentTimeMillis:()J")
          (return-void)
        )
      )
    )
  )");
  Scope scope{foo};
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto writes = writes_at_invoke(analysis, foo);
  ASSERT_FALSE(writes.is_top());
  EXPECT_TRUE(writes.empty());
}

// Java:
//   class AStart {
//     static int f;
//     static { f = 1; HelperStart.touch(); }
//   }
//   class HelperStart { static void touch() { int unused = CStart.y; } }
//   class CStart { static int y; static { AStart.f = 2; } }
// `touch` starts the initializer of `CStart`, which writes `AStart.f`, so the
// call writes `AStart.f`.
TEST_F(StaticFieldAccessAnalysisTest,
       CallStartingAnotherInitializerWritesWhatItWrites) {
  auto* a = assembler::class_from_string(R"(
    (class (public) "LAStart;"
      (field (public static) "LAStart;.f:I")
      (method (public static constructor) "LAStart;.<clinit>:()V"
        (
          (const v0 1)
          (sput v0 "LAStart;.f:I")
          (invoke-static () "LHelperStart;.touch:()V")
          (return-void)
        )
      )
    )
  )");
  auto* helper = assembler::class_from_string(R"(
    (class (public) "LHelperStart;"
      (method (public static) "LHelperStart;.touch:()V"
        (
          (sget "LCStart;.y:I")
          (move-result-pseudo v0)
          (return-void)
        )
      )
    )
  )");
  auto* c = assembler::class_from_string(R"(
    (class (public) "LCStart;"
      (field (public static) "LCStart;.y:I")
      (method (public static constructor) "LCStart;.<clinit>:()V"
        (
          (const v0 2)
          (sput v0 "LAStart;.f:I")
          (return-void)
        )
      )
    )
  )");
  Scope scope{a, helper, c};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto writes = writes_at_invoke(analysis, a);
  ASSERT_FALSE(writes.is_top());
  EXPECT_EQ(writes.size(), 1);
  EXPECT_TRUE(writes.contains(DexField::get_field("LAStart;.f:I")->as_def()));
}

// Java:
//   class ACycle {
//     static int f, g, z;
//     static { g = 1; CCycle.m(); }
//   }
//   class CCycle {
//     static { int unused = ACycle.z; ACycle.f = 2; }
//     static void m() {}
//   }
// The call starts the initializer of `CCycle`, which writes `ACycle.f`. That
// initializer would start the initializer of `ACycle`, which writes
// `ACycle.g`, but `ACycle` has started initializing when the call runs, so the
// call writes only `ACycle.f`.
TEST_F(StaticFieldAccessAnalysisTest,
       InitializerCycleAddsOnlyInitializersThatHaveNotStarted) {
  auto* a = assembler::class_from_string(R"(
    (class (public) "LACycle;"
      (field (public static) "LACycle;.f:I")
      (field (public static) "LACycle;.g:I")
      (field (public static) "LACycle;.z:I")
      (method (public static constructor) "LACycle;.<clinit>:()V"
        (
          (const v0 1)
          (sput v0 "LACycle;.g:I")
          (invoke-static () "LCCycle;.m:()V")
          (return-void)
        )
      )
    )
  )");
  auto* c = assembler::class_from_string(R"(
    (class (public) "LCCycle;"
      (method (public static constructor) "LCCycle;.<clinit>:()V"
        (
          (sget "LACycle;.z:I")
          (move-result-pseudo v0)
          (const v0 2)
          (sput v0 "LACycle;.f:I")
          (return-void)
        )
      )
      (method (public static) "LCCycle;.m:()V"
        ((return-void)))
    )
  )");
  Scope scope{a, c};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto writes = writes_at_invoke(analysis, a);
  ASSERT_FALSE(writes.is_top());
  EXPECT_EQ(writes.size(), 1);
  EXPECT_TRUE(writes.contains(DexField::get_field("LACycle;.f:I")->as_def()));
}
