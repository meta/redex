/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StaticFieldAccessAnalysis.h"

#include <sstream>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Resolver.h"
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

// interface IRun { void run(); }
Scope make_irun_scope() {
  ClassCreator irun_creator(DexType::make_type("LIRun;"));
  irun_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  irun_creator.set_super(type::java_lang_Object());
  irun_creator.add_method(
      DexMethod::make_method("LIRun;.run:()V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  return {irun_creator.create()};
}

// For the only invoke in `method`: the methods other than class initializers
// that `graph` links it to, and the method that the analysis resolves it to.
struct GraphCall {
  UnorderedSet<const DexMethod*> callees;
  const DexMethod* resolved{nullptr};
};
GraphCall graph_call_in(const call_graph::Graph& graph,
                        const DexMethod* method) {
  GraphCall call;
  for (const auto& mie :
       cfg::ConstInstructionIterable(method->get_code()->cfg())) {
    if (!opcode::is_an_invoke(mie.insn->opcode())) {
      continue;
    }
    call.resolved = resolve_invoke_method(mie.insn, method);
    for (const auto* callee :
         UnorderedIterable(resolve_callees_in_graph(graph, mie.insn))) {
      if (!method::is_clinit(callee)) {
        call.callees.insert(callee);
      }
    }
  }
  return call;
}

// Asserts that `graph` links the only invoke in the class initializer of `cls`
// to exactly `callees` and does not mark the method it resolves to, if any, as
// dynamic.
void expect_graph_links(const call_graph::Graph& graph,
                        const DexClass* cls,
                        const std::vector<std::string>& callees) {
  auto call = graph_call_in(graph, cls->get_clinit());
  EXPECT_EQ(call.callees.size(), callees.size());
  for (const auto& name : callees) {
    auto* callee = DexMethod::get_method(name);
    EXPECT_TRUE(callee != nullptr && call.callees.count(callee->as_def()) != 0)
        << name;
  }
  EXPECT_TRUE(call.resolved == nullptr ||
              graph.get_dynamic_methods().count(call.resolved) == 0);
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
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  EXPECT_EQ(call_graph::multiple_callee_graph(*method_override_graph, scope,
                                              /* big_override_threshold */ 5)
                .get_dynamic_methods()
                .count(run),
            1);
  // The complete call graph marks no method as dynamic and links the call to
  // `RunObfImpl.run`, so only the analysis's own check of runtime
  // implementations makes the call unknown.
  auto graph = call_graph::complete_call_graph(*method_override_graph, scope);
  expect_graph_links(graph, foo, {"LRunObfImpl;.run:()V"});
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

// Java:
//   class AStarted {
//     static int x;
//     static { int b = BStarted.f; helper(); int c = CStarted.g;
//              int d = DStarted.h; }
//     static void helper() {}
//   }
//   class BStarted { static int f; static { AStarted.x = 7; } }
//   class CStarted { static int g; static { g = 1; } }
//   class DStarted {
//     static int h;
//     static { load(); }
//     static native void load();
//   }
// Each read of another class's field gets the fields of `AStarted` that the
// initializer it starts may access: `x` for `BStarted`, none for `CStarted`,
// which accesses only its own fields, and any for `DStarted`, which calls a
// native method of the app, which may access any field through JNI. The call
// of `helper` gets no entry.
TEST_F(StaticFieldAccessAnalysisTest,
       StartedClinitAccessesAreTheClassFieldsThatStartedInitializersAccess) {
  auto make_class = [](const char* name,
                       const char* field,
                       const char* clinit,
                       const char* other_method = nullptr) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    add_static_field(field, &creator);
    creator.add_method(assembler::method_from_string(clinit));
    if (other_method != nullptr) {
      creator.add_method(assembler::method_from_string(other_method));
    }
    return creator.create();
  };
  auto* a = make_class("LAStarted;", "LAStarted;.x:I", R"(
    (method (public static constructor) "LAStarted;.<clinit>:()V"
      (
        (sget "LBStarted;.f:I")
        (move-result-pseudo v0)
        (invoke-static () "LAStarted;.helper:()V")
        (sget "LCStarted;.g:I")
        (move-result-pseudo v0)
        (sget "LDStarted;.h:I")
        (move-result-pseudo v0)
        (return-void)
      )
    )
  )",
                       R"(
    (method (public static) "LAStarted;.helper:()V"
      ((return-void))
    )
  )");
  auto* b = make_class("LBStarted;", "LBStarted;.f:I", R"(
    (method (public static constructor) "LBStarted;.<clinit>:()V"
      (
        (const v0 7)
        (sput v0 "LAStarted;.x:I")
        (return-void)
      )
    )
  )");
  auto* c = make_class("LCStarted;", "LCStarted;.g:I", R"(
    (method (public static constructor) "LCStarted;.<clinit>:()V"
      (
        (const v0 1)
        (sput v0 "LCStarted;.g:I")
        (return-void)
      )
    )
  )");
  auto* d = make_class("LDStarted;", "LDStarted;.h:I", R"(
    (method (public static constructor) "LDStarted;.<clinit>:()V"
      (
        (invoke-static () "LDStarted;.load:()V")
        (return-void)
      )
    )
  )");
  d->add_method(DexMethod::make_method("LDStarted;.load:()V")
                    ->make_concrete(ACC_STATIC | ACC_NATIVE,
                                    /* is_virtual */ false));
  Scope scope{a, b, c, d};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto writes = analysis.analyze_started_clinit_accesses(a);

  UnorderedMap<std::string, const IRInstruction*> insns;
  for (const auto& mie :
       cfg::InstructionIterable(a->get_clinit()->get_code()->cfg())) {
    if (opcode::is_an_sget(mie.insn->opcode())) {
      insns.emplace(show(mie.insn->get_field()), mie.insn);
    } else if (opcode::is_an_invoke(mie.insn->opcode())) {
      insns.emplace(show(mie.insn->get_method()), mie.insn);
    }
  }
  ASSERT_EQ(insns.size(), 4);
  EXPECT_EQ(writes.size(), 3);
  EXPECT_EQ(writes.count(insns.at("LAStarted;.helper:()V")), 0);
  const auto& at_b = writes.at(insns.at("LBStarted;.f:I"));
  ASSERT_FALSE(at_b.is_top());
  EXPECT_EQ(at_b.size(), 1);
  EXPECT_TRUE(at_b.contains(DexField::get_field("LAStarted;.x:I")->as_def()));
  const auto& at_c = writes.at(insns.at("LCStarted;.g:I"));
  ASSERT_FALSE(at_c.is_top());
  EXPECT_TRUE(at_c.empty());
  EXPECT_TRUE(writes.at(insns.at("LDStarted;.h:I")).is_top());
}

// abstract class AbstractRun extends MissingBase implements IRun {}
// class SubRun extends AbstractRun { public void run() {} }
// class FooSub { static int x; static { FooSub.run.run(); } }
// class PlainRun extends AbstractRun {}
// where the call is an invoke-virtual of AbstractRun.run. It does not resolve
// in the app: on a PlainRun, which declares no run(), it runs the one from
// MissingBase.
TEST_F(StaticFieldAccessAnalysisTest, UnresolvedVirtualCallReadsAny) {
  auto scope = make_irun_scope();
  scope.push_back(assembler::class_from_string(R"(
    (class (public abstract) "LAbstractRun;" extends "LMissingBase;"
        implements "LIRun;")
  )"));
  scope.push_back(assembler::class_from_string(R"(
    (class (public) "LSubRun;" extends "LAbstractRun;"
      (method (public) "LSubRun;.run:()V"
        ((load-param-object v0) (return-void)))
    )
  )"));
  scope.push_back(assembler::class_from_string(R"(
    (class (public) "LPlainRun;" extends "LAbstractRun;")
  )"));
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooSub;"
      (field (public static) "LFooSub;.x:I")
      (field (public static) "LFooSub;.run:LAbstractRun;")
      (method (public static constructor) "LFooSub;.<clinit>:()V"
        (
          (sget-object "LFooSub;.run:LAbstractRun;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LAbstractRun;.run:()V")
          (return-void)
        )
      )
    )
  )");
  scope.push_back(foo);
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph = call_graph::multiple_callee_graph(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  // The call resolves to no method, and the graph links it to none.
  {
    auto call = graph_call_in(graph, foo->get_clinit());
    EXPECT_EQ(call.resolved, nullptr);
  }
  expect_graph_links(graph, foo, {});
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(analysis.analyze_reads(foo->get_clinit()).is_top());
}

// class Runner { void run() { FooRunner.seen = FooRunner.y; } }
// class FooRunner {
//   static int y;
//   static int seen;
//   static Runner runner;
//   static { FooRunner.runner.run(); }
// }
// Nothing overrides Runner.run, so the call runs only it, and the analysis
// reads what it reads.
TEST_F(StaticFieldAccessAnalysisTest,
       DispatchCallWithAllTargetsKnownReadsWhatTheyRead) {
  Scope scope{assembler::class_from_string(R"(
    (class (public) "LRunner;"
      (method (public) "LRunner;.run:()V"
        (
          (load-param-object v1)
          (sget "LFooRunner;.y:I")
          (move-result-pseudo v0)
          (sput v0 "LFooRunner;.seen:I")
          (return-void)
        )
      )
    )
  )"),
              assembler::class_from_string(R"(
    (class (public) "LFooRunner;"
      (field (public static) "LFooRunner;.y:I")
      (field (public static) "LFooRunner;.seen:I")
      (field (public static) "LFooRunner;.runner:LRunner;")
      (method (public static constructor) "LFooRunner;.<clinit>:()V"
        (
          (sget-object "LFooRunner;.runner:LRunner;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LRunner;.run:()V")
          (return-void)
        )
      )
    )
  )")};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto clinit_graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  auto multiple_graph = call_graph::multiple_callee_graph(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  for (const auto* graph : {&clinit_graph, &multiple_graph}) {
    cp::StaticFieldAccessAnalysis analysis(*graph, *method_override_graph, {});
    auto reads = analysis.analyze_reads(
        type_class(DexType::get_type("LFooRunner;"))->get_clinit());
    ASSERT_FALSE(reads.is_top());
    EXPECT_TRUE(
        reads.contains(DexField::get_field("LFooRunner;.y:I")->as_def()));
    EXPECT_FALSE(
        reads.contains(DexField::get_field("LFooRunner;.seen:I")->as_def()));
  }
}

// interface Task { default void run() { FooTask.seen = FooTask.y; } }
// class Adapter extends MissingBase implements Task {}
// class FooTask {
//   static int y;
//   static int seen;
//   static Task task;
//   static { FooTask.task.run(); }
// }
// where MissingBase is missing from the input, so it is not part of the app.
// On an Adapter, the call runs the run() that MissingBase may declare. Redex
// assumes that such a method reads no static field of the app itself (liberty
// "Static Initializers"), and code of the app it calls back may see the
// values the initializer stores after the call, so the analysis reads what
// Task.run reads, the one method the class initializer graph links the call
// to.
TEST_F(
    StaticFieldAccessAnalysisTest,
    DefaultMethodCallOnAClassWithAMissingSuperclassReadsWhatTheDefaultReads) {
  ClassCreator task_creator(DexType::make_type("LTask;"));
  task_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  task_creator.set_super(type::java_lang_Object());
  task_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LTask;.run:()V"
      (
        (load-param-object v1)
        (sget "LFooTask;.y:I")
        (move-result-pseudo v0)
        (sput v0 "LFooTask;.seen:I")
        (return-void)
      )
    )
  )"));
  Scope scope{task_creator.create(), assembler::class_from_string(R"(
    (class (public) "LAdapter;" extends "LMissingBase;" implements "LTask;")
  )"),
              assembler::class_from_string(R"(
    (class (public) "LFooTask;"
      (field (public static) "LFooTask;.y:I")
      (field (public static) "LFooTask;.seen:I")
      (field (public static) "LFooTask;.task:LTask;")
      (method (public static constructor) "LFooTask;.<clinit>:()V"
        (
          (sget-object "LFooTask;.task:LTask;")
          (move-result-pseudo-object v0)
          (invoke-interface (v0) "LTask;.run:()V")
          (return-void)
        )
      )
    )
  )")};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  // The graph links the call only to Task.run, which nothing overrides.
  expect_graph_links(graph, type_class(DexType::get_type("LFooTask;")),
                     {"LTask;.run:()V"});
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto reads = analysis.analyze_reads(
      type_class(DexType::get_type("LFooTask;"))->get_clinit());
  ASSERT_FALSE(reads.is_top());
  EXPECT_EQ(reads.size(), 2);
  EXPECT_TRUE(
      reads.contains(DexField::get_field("LFooTask;.task:LTask;")->as_def()));
  EXPECT_TRUE(reads.contains(DexField::get_field("LFooTask;.y:I")->as_def()));
}

// interface TaskV { default void run() { FooTaskV.seen = FooTaskV.y; } }
// class PlainTask implements TaskV {}
// class FooTaskV {
//   static int y;
//   static int seen;
//   static PlainTask task;
//   static { FooTaskV.task.run(); }
// }
// javac compiles the call to an invoke-virtual of PlainTask.run, which
// PlainTask inherits from TaskV. The analysis resolves the call to TaskV.run,
// as the graphs do, and reads what TaskV.run reads.
TEST_F(StaticFieldAccessAnalysisTest,
       VirtualCallOfDefaultMethodThroughAClassReadsWhatTheDefaultReads) {
  create_object_class();
  ClassCreator task_creator(DexType::make_type("LTaskV;"));
  task_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  task_creator.set_super(type::java_lang_Object());
  task_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LTaskV;.run:()V"
      (
        (load-param-object v1)
        (sget "LFooTaskV;.y:I")
        (move-result-pseudo v0)
        (sput v0 "LFooTaskV;.seen:I")
        (return-void)
      )
    )
  )"));
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooTaskV;"
      (field (public static) "LFooTaskV;.y:I")
      (field (public static) "LFooTaskV;.seen:I")
      (field (public static) "LFooTaskV;.task:LPlainTask;")
      (method (public static constructor) "LFooTaskV;.<clinit>:()V"
        (
          (sget-object "LFooTaskV;.task:LPlainTask;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LPlainTask;.run:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{task_creator.create(), assembler::class_from_string(R"(
    (class (public) "LPlainTask;" implements "LTaskV;")
  )"),
              foo};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto clinit_graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  auto multiple_graph = call_graph::multiple_callee_graph(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  for (const auto* graph : {&clinit_graph, &multiple_graph}) {
    expect_graph_links(*graph, foo, {"LTaskV;.run:()V"});
    EXPECT_EQ(graph_call_in(*graph, foo->get_clinit()).resolved,
              DexMethod::get_method("LTaskV;.run:()V"));
    cp::StaticFieldAccessAnalysis analysis(*graph, *method_override_graph, {});

    auto reads = analysis.analyze_reads(foo->get_clinit());
    ASSERT_FALSE(reads.is_top());
    EXPECT_EQ(reads.size(), 2);
    EXPECT_TRUE(reads.contains(
        DexField::get_field("LFooTaskV;.task:LPlainTask;")->as_def()));
    EXPECT_TRUE(
        reads.contains(DexField::get_field("LFooTaskV;.y:I")->as_def()));
  }
}

// interface TaskS { default void run() { FooTaskS.seen = FooTaskS.y; } }
// class BaseTask implements TaskS {}
// class SubTask extends BaseTask { void call() { super.run(); } }
// class FooTaskS {
//   static int y;
//   static int seen;
//   static SubTask task;
//   static { FooTaskS.task.call(); }
// }
// The invoke-super of BaseTask.run that javac compiles `super.run()` to
// resolves to TaskS.run, the default BaseTask inherits, for the analysis as
// for the graphs, so the analysis reads what TaskS.run reads.
TEST_F(StaticFieldAccessAnalysisTest,
       SuperCallOfDefaultMethodThroughAClassReadsWhatTheDefaultReads) {
  create_object_class();
  ClassCreator task_creator(DexType::make_type("LTaskS;"));
  task_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  task_creator.set_super(type::java_lang_Object());
  task_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LTaskS;.run:()V"
      (
        (load-param-object v1)
        (sget "LFooTaskS;.y:I")
        (move-result-pseudo v0)
        (sput v0 "LFooTaskS;.seen:I")
        (return-void)
      )
    )
  )"));
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooTaskS;"
      (field (public static) "LFooTaskS;.y:I")
      (field (public static) "LFooTaskS;.seen:I")
      (field (public static) "LFooTaskS;.task:LSubTask;")
      (method (public static constructor) "LFooTaskS;.<clinit>:()V"
        (
          (sget-object "LFooTaskS;.task:LSubTask;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LSubTask;.call:()V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{task_creator.create(), assembler::class_from_string(R"(
    (class (public) "LBaseTask;" implements "LTaskS;")
  )"),
              assembler::class_from_string(R"(
    (class (public) "LSubTask;" extends "LBaseTask;"
      (method (public) "LSubTask;.call:()V"
        (
          (load-param-object v0)
          (invoke-super (v0) "LBaseTask;.run:()V")
          (return-void)
        )
      )
    )
  )"),
              foo};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto clinit_graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  auto multiple_graph = call_graph::multiple_callee_graph(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  auto* call = DexMethod::get_method("LSubTask;.call:()V")->as_def();
  for (const auto* graph : {&clinit_graph, &multiple_graph}) {
    auto super_call = graph_call_in(*graph, call);
    EXPECT_EQ(super_call.resolved, DexMethod::get_method("LTaskS;.run:()V"));
    EXPECT_EQ(super_call.callees.size(), 1);
    EXPECT_EQ(super_call.callees.count(
                  DexMethod::get_method("LTaskS;.run:()V")->as_def()),
              1);
    cp::StaticFieldAccessAnalysis analysis(*graph, *method_override_graph, {});

    auto reads = analysis.analyze_reads(foo->get_clinit());
    ASSERT_FALSE(reads.is_top());
    EXPECT_EQ(reads.size(), 2);
    EXPECT_TRUE(reads.contains(
        DexField::get_field("LFooTaskS;.task:LSubTask;")->as_def()));
    EXPECT_TRUE(
        reads.contains(DexField::get_field("LFooTaskS;.y:I")->as_def()));
  }
}

// As UnresolvedVirtualCallReadsAny, for writes: an invoke-virtual of
// AbstractRun.run does not resolve in the app, so it may write any field.
TEST_F(StaticFieldAccessAnalysisTest, UnresolvedVirtualCallWritesAny) {
  auto scope = make_irun_scope();
  scope.push_back(assembler::class_from_string(R"(
    (class (public abstract) "LAbstractRun;" extends "LMissingBase;"
        implements "LIRun;")
  )"));
  scope.push_back(assembler::class_from_string(R"(
    (class (public) "LSubRun;" extends "LAbstractRun;"
      (method (public) "LSubRun;.run:()V"
        ((load-param-object v0) (return-void)))
    )
  )"));
  scope.push_back(assembler::class_from_string(R"(
    (class (public) "LPlainRun;" extends "LAbstractRun;")
  )"));
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFooSubW;"
      (field (public static) "LFooSubW;.x:I")
      (field (public static) "LFooSubW;.run:LAbstractRun;")
      (method (public static constructor) "LFooSubW;.<clinit>:()V"
        (
          (sget-object "LFooSubW;.run:LAbstractRun;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LAbstractRun;.run:()V")
          (return-void)
        )
      )
    )
  )");
  scope.push_back(foo);
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto graph = call_graph::multiple_callee_graph(
      *method_override_graph, scope, /* big_override_threshold */ 5);
  // The call resolves to no method, and the graph links it to none.
  {
    auto call = graph_call_in(graph, foo->get_clinit());
    EXPECT_EQ(call.resolved, nullptr);
  }
  expect_graph_links(graph, foo, {});
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  EXPECT_TRUE(writes_at_invoke(analysis, foo).is_top());
}

// Java:
//   class RootLazy { static int x; static { HelperLazy.start(); } }
//   class HelperLazy { static void start() { int unused = OtherLazy.y; } }
//   class OtherLazy { static int y; static { RootLazy.x = 1; } }
//   class UnrelatedLazy { static int z; static { z = 2; } }
// A graph rooted at the initializer of `RootLazy` alone still links the
// initializer of `OtherLazy`, which `start` starts, and leaves out the
// initializer of `UnrelatedLazy`, which nothing it runs starts. The code makes
// only static calls, so neither the graph nor the analysis asks for the
// override graph.
TEST_F(StaticFieldAccessAnalysisTest,
       GraphRootedAtSomeClassesWithoutVirtualCallsNeedsNoOverrideGraph) {
  auto* root = assembler::class_from_string(R"(
    (class (public) "LRootLazy;"
      (field (public static) "LRootLazy;.x:I")
      (method (public static constructor) "LRootLazy;.<clinit>:()V"
        (
          (invoke-static () "LHelperLazy;.start:()V")
          (return-void)
        )
      )
    )
  )");
  auto* helper = assembler::class_from_string(R"(
    (class (public) "LHelperLazy;"
      (method (public static) "LHelperLazy;.start:()V"
        (
          (sget "LOtherLazy;.y:I")
          (move-result-pseudo v0)
          (return-void)
        )
      )
    )
  )");
  auto* other = assembler::class_from_string(R"(
    (class (public) "LOtherLazy;"
      (field (public static) "LOtherLazy;.y:I")
      (method (public static constructor) "LOtherLazy;.<clinit>:()V"
        (
          (const v0 1)
          (sput v0 "LRootLazy;.x:I")
          (return-void)
        )
      )
    )
  )");
  auto* unrelated = assembler::class_from_string(R"(
    (class (public) "LUnrelatedLazy;"
      (field (public static) "LUnrelatedLazy;.z:I")
      (method (public static constructor) "LUnrelatedLazy;.<clinit>:()V"
        (
          (const v0 2)
          (sput v0 "LUnrelatedLazy;.z:I")
          (return-void)
        )
      )
    )
  )");
  Scope scope{root, helper, other, unrelated};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  std::unique_ptr<const method_override_graph::Graph> method_override_graph;
  size_t queries = 0;
  auto get_override_graph = [&]() -> const method_override_graph::Graph& {
    ++queries;
    if (!method_override_graph) {
      method_override_graph = method_override_graph::build_graph(scope);
    }
    return *method_override_graph;
  };
  const Scope root_classes{root};
  auto graph = call_graph::Graph(
      cp::ClassInitStrategy(get_override_graph, scope, root_classes));
  cp::StaticFieldAccessAnalysis analysis(graph, get_override_graph, {});

  EXPECT_TRUE(graph.has_node(other->get_clinit()));
  EXPECT_FALSE(graph.has_node(unrelated->get_clinit()));
  auto writes = writes_at_invoke(analysis, root);
  ASSERT_FALSE(writes.is_top());
  EXPECT_EQ(writes.size(), 1);
  EXPECT_TRUE(writes.contains(DexField::get_field("LRootLazy;.x:I")->as_def()));
  EXPECT_EQ(queries, 0);
  EXPECT_EQ(method_override_graph, nullptr);
}

// Java:
//   class RootVirtual {
//     static int x;
//     static BaseVirtual b;
//     static { b.run(); }
//   }
//   class BaseVirtual {
//     void run() { System.nanoTime(); RootVirtual.x = 1; }
//   }
// Building the call graph asks for the override graph, since the graph links
// the virtual call only if nothing overrides `run`. The analysis asks for it
// only when it checks whether the call of `System.nanoTime`, a method of a
// class that is not part of the app, runs no app code. An override graph built
// on first use gives the same writes as one given up front.
TEST_F(StaticFieldAccessAnalysisTest,
       OverrideGraphBuiltOnFirstUseGivesTheSameWrites) {
  auto* root = assembler::class_from_string(R"(
    (class (public) "LRootVirtual;"
      (field (public static) "LRootVirtual;.x:I")
      (field (public static) "LRootVirtual;.b:LBaseVirtual;")
      (method (public static constructor) "LRootVirtual;.<clinit>:()V"
        (
          (sget-object "LRootVirtual;.b:LBaseVirtual;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LBaseVirtual;.run:()V")
          (return-void)
        )
      )
    )
  )");
  auto* base = assembler::class_from_string(R"(
    (class (public) "LBaseVirtual;"
      (method (public) "LBaseVirtual;.run:()V"
        (
          (load-param-object v1)
          (invoke-static () "Ljava/lang/System;.nanoTime:()J")
          (const v0 1)
          (sput v0 "LRootVirtual;.x:I")
          (return-void)
        )
      )
    )
  )");
  Scope scope{root, base};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  std::unique_ptr<const method_override_graph::Graph> lazy_override_graph;
  auto build_on_first_use = [&]() -> const method_override_graph::Graph& {
    if (!lazy_override_graph) {
      lazy_override_graph = method_override_graph::build_graph(scope);
    }
    return *lazy_override_graph;
  };
  size_t graph_queries = 0;
  size_t analysis_queries = 0;
  const Scope root_classes{root};
  auto lazy_graph = call_graph::Graph(cp::ClassInitStrategy(
      [&]() -> const method_override_graph::Graph& {
        ++graph_queries;
        return build_on_first_use();
      },
      scope, root_classes));
  cp::StaticFieldAccessAnalysis lazy(
      lazy_graph,
      [&]() -> const method_override_graph::Graph& {
        ++analysis_queries;
        return build_on_first_use();
      },
      {});
  EXPECT_GT(graph_queries, 0);
  EXPECT_EQ(analysis_queries, 0);
  auto method_override_graph = method_override_graph::build_graph(scope);
  auto eager_graph =
      call_graph::Graph(cp::ClassInitStrategy(*method_override_graph, scope));
  cp::StaticFieldAccessAnalysis eager(eager_graph, *method_override_graph, {});

  auto lazy_writes = writes_at_invoke(lazy, root);
  EXPECT_GT(analysis_queries, 0);
  ASSERT_FALSE(lazy_writes.is_top());
  EXPECT_EQ(lazy_writes.size(), 1);
  EXPECT_TRUE(
      lazy_writes.contains(DexField::get_field("LRootVirtual;.x:I")->as_def()));
  EXPECT_EQ(lazy_writes, writes_at_invoke(eager, root));
}

// class B { static int first, second, third; static { A.x = 7; } }
// class A {
//   static int x;
//   static boolean flag;
//   static {
//     if (flag) { int t = B.first; }
//     int u = B.second;  // B's initializer has not run if `flag` is false
//     int v = B.third;   // B's initializer has started on every path
//     helper();
//   }
//   static void helper() {}
// }
// Each read of a B field gets an entry with what B's initializer may access;
// the entry is empty once B has started initializing on every path to the
// read. The call gets none.
TEST_F(StaticFieldAccessAnalysisTest,
       StartedClinitAccessesCountInitializersNotStartedOnEveryPath) {
  auto* b = assembler::class_from_string(R"(
    (class (public) "LB;"
      (field (public static) "LB;.first:I")
      (field (public static) "LB;.second:I")
      (field (public static) "LB;.third:I")
      (method (public static constructor) "LB;.<clinit>:()V"
        (
          (const v0 7)
          (sput v0 "LA;.x:I")
          (return-void)
        )
      )
    )
  )");
  auto* a = assembler::class_from_string(R"(
    (class (public) "LA;"
      (field (public static) "LA;.x:I")
      (field (public static) "LA;.flag:Z")
      (method (public static constructor) "LA;.<clinit>:()V"
        (
          (sget-boolean "LA;.flag:Z")
          (move-result-pseudo v0)
          (if-eqz v0 :join)
          (sget "LB;.first:I")
          (move-result-pseudo v1)
          (:join)
          (sget "LB;.second:I")
          (move-result-pseudo v1)
          (sget "LB;.third:I")
          (move-result-pseudo v1)
          (invoke-static () "LA;.helper:()V")
          (return-void)
        )
      )
      (method (public static) "LA;.helper:()V"
        (
          (return-void)
        )
      )
    )
  )");
  Scope scope{b, a};
  walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto graph = cp::build_class_init_graph(scope);
  auto method_override_graph = method_override_graph::build_graph(scope);
  cp::StaticFieldAccessAnalysis analysis(graph, *method_override_graph, {});

  auto writes = analysis.analyze_started_clinit_accesses(a);
  auto* x = DexField::get_field("LA;.x:I")->as_def();
  auto entry =
      [&](const char* field) -> const cp::StaticFieldAccessAnalysis::Result* {
    for (const auto& mie :
         cfg::InstructionIterable(a->get_clinit()->get_code()->cfg())) {
      if (opcode::is_an_sget(mie.insn->opcode()) &&
          show(mie.insn->get_field()) == field) {
        auto it = writes.find(mie.insn);
        return it == writes.end() ? nullptr : &it->second;
      }
    }
    ADD_FAILURE() << "no read of " << field;
    return nullptr;
  };
  for (const auto* field : {"LB;.first:I", "LB;.second:I"}) {
    SCOPED_TRACE(field);
    const auto* at = entry(field);
    ASSERT_NE(at, nullptr);
    ASSERT_FALSE(at->is_top());
    EXPECT_EQ(at->size(), 1);
    EXPECT_TRUE(at->contains(x));
  }
  const auto* third = entry("LB;.third:I");
  ASSERT_NE(third, nullptr);
  ASSERT_FALSE(third->is_top());
  EXPECT_EQ(third->size(), 0);
  EXPECT_EQ(entry("LA;.flag:Z"), nullptr);
  EXPECT_EQ(writes.size(), 3);
}
