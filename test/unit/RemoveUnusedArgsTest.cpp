/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InitClassesWithSideEffects.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RemoveUnusedArgs.h"
#include "ScopeHelper.h"
#include "TypeUtil.h"

struct RemoveUnusedArgsTest : public RedexTest {
  remove_unused_args::RemoveArgs* m_remove_args;
  std::vector<std::string> m_blocklist;
  UnorderedSet<DexMethodRef*> m_pure_methods;

  RemoveUnusedArgsTest() {
    Scope dummy_scope;
    init_classes::InitClassesWithSideEffects
        dummy_init_classes_with_side_effects(
            dummy_scope, /* create_init_class_insns */ false);
    auto* obj_t = type::java_lang_Object();
    auto* dummy_t = DexType::make_type("LA;");
    auto* dummy_cls = create_internal_class(dummy_t, obj_t, {});
    dummy_scope.push_back(dummy_cls);
    m_remove_args = new remove_unused_args::RemoveArgs(
        dummy_scope, dummy_init_classes_with_side_effects, m_blocklist,
        m_pure_methods);
  }

  ~RemoveUnusedArgsTest() {}
};

void calculate_exit_block(DexMethod* method) {
  auto* code = method->get_code();
  if (code != nullptr) {
    auto& cfg = code->cfg();
    cfg.calculate_exit_block();
  }
}

std::vector<uint16_t> vector_from_map(
    const std::map<uint16_t, cfg::InstructionIterator>& map) {
  std::vector<uint16_t> vec;
  vec.reserve(map.size());
  for (const auto& pair : map) {
    vec.emplace_back(pair.first);
  }
  return vec;
}

// Checks argument liveness on a method with no arguments
TEST_F(RemoveUnusedArgsTest, noArgs) {
  // no args alive
  auto* method = assembler::method_from_string(R"(
    (method (static) "LFoo;.baz:()V"
      (
        (const v0 0)
        (mul-int v0 v0 v0)
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);

  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

// Checks liveness on methods with a single used argument
TEST_F(RemoveUnusedArgsTest, simpleUsedArg) {
  // only v_1 alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(D)V"
      (
        (load-param v1)
        (add-int v0 v1 v1)
        (return-wide v1)
      )
    )
  )");
  method->get_code()->build_cfg();
  calculate_exit_block(method);
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

// Checks liveness on methods with a single used WIDE argument
TEST_F(RemoveUnusedArgsTest, simpleUsedArgWide) {
  // only 0_v alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(D)V"
      (
        (load-param-wide v0)
        (return-wide v0)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

// Checks liveness on methods with multiple args, not wide
TEST_F(RemoveUnusedArgsTest, simpleUsedArgs) {
  // only 3_v, 5_v alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(III)V"
      (
        (load-param v3)
        (load-param v4)
        (load-param v5)
        (add-int v1 v3 v5)
        (add-int v3 v3 v5)
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre(2));
}

// Checks liveness on methods with multiple wide args
TEST_F(RemoveUnusedArgsTest, simpleUsedArgsWide) {
  // only 3_v, 5_v alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(DDD)V"
      (
        (load-param-wide v3)
        (load-param-wide v5)
        (load-param-wide v7)
        (invoke-static (v3 v5) "Lfoo;.baz:(DD)V")
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre(3));
}

// Checks liveness on methods with multiple blocks, only default sized args
TEST_F(RemoveUnusedArgsTest, multipleBlocksRegularArgs) {
  // all regs 2_v, 3_v, 4_v alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(III)V"
      (
        (load-param v2)
        (load-param v3)
        (load-param v4)
        (if-eqz v0 :left)
        (goto :right)

        (:left)
        (add-int v3 v2 v4) ; kills v3, marks v2 and v4 live
        (goto :middle)

        (:right)
        (add-int v3 v3 v3) : marks v3 live

        (:middle)
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

// Checks liveness on methods with multiple blocks, only wide sized args
TEST_F(RemoveUnusedArgsTest, multipleBlocksWideArgs) {
  // all regs 2_v, 4_v, 6_v alive
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(DDD)V"
      (
        (load-param-wide v2)
        (load-param-wide v4)
        (load-param-wide v6)
        (if-eqz v0 :left)
        (goto :right)

        (:left)
        (add-double v6 v2 v4) ; kills v6, marks v2 and v4 live
        (goto :middle)

        (:right)
        (add-double v6 v6 v6) : marks v6 live

        (:middle)
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

// Checks liveness on methods with multiple blocks, mixed size args
TEST_F(RemoveUnusedArgsTest, multipleBlocksMixedArgs) {
  // regs 2_v, 4_v, 5_v, 7_v
  auto* method = assembler::method_from_string(R"(
    (method (private) "LFoo;.baz:(DIDI)V"
      (
        (load-param-wide v2)
        (load-param v4)
        (load-param-wide v5)
        (load-param v7)
        (if-eqz v4 :left) ; marks v4 live
        (goto :right)

        (:left)
        (add-double v5 v2 v2) ; kills v5, marks v2 live
        (goto :middle)

        (:right)
        (add-double v5 v0 v5) ; marks v5 live
        (invoke-static (v7) "Lfoo;.baz:(D)V") ; marks v7 live

        (:middle)
        (return-void)
      )
    )
  )");

  method->get_code()->build_cfg();
  calculate_exit_block(method);
  std::vector<cfg::InstructionIterator> dead_insns;
  auto dead_args = vector_from_map(
      remove_unused_args::compute_dead_insns(method, *(method->get_code())));
  EXPECT_THAT(dead_args, ::testing::ElementsAre());
}

namespace {

DexClass* make_class(const char* name,
                     DexType* super,
                     const std::vector<const char*>& methods) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(super);
  for (const auto* method : methods) {
    creator.add_method(assembler::method_from_string(method));
  }
  return creator.create();
}

void run_remove_unused_args(const std::vector<DexClass*>& classes) {
  remove_unused_args::RemoveUnusedArgsPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  DexStore store("classes");
  store.add_classes(classes);
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  manager.run_passes(stores, config);
}

// The only invoke in the code of `method`, which `run_passes` left linear.
IRInstruction* only_invoke(const DexMethod* method) {
  IRInstruction* invoke = nullptr;
  for (const auto& mie : InstructionIterable(*method->get_code())) {
    if (opcode::is_a_method_invoke(mie.insn->opcode())) {
      EXPECT_EQ(invoke, nullptr);
      invoke = mie.insn;
    }
  }
  return invoke;
}

} // namespace

// class B { static int f(int code, String unused) { return code; } }
// class Caller { static int use() { return B.f(1, "x"); } }
// `Caller.use` is no_optimizations, so its code stays as it is, and the
// `Caller` that runs may not be the one in the input (the no_optimizations
// blocklist covers it): it still calls `B.f(int, String)`.
TEST_F(RemoveUnusedArgsTest, calleeOfNoOptimizationsCodeKeepsPrototype) {
  auto* b = make_class("LB;", type::java_lang_Object(), {R"(
    (method (public static) "LB;.f:(ILjava/lang/String;)I"
     (
      (load-param v0)
      (load-param-object v1)
      (return v0)
     )
    )
  )"});
  auto* caller = make_class("LCaller;", type::java_lang_Object(), {R"(
    (method (public static) "LCaller;.use:()I"
     (
      (const v0 1)
      (const-string "x")
      (move-result-pseudo-object v1)
      (invoke-static (v0 v1) "LB;.f:(ILjava/lang/String;)I")
      (move-result v0)
      (return v0)
     )
    )
  )"});
  auto* use = DexMethod::get_method("LCaller;.use:()I")->as_def();
  use->rstate.set_no_optimizations();

  run_remove_unused_args({caller, b});

  auto* f = DexMethod::get_method("LB;.f:(ILjava/lang/String;)I");
  ASSERT_NE(f, nullptr);
  EXPECT_NE(f->as_def(), nullptr);
  auto* invoke = only_invoke(use);
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->get_method(), f);
  EXPECT_EQ(invoke->srcs_size(), 2);
}

// class Base { void run(int unused) {} }
// class Sub extends Base { @Override void run(int unused) {} }
// class User { static void use(Sub s) { s.run(0); } }
// `User.use` is no_optimizations and calls `Sub.run(int)`, which overrides
// `Base.run(int)`, so both keep their prototype.
TEST_F(RemoveUnusedArgsTest,
       overriddenCalleeOfNoOptimizationsCodeKeepsPrototype) {
  auto* base = make_class("LBase;", type::java_lang_Object(), {R"(
    (method (public) "LBase;.run:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (return-void)
     )
    )
  )"});
  auto* sub = make_class("LSub;", base->get_type(), {R"(
    (method (public) "LSub;.run:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (return-void)
     )
    )
  )"});
  auto* user = make_class("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:(LSub;)V"
     (
      (load-param-object v0)
      (const v1 0)
      (invoke-virtual (v0 v1) "LSub;.run:(I)V")
      (return-void)
     )
    )
  )"});
  auto* use = DexMethod::get_method("LUser;.use:(LSub;)V")->as_def();
  use->rstate.set_no_optimizations();

  run_remove_unused_args({base, sub, user});

  for (const auto* name : {"LBase;.run:(I)V", "LSub;.run:(I)V"}) {
    auto* run = DexMethod::get_method(name);
    ASSERT_NE(run, nullptr) << name;
    EXPECT_NE(run->as_def(), nullptr) << name;
  }
  auto* invoke = only_invoke(use);
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->get_method(), DexMethod::get_method("LSub;.run:(I)V"));
  EXPECT_EQ(invoke->srcs_size(), 2);
}
