/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <sstream>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InitClassesWithSideEffects.h"
#include "PassManager.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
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

} // namespace

// The method handle (tool-generated here) names `compute` with its unused
// parameter, and `invokeExact` passes an int to it, so `compute` must keep its
// prototype.
TEST_F(RemoveUnusedArgsTest, staticMethodNamedByMethodHandleKeepsPrototype) {
  auto* foo = make_class("LFoo;", type::java_lang_Object(),
                         {R"(
    (method (public static) "LFoo;.compute:(I)I"
     (
      (load-param v0)
      (const v1 1)
      (return v1)
     )
    )
  )",
                          R"(
    (method (public static) "LFoo;.use:()I"
     (
      (const v0 0)
      (invoke-static (v0) "LFoo;.compute:(I)I")
      (const-method-handle invoke-static "LFoo;.compute:(I)I")
      (move-result-pseudo-object v1)
      (invoke-polymorphic (v1 v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(I)I")
      (move-result v0)
      (return v0)
     )
    )
  )"});

  run_remove_unused_args({foo});

  auto* compute = DexMethod::get_method("LFoo;.compute:(I)I");
  ASSERT_NE(compute, nullptr);
  ASSERT_NE(compute->as_def(), nullptr);
}

// The method handle names `run` by the subclass `LSub;`, where it resolves to
// `LBase;.run`, so the virtual scope of `LBase;.run` must keep its prototype.
TEST_F(RemoveUnusedArgsTest, virtualMethodNamedByMethodHandleKeepsPrototype) {
  auto* base = make_class("LBase;", type::java_lang_Object(), {R"(
    (method (public) "LBase;.run:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (return-void)
     )
    )
  )"});
  auto* sub = make_class("LSub;", base->get_type(), {});
  auto* user = make_class("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:(LSub;)V"
     (
      (load-param-object v0)
      (const v1 0)
      (invoke-virtual (v0 v1) "LBase;.run:(I)V")
      (const-method-handle invoke-instance "LSub;.run:(I)V")
      (move-result-pseudo-object v2)
      (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LSub;I)V")
      (return-void)
     )
    )
  )"});

  run_remove_unused_args({base, sub, user});

  auto* run = DexMethod::get_method("LBase;.run:(I)V");
  ASSERT_NE(run, nullptr);
  ASSERT_NE(run->as_def(), nullptr);
}

// class Base extends Missing {}  // Missing is not in the input
// class Sub extends Base { void run(int unused) {} }
// The method handle (tool-generated here) of `Base.run` resolves to no
// method, so calling it may run `Sub.run`, which must keep its prototype.
TEST_F(RemoveUnusedArgsTest,
       possibleTargetOfUnresolvedMethodHandleKeepsPrototype) {
  auto* base = make_class("LBase;", DexType::make_type("LMissing;"), {});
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
      (const-method-handle invoke-instance "LBase;.run:(I)V")
      (move-result-pseudo-object v2)
      (return-void)
     )
    )
  )"});

  run_remove_unused_args({base, sub, user});

  auto* run = DexMethod::get_method("LSub;.run:(I)V");
  ASSERT_NE(run, nullptr);
  ASSERT_NE(run->as_def(), nullptr);
}

// interface I { int m(); }
// abstract class C implements I {}
// class D extends C { public int m() { return 1; } }
// int use(C c) { return c.m(); }
// The result of D.m() is used through C.m(), which resolves only to I.m().
TEST_F(RemoveUnusedArgsTest, resultUsedThroughInterfaceMethodStays) {
  create_object_class();
  auto* obj_t = type::java_lang_Object();
  auto* i_t = DexType::make_type("LI;");
  auto* c_t = DexType::make_type("LC;");
  auto* d_t = DexType::make_type("LD;");
  auto* i_cls = create_internal_class(
      i_t, obj_t, {}, ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_cls->add_method(DexMethod::make_method("LI;.m:()I")
                        ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                        /* is_virtual */ true));
  auto* c_cls =
      create_internal_class(c_t, obj_t, {i_t}, ACC_PUBLIC | ACC_ABSTRACT);
  auto* d_cls = create_internal_class(d_t, c_t, {});
  auto* d_m = assembler::method_from_string(R"(
    (method (public) "LD;.m:()I"
      (
        (load-param-object v0)
        (const v1 1)
        (return v1)
      )
    )
  )");
  d_cls->add_method(d_m);
  auto* use = assembler::method_from_string(R"(
    (method (public static) "LD;.use:(LC;)I"
      (
        (load-param-object v0)
        (invoke-virtual (v0) "LC;.m:()I")
        (move-result v1)
        (return v1)
      )
    )
  )");
  d_cls->add_method(use);
  Scope scope{i_cls, c_cls, d_cls};
  for (auto* m : {d_m, use}) {
    m->get_code()->build_cfg();
  }

  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  remove_unused_args::RemoveArgs remove_args(
      scope, init_classes_with_side_effects, m_blocklist, m_pure_methods);
  ConfigFiles conf(Json::nullValue);
  remove_args.run(conf);

  EXPECT_EQ(d_m->get_proto()->get_rtype(), type::_int());
}

namespace {

// interface I { <decl> }
// abstract class D extends Missing implements I {} // Missing is not in the
//                                                  // input
// class E extends D { <impl> }
// `Missing` could declare the method, so a call of it on a `D` has an unknown
// target, yet it runs `E`'s method for an `E`. The call names `D`'s
// reference, which the pass cannot rewrite, so the methods the call may run
// keep their prototypes.
std::vector<DexClass*> make_unknown_target_classes(const char* intf_method,
                                                   const char* impl,
                                                   const char* user) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  i_creator.add_method(DexMethod::make_method(intf_method)
                           ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                           /* is_virtual */ true));
  auto* i = i_creator.create();
  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LMissing;"));
  d_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  d_creator.add_interface(i->get_type());
  auto* d = d_creator.create();
  auto* e = make_class("LE;", d->get_type(), {impl});
  auto* u = make_class("LUser;", type::java_lang_Object(), {user});
  return {i, d, e, u};
}

} // namespace

TEST_F(RemoveUnusedArgsTest, unknownTargetCallKeepsArgumentsOfPossibleTarget) {
  run_remove_unused_args(make_unknown_target_classes("LI;.m:(I)V", R"(
    (method (public) "LE;.m:(I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (return-void)
     )
    )
  )",
                                                     R"(
    (method (public static) "LUser;.use:(LD;)V"
     (
      (load-param-object v0)
      (const v1 0)
      (invoke-virtual (v0 v1) "LD;.m:(I)V")
      (return-void)
     )
    )
  )"));

  auto* m = DexMethod::get_method("LE;.m:(I)V");
  ASSERT_NE(m, nullptr);
  EXPECT_NE(m->as_def(), nullptr);
}

TEST_F(RemoveUnusedArgsTest, unknownTargetCallKeepsResultOfPossibleTarget) {
  run_remove_unused_args(make_unknown_target_classes("LI;.get:()I", R"(
    (method (public) "LE;.get:()I"
     (
      (load-param-object v0)
      (const v1 1)
      (return v1)
     )
    )
  )",
                                                     R"(
    (method (public static) "LUser;.use:(LD;)I"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LD;.get:()I")
      (move-result v1)
      (return v1)
     )
    )
  )"));

  auto* get = DexMethod::get_method("LE;.get:()I");
  ASSERT_NE(get, nullptr);
  EXPECT_NE(get->as_def(), nullptr);
}

// @interface Tag { boolean isCxxModule(); }
// static void use(Tag tag) { tag.isCxxModule(); }
// The runtime creates the instances of `Tag` and answers only the element names
// that the dex annotation data holds, so `Tag.isCxxModule()` keeps its name and
// its result, though no call uses the result.
TEST_F(RemoveUnusedArgsTest, unusedResultOfAnnotationMethodStays) {
  ClassCreator tag_creator(DexType::make_type("LTag;"));
  tag_creator.set_super(type::java_lang_Object());
  tag_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT |
                         ACC_ANNOTATION);
  tag_creator.add_method(DexMethod::make_method("LTag;.isCxxModule:()Z")
                             ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                             /* is_virtual */ true));
  auto* tag = tag_creator.create();
  auto* user = make_class("LUser;", type::java_lang_Object(), {R"(
    (method (public static) "LUser;.use:(LTag;)V"
     (
      (load-param-object v0)
      (invoke-interface (v0) "LTag;.isCxxModule:()Z")
      (return-void)
     )
    )
  )"});

  run_remove_unused_args({tag, user});

  auto* is_cxx_module = DexMethod::get_method("LTag;.isCxxModule:()Z");
  ASSERT_NE(is_cxx_module, nullptr);
  EXPECT_NE(is_cxx_module->as_def(), nullptr);
}

// `-keep,allowobfuscation` lets `Kept.handle` be renamed but keeps it, so
// reflection may still find it without its name, by its parameter types (for
// example `getDeclaredMethods()` filtered on `getParameterTypes()`), and call
// it with an argument. Its prototype must stay. `Free.handle` is the same
// method without a keep rule, so it loses its unused parameter.
TEST_F(RemoveUnusedArgsTest, keptObfuscatableMethodKeepsPrototype) {
  auto make_handler_class = [](const std::string& name) {
    const auto handle = "(method (public static) \"" + name + R"(.handle:(I)I"
     (
      (load-param v0)
      (const v1 1)
      (return v1)
     )
    ))";
    const auto use = "(method (public static) \"" + name + R"(.use:()I"
     (
      (const v0 0)
      (invoke-static (v0) ")" +
                     name + R"(.handle:(I)I")
      (move-result v0)
      (return v0)
     )
    ))";
    return make_class(name.c_str(), type::java_lang_Object(),
                      {handle.c_str(), use.c_str()});
  };
  auto* unkept = make_handler_class("LFree;");
  auto* kept = make_handler_class("LKept;");
  Scope scope{unkept, kept};
  const ProguardMap pg_map;
  apply_deobfuscated_names({scope}, pg_map);

  keep_rules::ProguardConfiguration pg_config;
  std::istringstream rules(
      "-keep,allowobfuscation class Kept { int handle(int); }");
  keep_rules::proguard_parser::parse(rules, &pg_config);
  ASSERT_TRUE(pg_config.ok);
  keep_rules::process_proguard_rules(pg_map, scope, /* external */ {},
                                     pg_config,
                                     /* keep_all_annotation_classes */ false);
  auto* kept_handle = DexMethod::get_method("LKept;.handle:(I)I")->as_def();
  ASSERT_TRUE(root(kept_handle));
  ASSERT_TRUE(can_rename(kept_handle));

  run_remove_unused_args(scope);

  auto* free_handle = DexMethod::get_method("LFree;.handle:(I)I");
  EXPECT_TRUE(free_handle == nullptr || free_handle->as_def() == nullptr);
  auto* kept_handle_after = DexMethod::get_method("LKept;.handle:(I)I");
  ASSERT_NE(kept_handle_after, nullptr);
  EXPECT_NE(kept_handle_after->as_def(), nullptr);
}

namespace {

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
