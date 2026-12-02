/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <optional>

#include <gtest/gtest.h>

#include "ApiLevelChecker.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "DexStore.h"
#include "FrameworkApi.h"
#include "IRAssembler.h"
#include "InitClassesWithSideEffects.h"
#include "Inliner.h"
#include "InlinerConfig.h"
#include "MethodProfiles.h"
#include "RedexTest.h"
#include "Resolver.h"
#include "Show.h"
#include "VirtualMerging.h"

namespace {

DexClass* make_class(const std::string& name,
                     DexAccessFlags access,
                     const std::vector<DexType*>& interfaces = {}) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(type::java_lang_Object());
  creator.set_access(access);
  for (auto* interface : interfaces) {
    creator.add_interface(interface);
  }
  return creator.create();
}

// Interface I, implemented by C and D, whose only common superclass is
// Object.
class InlinerBoundaryTypesTest : public RedexTest {
 public:
  InlinerBoundaryTypesTest() { make_hierarchy("LI;", ACC_PUBLIC, ""); }

  // Interface `i` with `i_access`, and its implementations named with `prefix`.
  static void make_hierarchy(const std::string& i,
                             DexAccessFlags i_access,
                             const std::string& prefix) {
    auto* i_type =
        make_class(i, i_access | ACC_INTERFACE | ACC_ABSTRACT)->get_type();
    for (const auto* name : {"C;", "D;"}) {
      make_class("L" + prefix + name, ACC_PUBLIC, {i_type});
    }
  }
};

DexMethod* make_method(const std::string& sig, const std::string& body) {
  auto* method = assembler::method_from_string("(method (public static) \"" +
                                               sig + "\" (" + body + "))");
  method->get_code()->build_cfg();
  return method;
}

IRInstruction* find_call(const cfg::ControlFlowGraph& cfg,
                         const DexMethodRef* callee) {
  for (const auto& mie : cfg::ConstInstructionIterable(cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
        mie.insn->get_method() == callee) {
      return mie.insn;
    }
  }
  return nullptr;
}

// The code of `method` without positions.
std::string show_code(DexMethod* method) {
  auto* code = method->get_code();
  code->clear_cfg();
  for (auto it = code->begin(); it != code->end();) {
    it = it->type == MFLOW_POSITION ? code->erase_and_dispose(it)
                                    : std::next(it);
  }
  auto str = assembler::to_string(code);
  code->build_cfg();
  return str;
}

// Inlines the call to `callee` in `caller` with `inline_with_cfg`; returns
// whether it did.
bool inline_call(DexMethod* caller, DexMethod* callee) {
  auto& cfg = caller->get_code()->cfg();
  return inliner::inline_with_cfg(caller, callee, find_call(cfg, callee),
                                  /* needs_receiver_cast */ nullptr,
                                  /* needs_init_class */ nullptr,
                                  cfg.get_registers_size());
}

// Inlines the calls to `callee` in `stores` with MultiMethodInliner, checking
// against `min_sdk_api` if given; returns whether it did.
bool inline_with_mmi(DexStoresVector& stores,
                     DexMethod* callee,
                     const api::AndroidSDK* min_sdk_api = nullptr) {
  ConcurrentMethodResolverDeprecated concurrent_method_resolver;
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  ConfigFiles conf(Json::nullValue);
  UnorderedSet<DexMethod*> candidates{callee};
  MultiMethodInliner inliner(scope, init_classes_with_side_effects, stores,
                             conf, candidates,
                             std::ref(concurrent_method_resolver),
                             inliner_config, /* min_sdk */ 0, IntraDex,
                             /* true_virtual_callers */ {},
                             /* inline_for_speed */ nullptr,
                             /* analyze_and_prune_inits */ false,
                             /* configured_pure_methods */ {}, min_sdk_api);
  inliner.inline_methods();
  return inliner.get_inlined().count(callee) != 0;
}

// static void f(boolean b, T[] x, T[] y) { sink(b ? x : y); }
DexMethod* make_merging_callee(const std::string& cls, const std::string& t) {
  return make_method(cls + ".f:(Z[" + t + "[" + t + ")V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v2)
    (if-eqz v1 :join)
    (move-object v0 v3)
    (:join)
    (invoke-static (v0) "LK;.sink:([)" + t + R"()V")
    (return-void)
  )");
}

// Classes P and Q extending P, without interfaces.
void make_classes_without_interfaces() {
  auto* p = make_class("LP;", ACC_PUBLIC)->get_type();
  ClassCreator creator(DexType::make_type("LQ;"));
  creator.set_super(p);
  creator.set_access(ACC_PUBLIC);
  creator.create();
}

// The class `name` extending `super`, with the virtual method of `sig` (in
// `name`) whose code is `body`.
DexClass* make_class_with_virtual(const std::string& name,
                                  const DexType* super,
                                  const std::string& sig,
                                  const std::string& body) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(const_cast<DexType*>(super));
  creator.set_access(ACC_PUBLIC);
  auto* method = DexMethod::make_method(name + "." + sig)
                     ->make_concrete(ACC_PUBLIC,
                                     assembler::ircode_from_string(body),
                                     /* is_virtual */ true);
  method->get_code()->build_cfg();
  creator.add_method(method);
  return creator.create();
}

// Runs VirtualMerging over `classes`, for ARMv7 with the hard limit
// `armv7_max` on the size of a method unless it is 0.
VirtualMergingStats run_virtual_merging(const std::vector<DexClass*>& classes,
                                        uint64_t armv7_max = 0) {
  DexStore store("root");
  store.add_classes(classes);
  DexStoresVector stores{std::move(store)};
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(19, scope);
  inliner::InlinerConfig inliner_config;
  if (armv7_max != 0) {
    inliner_config.armv7_hard_max_instruction_size = armv7_max;
    inliner_config.set_architecture(Architecture::ARMV7);
  }
  inliner_config.populate(scope);
  ConfigFiles conf(Json::nullValue);
  VirtualMerging vm{stores, conf, inliner_config,
                    /* max_overriding_method_instructions */ 1000};
  vm.run(method_profiles::MethodProfiles{},
         VirtualMerging::Strategy::kLexicographical,
         VirtualMerging::InsertionStrategy::kJumpTo);
  return vm.get_stats();
}

// The code of the overrides of `f` below: void f(boolean b, I[] x, I[] y) {
// sink(b ? x : y); }, which VirtualMerging inlines with two argument casts.
constexpr const char* kMergingOverride = R"((
  (load-param-object v4)
  (load-param v1)
  (load-param-object v2)
  (load-param-object v3)
  (move-object v0 v2)
  (if-eqz v1 :join)
  (move-object v0 v3)
  (:join)
  (invoke-static (v0) "LK;.sink:([LI;)V")
  (return-void)
))";

} // namespace

/*
 * static void f(boolean b, I[] x, I[] y) {
 *   sink(b ? x : y);
 * }
 * static void call(boolean b, C[] cs, D[] ds) { f(b, cs, ds); }
 *
 * Inlined, the merge would see C[] and D[], which ART's verifier merges to
 * Object[], no I[]; the arguments are cast to I[] before the inlined code.
 */
TEST_F(InlinerBoundaryTypesTest, argumentMergedInCalleeIsCast) {
  auto* callee = make_merging_callee("LK;", "LI;");
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[LI;[LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller),
            assembler::to_string(assembler::ircode_from_string(R"((
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (check-cast v1 "[LI;")
    (move-result-pseudo-object v3)
    (check-cast v2 "[LI;")
    (move-result-pseudo-object v4)
    (move v6 v0)
    (move-object v7 v3)
    (move-object v8 v4)
    (move-object v5 v7)
    (if-eqz v6 :join)
    (move-object v5 v8)
    (:join)
    (invoke-static (v5) "LK;.sink:([LI;)V")
    (return-void)
  ))")
                                     .get()));
}

// Without a merge in the callee, no cast is needed.
TEST_F(InlinerBoundaryTypesTest, argumentNotMergedIsNotCast) {
  auto* callee = make_method("LK;.f:([LI;)V", R"(
    (load-param-object v0)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
  )");
  auto* caller = make_method("LCaller;.call:([LC;)V", R"(
    (load-param-object v0)
    (invoke-static (v0) "LK;.f:([LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

/*
 * static void f(boolean b, I[][] xs, I[] y) { sink(b ? xs[0] : y); }
 * static void call(boolean b, C[][] css, D[] ds) { f(b, css, ds); }
 *
 * Inlined, an element of css, a C[], would merge with ds, which ART's verifier
 * merges to Object[]; both arguments are cast, css to I[][].
 */
TEST_F(InlinerBoundaryTypesTest, argumentWhoseElementIsMergedInCalleeIsCast) {
  auto* callee = make_method("LK;.f:(Z[[LI;[LI;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (const v4 0)
    (aget-object v2 v4)
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
  )");
  auto* caller = make_method("LCaller;.call:(Z[[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[[LI;[LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  auto code = show_code(caller);
  EXPECT_NE(code.find("(check-cast v1 \"[[LI;\")"), std::string::npos) << code;
  EXPECT_NE(code.find("(check-cast v2 \"[LI;\")"), std::string::npos) << code;
}

// P has no interfaces, so a Q[], narrower than a P[], merges with another to
// an array of a class as a P[] does: it is not cast.
TEST_F(InlinerBoundaryTypesTest,
       argumentOfArrayOfClassWithoutInterfaceIsNotCast) {
  make_classes_without_interfaces();
  auto* callee = make_merging_callee("LK;", "LP;");
  auto* caller = make_method("LCaller;.call:(Z[LQ;[LQ;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[LP;[LP;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

// C implements I, so an E[], narrower than a C[], can merge to an array of
// another interface of E: the argument is cast.
TEST_F(InlinerBoundaryTypesTest, argumentOfArrayOfClassWithInterfaceIsCast) {
  ClassCreator creator(DexType::make_type("LE;"));
  creator.set_super(DexType::get_type("LC;"));
  creator.set_access(ACC_PUBLIC);
  creator.create();
  auto* callee = make_merging_callee("LK;", "LC;");
  auto* caller = make_method("LCaller;.call:(Z[LE;[LE;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[LC;[LC;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_NE(show_code(caller).find("(check-cast v1 \"[LC;\")"),
            std::string::npos)
      << show_code(caller);
}

// The caller passes its own I[] parameters, which ART's verifier types as
// exactly I[], so they merge in the callee as its parameters did: no cast.
TEST_F(InlinerBoundaryTypesTest, argumentOfDeclaredTypeIsNotCast) {
  auto* callee = make_merging_callee("LK;", "LI;");
  auto* caller = make_method("LCaller;.call:(Z[LI;[LI;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[LI;[LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

/*
 * A handler can stay in the callee's code after its throwing instructions are
 * gone, as when the call to an empty method in a try is inlined.
 */
TEST_F(InlinerBoundaryTypesTest, argumentMergedInCalleeWithDeadHandlerIsCast) {
  auto* callee = make_method("LK;.f:(Z[LI;[LI;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (.try_start a)
    (invoke-static () "LK;.empty:()V")
    (.try_end a)
    (move-object v0 v2)
    (if-eqz v1 :join)
    (move-object v0 v3)
    (:join)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
    (.catch (a))
    (move-exception v4)
    (invoke-static (v4) "LK;.consume:(Ljava/lang/Throwable;)V")
    (return-void)
  )");
  auto& callee_cfg = callee->get_code()->cfg();
  callee_cfg.remove_insn(callee_cfg.find_insn(
      find_call(callee_cfg, DexMethod::get_method("LK;.empty:()V"))));
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.f:(Z[LI;[LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  auto code = show_code(caller);
  EXPECT_NE(code.find("(check-cast v1 \"[LI;\")"), std::string::npos) << code;
  EXPECT_NE(code.find("(check-cast v2 \"[LI;\")"), std::string::npos) << code;
}

// Without a cast its caller may name, `inline_with_cfg` inlines nothing.
TEST_F(InlinerBoundaryTypesTest, castToTypeCallerCannotNameIsRefused) {
  make_hierarchy("Lp/I;", DexAccessFlags(0), "p/");
  auto* callee = make_merging_callee("Lp/K;", "Lp/I;");
  auto* caller = make_method("Lq/Caller;.call:(Z[Lp/C;[Lp/D;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "Lp/K;.f:(Z[Lp/I;[Lp/I;)V")
    (return-void)
  )");
  auto before = show_code(caller);
  EXPECT_FALSE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller), before);
}

// MultiMethodInliner makes an app class it casts to public.
TEST_F(InlinerBoundaryTypesTest, mmiMakesClassCastToPublic) {
  make_hierarchy("Lp/I;", DexAccessFlags(0), "p/");
  auto* callee = make_merging_callee("Lp/K;", "Lp/I;");
  auto* caller = make_method("Lq/Caller;.call:(Z[Lp/C;[Lp/D;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "Lp/K;.f:(Z[Lp/I;[Lp/I;)V")
    (return-void)
  )");
  auto* k = make_class("Lp/K;", ACC_PUBLIC);
  k->add_method(callee);
  auto* caller_cls = make_class("Lq/Caller;", ACC_PUBLIC);
  caller_cls->add_method(caller);
  DexStore store("root");
  store.add_classes({k, caller_cls, type_class(DexType::get_type("Lp/I;"))});
  DexStoresVector stores{std::move(store)};
  ASSERT_TRUE(inline_with_mmi(stores, callee));
  auto code = show_code(caller);
  EXPECT_NE(code.find("(check-cast v1 \"[Lp/I;\")"), std::string::npos) << code;
  EXPECT_TRUE(is_public(type_class(DexType::get_type("Lp/I;"))));
}

// MultiMethodInliner does not inline a call whose cast nothing lets the caller
// name: Redex does not know the class. The arguments are elements of an array,
// whose type ART's verifier may give narrower than the parameters'.
TEST_F(InlinerBoundaryTypesTest, mmiRefusesCastToUnknownClass) {
  auto* callee = make_merging_callee("LJ;", "LUnknown;");
  auto* caller = make_method("LCaller;.call:(Z[[LUnknown;)V", R"(
    (load-param v0)
    (load-param-object v3)
    (const v4 0)
    (aget-object v3 v4)
    (move-result-pseudo-object v1)
    (const v4 1)
    (aget-object v3 v4)
    (move-result-pseudo-object v2)
    (invoke-static (v0 v1 v2) "LJ;.f:(Z[LUnknown;[LUnknown;)V")
    (return-void)
  )");
  auto* k = make_class("LJ;", ACC_PUBLIC);
  k->add_method(callee);
  auto* caller_cls = make_class("LCaller;", ACC_PUBLIC);
  caller_cls->add_method(caller);
  DexStore store("root");
  store.add_classes({k, caller_cls});
  DexStoresVector stores{std::move(store)};
  EXPECT_FALSE(inline_with_mmi(stores, callee));
  EXPECT_NE(find_call(caller->get_code()->cfg(), callee), nullptr);
}

// Package-private interface `name` that Redex knows only as external, as of a
// library that another class loader defines.
void make_hidden_library_interface(const std::string& name) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(type::java_lang_Object());
  creator.set_access(ACC_INTERFACE | ACC_ABSTRACT);
  creator.set_external();
  creator.create();
}

/*
 * A cast to an array of a class that is not public and that the app does not
 * define could throw IllegalAccessError in a class of a package of the same
 * name: another class loader defines it, so the packages differ at runtime.
 * Neither `inline_with_cfg` nor MultiMethodInliner inlines the call.
 */
TEST_F(InlinerBoundaryTypesTest, argumentCastToHiddenLibraryClassIsRefused) {
  make_hidden_library_interface("Lp/H;");
  make_class("Lp/E;", ACC_PUBLIC, {DexType::get_type("Lp/H;")});
  auto* callee = make_merging_callee("Lp/K;", "Lp/H;");
  auto* caller = make_method("Lp/Caller;.call:(Z[Lp/E;[Lp/E;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "Lp/K;.f:(Z[Lp/H;[Lp/H;)V")
    (return-void)
  )");
  auto before = show_code(caller);
  EXPECT_FALSE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller), before);

  auto* k = make_class("Lp/K;", ACC_PUBLIC);
  k->add_method(callee);
  auto* caller_cls = make_class("Lp/Caller;", ACC_PUBLIC);
  caller_cls->add_method(caller);
  DexStore store("root");
  store.add_classes({k, caller_cls});
  DexStoresVector stores{std::move(store)};
  EXPECT_FALSE(inline_with_mmi(stores, callee));
  EXPECT_EQ(show_code(caller), before);
}

// The classes A, B1 and B2 extending A, in package `p`, each with an override
// of `f` whose code is `kMergingOverride`; B2 only `with_b2`.
std::vector<DexClass*> make_overrides(const std::string& p, bool with_b2) {
  const std::string sig = "f:(Z[LI;[LI;)V";
  auto* a = make_class_with_virtual("L" + p + "A;", type::java_lang_Object(),
                                    sig, kMergingOverride);
  std::vector<DexClass*> classes{a, make_class_with_virtual("L" + p + "B1;",
                                                            a->get_type(), sig,
                                                            kMergingOverride)};
  if (with_b2) {
    classes.push_back(make_class_with_virtual("L" + p + "B2;", a->get_type(),
                                              sig, kMergingOverride));
  }
  return classes;
}

size_t code_units(const DexClass* cls) {
  return cls->get_vmethods().at(0)->get_code()->estimate_code_units();
}

/*
 * VirtualMerging plans to merge the overrides of `f` from B1 and B2 into A,
 * under an ARMv7 limit on the size of A's method that leaves room for both and
 * the two argument casts of one, but not for those of the other. It merges
 * one.
 */
TEST_F(InlinerBoundaryTypesTest, virtualMergingPlansRoomForCasts) {
  auto classes = make_overrides("p/", /* with_b2 */ true);
  auto limit = code_units(classes[0]) + code_units(classes[1]) +
               code_units(classes[2]) + size_t{2} * 2;
  auto stats = run_virtual_merging(classes, limit);
  EXPECT_EQ(stats.removed_virtual_methods, 1u);
  EXPECT_EQ(stats.uninlinable_methods, 1u);
  EXPECT_EQ(stats.late_caller_too_large_methods, 0u);
}

/*
 * VirtualMerging merges the override of `f` from B1 into A, and then that of
 * B2, where the ARMv7 limit on the size of A's method leaves room for the code
 * of B2's override but not for its two argument casts. It keeps B2's.
 */
TEST_F(InlinerBoundaryTypesTest,
       virtualMergingSkipsOverrideWithoutRoomForCasts) {
  // The size of A's method once B1's is merged into it.
  auto alone = make_overrides("p1/", /* with_b2 */ false);
  ASSERT_EQ(run_virtual_merging(alone).removed_virtual_methods, 1u);
  auto merged_size = code_units(alone[0]);

  auto classes = make_overrides("p2/", /* with_b2 */ true);
  auto stats =
      run_virtual_merging(classes, merged_size + code_units(classes[2]));
  EXPECT_EQ(stats.removed_virtual_methods, 1u);
  EXPECT_EQ(stats.late_caller_too_large_methods, 1u);
  EXPECT_TRUE(classes[1]->get_vmethods().empty());
  EXPECT_EQ(classes[2]->get_vmethods().size(), 1u);
}

// static I[] g(C[] cs) { return cs; }
DexMethod* make_g() {
  return make_method("LK;.g:([LC;)[LI;", R"(
    (load-param-object v0)
    (return-object v0)
  )");
}

/*
 * static void call(boolean b, C[] cs, D[] ds) { sink(b ? g(cs) : ds); }
 *
 * The caller merges the I[] that g returns with D[]. Inlined, the merge would
 * see C[] and D[], which ART's verifier merges to Object[]; the result is cast
 * to I[] on its way to the merge.
 */
TEST_F(InlinerBoundaryTypesTest, resultMergedInCallerIsCast) {
  auto* callee = make_g();
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (invoke-static (v2) "LK;.g:([LC;)[LI;")
    (move-result-object v0)
    (:join)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller),
            assembler::to_string(assembler::ircode_from_string(R"((
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (move-object v5 v2)
    (move-object v4 v5)
    (check-cast v4 "[LI;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
  ))")
                                     .get()));
}

// Without a merge in the caller, the result is not cast.
TEST_F(InlinerBoundaryTypesTest, resultNotMergedIsNotCast) {
  auto* callee = make_g();
  auto* caller = make_method("LCaller;.call:([LC;)V", R"(
    (load-param-object v1)
    (invoke-static (v1) "LK;.g:([LC;)[LI;")
    (move-result-object v0)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

// P has no interfaces, so a result narrower than a P[] merges with another to
// an array of a class as a P[] does: it is not cast.
TEST_F(InlinerBoundaryTypesTest,
       resultOfArrayOfClassWithoutInterfaceIsNotCast) {
  make_classes_without_interfaces();
  auto* callee = make_method("LK;.g:([LP;)[LP;", R"(
    (load-param-object v0)
    (return-object v0)
  )");
  auto* caller = make_method("LCaller;.call:(Z[LQ;[LP;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (invoke-static (v2) "LK;.g:([LP;)[LP;")
    (move-result-object v0)
    (:join)
    (invoke-static (v0) "LK;.sink:([LP;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

// static I[] pick(boolean b, C[] cs, D[] ds) { return b ? cs : ds; }
DexMethod* make_pick() {
  return make_method("LK;.pick:(Z[LC;[LD;)[LI;", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (if-eqz v0 :else)
    (return-object v1)
    (:else)
    (return-object v2)
  )");
}

/*
 * static I[] pick(boolean b, C[] cs, D[] ds) {
 *   if (b) return cs;
 *   return ds;
 * }
 * static void call(boolean b, C[] cs, D[] ds) { sink(pick(b, cs, ds)); }
 *
 * Each return of pick checks its value against I[] on its own. Inlined, both
 * values reach the call to sink, where ART's verifier merges C[] and D[] to
 * Object[]; the result is cast to I[] where the inlined code continues.
 */
TEST_F(InlinerBoundaryTypesTest, resultOfSeveralReturnsIsCast) {
  auto* callee = make_pick();
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.pick:(Z[LC;[LD;)[LI;")
    (move-result-object v3)
    (invoke-static (v3) "LK;.sink:([LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller),
            assembler::to_string(assembler::ircode_from_string(R"((
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (move v5 v0)
    (move-object v6 v1)
    (move-object v7 v2)
    (if-eqz v5 :else)
    (move-object v4 v6)
    (:join)
    (check-cast v4 "[LI;")
    (move-result-pseudo-object v3)
    (invoke-static (v3) "LK;.sink:([LI;)V")
    (return-void)
    (:else)
    (move-object v4 v7)
    (goto :join)
  ))")
                                     .get()));
}

/*
 * For a call whose result is unused, MultiMethodInliner inlines reduced code of
 * the callee whose returns return void. Nothing is cast.
 */
TEST_F(InlinerBoundaryTypesTest, reducedCalleeReturningVoidIsNotCast) {
  auto* callee = make_pick();
  cfg::ControlFlowGraph reduced_cfg;
  callee->get_code()->cfg().deep_copy(&reduced_cfg);
  for (auto& mie : cfg::InstructionIterable(reduced_cfg)) {
    if (opcode::is_a_return(mie.insn->opcode())) {
      mie.insn->set_opcode(OPCODE_RETURN_VOID);
      mie.insn->set_srcs_size(0);
    }
  }
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.pick:(Z[LC;[LD;)[LI;")
    (return-void)
  )");
  auto& cfg = caller->get_code()->cfg();
  ASSERT_TRUE(inliner::inline_with_cfg(
      caller, callee, find_call(cfg, callee), /* needs_receiver_cast */ nullptr,
      /* needs_init_class */ nullptr, cfg.get_registers_size(), &reduced_cfg));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

// A call whose result is unused gets no result cast, even from a callee
// returning different values.
TEST_F(InlinerBoundaryTypesTest, unusedResultOfSeveralReturnsIsNotCast) {
  auto* callee = make_pick();
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "LK;.pick:(Z[LC;[LD;)[LI;")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

// A null merges with the other value returned to that value.
TEST_F(InlinerBoundaryTypesTest, resultOfReturnsOfOneValueAndNullIsNotCast) {
  auto* callee = make_method("LK;.pick:(Z[LC;)[LI;", R"(
    (load-param v0)
    (load-param-object v1)
    (if-eqz v0 :else)
    (return-object v1)
    (:else)
    (const v2 0)
    (return-object v2)
  )");
  auto* caller = make_method("LCaller;.call:(Z[LC;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (invoke-static (v0 v1) "LK;.pick:(Z[LC;)[LI;")
    (move-result-object v3)
    (invoke-static (v3) "LK;.sink:([LI;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller).find("check-cast"), std::string::npos);
}

/*
 * static void call(boolean b, String s, C[] cs, D[] ds) {
 *   Object r = s;  // one register for r
 *   I[] a;
 *   try {
 *     r = g(cs);
 *     a = r;  // r holds g's I[] here; no cast
 *     r = s;
 *     mayThrow();
 *   } catch (Throwable t) {
 *     useString((String) r);
 *     return;
 *   }
 *   sink(b ? a : ds);
 * }
 *
 * The handler of the cast of the result sees the register of r as a String,
 * as on every other way into it.
 */
TEST_F(InlinerBoundaryTypesTest, resultCastInTryLeavesDestinationToHandler) {
  auto* callee = make_g();
  auto* caller = make_method("LCaller;.call:(ZLjava/lang/String;[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v4 v1)
    (.try_start t)
    (invoke-static (v2) "LK;.g:([LC;)[LI;")
    (move-result-object v4)
    (move-object v5 v4)
    (move-object v4 v1)
    (invoke-static () "LK;.mayThrow:()V")
    (.try_end t)
    (if-eqz v0 :join)
    (move-object v5 v3)
    (:join)
    (invoke-static (v5) "LK;.sink:([LI;)V")
    (return-void)
    (.catch (t))
    (invoke-static (v4) "LK;.useString:(Ljava/lang/String;)V")
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller),
            assembler::to_string(assembler::ircode_from_string(R"((
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v4 v1)
    (move-object v7 v2)
    (move-object v6 v7)
    (.try_start t)
    (check-cast v6 "[LI;")
    (move-result-pseudo-object v4)
    (move-object v5 v4)
    (move-object v4 v1)
    (invoke-static () "LK;.mayThrow:()V")
    (if-eqz v0 :join)
    (move-object v5 v3)
    (.try_end t)
    (:join)
    (invoke-static (v5) "LK;.sink:([LI;)V")
    (return-void)
    (.catch (t))
    (invoke-static (v4) "LK;.useString:(Ljava/lang/String;)V")
    (return-void)
  ))")
                                     .get()));
}

/*
 * A handler can stay in the caller's code after its throwing instructions are
 * gone, as when the call to an empty method in a try is inlined.
 */
TEST_F(InlinerBoundaryTypesTest, resultMergedInCallerWithDeadHandlerIsCast) {
  auto* callee = make_g();
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (.try_start a)
    (invoke-static () "LK;.empty:()V")
    (.try_end a)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (invoke-static (v2) "LK;.g:([LC;)[LI;")
    (move-result-object v0)
    (:join)
    (invoke-static (v0) "LK;.sink:([LI;)V")
    (return-void)
    (.catch (a))
    (move-exception v4)
    (invoke-static (v4) "LK;.consume:(Ljava/lang/Throwable;)V")
    (return-void)
  )");
  auto& caller_cfg = caller->get_code()->cfg();
  caller_cfg.remove_insn(caller_cfg.find_insn(
      find_call(caller_cfg, DexMethod::get_method("LK;.empty:()V"))));
  ASSERT_TRUE(inline_call(caller, callee));
  auto code = show_code(caller);
  EXPECT_NE(code.find("check-cast"), std::string::npos) << code;
}

// Without a cast of the result its caller may name, `inline_with_cfg` inlines
// nothing.
TEST_F(InlinerBoundaryTypesTest, resultCastToTypeCallerCannotNameIsRefused) {
  make_hierarchy("Lp/I;", DexAccessFlags(0), "p/");
  auto* callee = make_method("Lp/K;.g:([Lp/C;)[Lp/I;", R"(
    (load-param-object v0)
    (return-object v0)
  )");
  auto* caller = make_method("Lq/Caller;.call:(Z[Lp/C;[Lp/D;)V", R"(
    (load-param v1)
    (load-param-object v2)
    (load-param-object v3)
    (move-object v0 v3)
    (if-eqz v1 :join)
    (invoke-static (v2) "Lp/K;.g:([Lp/C;)[Lp/I;")
    (move-result-object v0)
    (:join)
    (invoke-static (v0) "Lp/K;.sink:([Lp/I;)V")
    (return-void)
  )");
  auto before = show_code(caller);
  EXPECT_FALSE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller), before);
}

// As for an argument, a result cast to an array of a library class that is not
// public could throw IllegalAccessError. The call is not inlined.
TEST_F(InlinerBoundaryTypesTest, resultCastToHiddenLibraryClassIsRefused) {
  make_hidden_library_interface("Lp/H;");
  auto* callee = make_method("Lp/K;.pick:(Z[Lp/H;[Lp/H;)[Lp/H;", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (if-eqz v0 :else)
    (return-object v1)
    (:else)
    (return-object v2)
  )");
  auto* caller = make_method("Lp/Caller;.call:(Z[Lp/H;[Lp/H;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (invoke-static (v0 v1 v2) "Lp/K;.pick:(Z[Lp/H;[Lp/H;)[Lp/H;")
    (move-result-object v3)
    (invoke-static (v3) "Lp/K;.sinkObject:(Ljava/lang/Object;)V")
    (return-void)
  )");
  auto before = show_code(caller);
  EXPECT_FALSE(inline_call(caller, callee));
  EXPECT_EQ(show_code(caller), before);

  auto* k = make_class("Lp/K;", ACC_PUBLIC);
  k->add_method(callee);
  auto* caller_cls = make_class("Lp/Caller;", ACC_PUBLIC);
  caller_cls->add_method(caller);
  DexStore store("root");
  store.add_classes({k, caller_cls});
  DexStoresVector stores{std::move(store)};
  EXPECT_FALSE(inline_with_mmi(stores, callee));
  EXPECT_EQ(show_code(caller), before);
}

/*
 * The call is outside the try that the move-result of its result starts:
 *
 *   static void call(boolean b, C[] cs, D[] ds) {
 *     Object r = 7;  // one register for r
 *     r = pick(b, cs, ds);
 *     try {  // starts at the move-result of the call
 *       mayThrow();
 *     } catch (Throwable t) {
 *       r.length;  // only mayThrow reaches the handler, with r an array
 *       return;
 *     }
 *     sink(r);
 *   }
 *
 * The cast of the result of pick throws to the handlers of the call, which
 * has none, as a return of pick would; in the try, it would hand the handler
 * the 7.
 */
TEST_F(InlinerBoundaryTypesTest, resultCastThrowsToHandlersOfCall) {
  auto* callee = make_pick();
  auto* caller = make_method("LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v0)
    (load-param-object v1)
    (load-param-object v2)
    (const v3 7)
    (invoke-static (v0 v1 v2) "LK;.pick:(Z[LC;[LD;)[LI;")
    (.try_start t)
    (move-result-object v3)
    (invoke-static () "LK;.mayThrow:()V")
    (.try_end t)
    (invoke-static (v3) "LK;.sink:([LI;)V")
    (return-void)
    (.catch (t))
    (array-length v3)
    (move-result-pseudo v4)
    (return-void)
  )");
  ASSERT_TRUE(inline_call(caller, callee));
  const auto& cfg = caller->get_code()->cfg();
  std::vector<const cfg::Block*> cast_blocks;
  for (const auto* block : cfg.blocks()) {
    for (const auto& mie : InstructionIterable(block)) {
      if (mie.insn->opcode() == OPCODE_CHECK_CAST) {
        cast_blocks.push_back(block);
      }
    }
  }
  ASSERT_EQ(cast_blocks.size(), 1u);
  EXPECT_EQ(cfg.get_succ_edge_of_type(cast_blocks[0], cfg::EDGE_THROW), nullptr)
      << show_code(caller);
}

/*
 * C overrides `f` of B, which overrides that of A, where Redex does not know
 * U:
 *
 *   U[] f(U[] x, U[] y) { return x; }  // in A and B
 *   U[] f(U[] x, U[] y) { return y; }  // in C
 *
 * VirtualMerging merges C's override into B's, which then returns x or y. B's
 * merged into A's would need a cast of its result to U[], which A's may not
 * name. It keeps B's.
 */
TEST_F(InlinerBoundaryTypesTest,
       virtualMergingKeepsOverrideWhoseResultNeedsUnnameableCast) {
  const std::string sig = "f:([LU;[LU;)[LU;";
  auto returns = [](const std::string& reg) {
    return "((load-param-object v0) (load-param-object v1) "
           "(load-param-object v2) (return-object " +
           reg + "))";
  };
  auto* a = make_class_with_virtual("LA;", type::java_lang_Object(), sig,
                                    returns("v1"));
  auto* b = make_class_with_virtual("LB;", a->get_type(), sig, returns("v1"));
  auto* c = make_class_with_virtual("LC3;", b->get_type(), sig, returns("v2"));
  auto stats = run_virtual_merging({a, b, c});
  EXPECT_EQ(stats.removed_virtual_methods, 1u);
  EXPECT_EQ(stats.late_uninlinable_methods, 1u);
  EXPECT_EQ(b->get_vmethods().size(), 1u);
  EXPECT_TRUE(c->get_vmethods().empty());
}

/*
 * static I[] f(int n) {
 *   I[] r = K.is;  // an I[]
 *   if (n == 0) r = null; ... (128 times)
 *   if (n == 1) return r; ... (128 returns)
 *   return r;
 * }
 *
 * Every return is reached by the same set of definitions, one array and 128
 * nulls, so the callee returns one value. Classifying that set at each return
 * would visit its definitions once per return.
 */
TEST_F(InlinerBoundaryTypesTest, returnsSharingDefinitionsAreClassifiedOnce) {
  constexpr size_t kArms = 128;
  std::string body =
      "(load-param v5) (sget-object \"LK;.is:[LI;\") "
      "(move-result-pseudo-object v0)";
  for (size_t i = 0; i < kArms; ++i) {
    body += " (if-eqz v5 :n" + std::to_string(i) + ") (const v0 0) (:n" +
            std::to_string(i) + ")";
  }
  for (size_t i = 0; i < kArms; ++i) {
    body += " (const v6 " + std::to_string(i) + ") (if-ne v5 v6 :r" +
            std::to_string(i) + ") (return-object v0) (:r" + std::to_string(i) +
            ")";
  }
  body += " (return-object v0)";
  auto* callee = make_method("LK;.f:(I)[LI;", body);
  size_t steps = 0;
  auto casts =
      inliner::get_callee_casts(callee, callee->get_code()->cfg(), &steps);
  EXPECT_EQ(casts.result, nullptr);
  EXPECT_LE(steps, 4 * kArms);
}

/*
 * W is a public framework interface the compile SDK has, but not every device
 * the app runs on:
 *
 *   static W[] pick(boolean b, W[] x, W[] y) { if (b) return x; return y; }
 *   static Object run(boolean b) { return pick(b, null, null); }
 *
 * Inlining `pick` would cast its result to W[], and a cast resolves its type
 * even for null, so it would throw on such a device where `run` returned
 * null. Inlining checks that the device has W at the app's minimum SDK.
 */
class InlinerFrameworkCastTest : public InlinerBoundaryTypesTest {
 public:
  InlinerFrameworkCastTest() {
    ClassCreator creator(DexType::make_type(kW));
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_external();
    creator.create();
    const std::string arr = std::string("[") + kW;
    const std::string sig = "LK;.pick:(Z" + arr + arr + ")" + arr;
    m_callee = make_method(sig, R"(
      (load-param v0)
      (load-param-object v1)
      (load-param-object v2)
      (if-eqz v0 :other)
      (return-object v1)
      (:other)
      (return-object v2)
    )");
    m_caller = make_method("LCaller;.run:(Z)Ljava/lang/Object;",
                           "(load-param v0) (const v1 0) "
                           "(invoke-static (v0 v1 v1) \"" +
                               sig +
                               "\") (move-result-object v2) "
                               "(return-object v2)");
  }

  // Inlines `pick` into `run` with MultiMethodInliner, checking against a
  // minimum SDK that has `min_sdk_classes`, or against none.
  bool inline_with_min_sdk(const std::optional<std::string>& min_sdk_classes) {
    auto* k = make_class("LK;", ACC_PUBLIC);
    k->add_method(m_callee);
    auto* caller_cls = make_class("LCaller;", ACC_PUBLIC);
    caller_cls->add_method(m_caller);
    DexStore store("root");
    store.add_classes({k, caller_cls});
    DexStoresVector stores{std::move(store)};
    if (!min_sdk_classes) {
      return inline_with_mmi(stores, m_callee);
    }
    auto api = api::AndroidSDK::from_string(*min_sdk_classes);
    return inline_with_mmi(stores, m_callee, &api);
  }

  static constexpr const char* kW = "Landroid/view/WindowInsetsController;";
  DexMethod* m_callee;
  DexMethod* m_caller;
};

// Nothing shows that the device has W, so `pick` is not inlined.
TEST_F(InlinerFrameworkCastTest, resultCastToTypeMissingOnDeviceIsRefused) {
  const auto before = show_code(m_caller);
  EXPECT_FALSE(inline_call(m_caller, m_callee));
  EXPECT_EQ(show_code(m_caller), before);
}

// Without a minimum SDK, nothing shows that the device has W, so `pick` is
// not inlined.
TEST_F(InlinerFrameworkCastTest, mmiWithoutMinSdkRefusesResultCast) {
  EXPECT_FALSE(inline_with_min_sdk(std::nullopt));
  EXPECT_NE(find_call(m_caller->get_code()->cfg(), m_callee), nullptr);
}

// The minimum SDK lacks W, so `pick` is not inlined.
TEST_F(InlinerFrameworkCastTest, mmiRefusesResultCastToTypeMissingAtMinSdk) {
  EXPECT_FALSE(
      inline_with_min_sdk("Ljava/lang/Object; 1 Ljava/lang/Object; 0 0"));
  EXPECT_NE(find_call(m_caller->get_code()->cfg(), m_callee), nullptr);
}

// The minimum SDK has W, so `pick` is inlined with the cast.
TEST_F(InlinerFrameworkCastTest, mmiCastsResultToTypeOfMinSdk) {
  EXPECT_TRUE(inline_with_min_sdk(
      "Ljava/lang/Object; 1 Ljava/lang/Object; 0 0\n"
      "Landroid/view/WindowInsetsController; 1537 Ljava/lang/Object; 0 0"));
  EXPECT_NE(show_code(m_caller).find(
                "check-cast v3 \"[Landroid/view/WindowInsetsController;\""),
            std::string::npos)
      << show_code(m_caller);
}
