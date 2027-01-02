/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <memory>
#include <string>

#include <json/value.h>

#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IRList.h"
#include "IROpcode.h"
#include "RedexTest.h"
#include "ScopedCFG.h"

#include "DexUtil.h"
#include "GlobalTypeAnalysisPass.h"
#include "RemoveUnreachable.h"
#include "Show.h"
#include "TypeAnalysisAwareRemoveUnreachable.h"

namespace {

DexMethod* make_method(std::string_view descriptor,
                       DexAccessFlags access,
                       std::string_view code) {
  bool is_virtual = (access & (ACC_STATIC | ACC_CONSTRUCTOR)) == 0;
  return DexMethod::make_method(descriptor)
      ->make_concrete(access, assembler::ircode_from_string(std::string(code)),
                      is_virtual);
}

DexMethod* make_init(std::string_view cls, std::string_view super) {
  return make_method(std::string(cls) + ".<init>:()V",
                     ACC_PUBLIC | ACC_CONSTRUCTOR,
                     "((load-param-object v0) (invoke-direct (v0) \"" +
                         std::string(super) + ".<init>:()V\") (return-void))");
}

void add_class(DexStoresVector& stores,
               std::string_view name,
               std::string_view super,
               const std::vector<std::string_view>& interfaces,
               DexAccessFlags access,
               const std::vector<DexMethod*>& methods) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(DexType::make_type(super));
  creator.set_access(access);
  for (auto interface : interfaces) {
    creator.add_interface(DexType::make_type(interface));
  }
  for (auto* method : methods) {
    creator.add_method(method);
  }
  stores[0].get_dexen()[0].push_back(creator.create());
}

// LibBase, which declares m(), has no definition, so `d.m()` has an unknown
// target; the override in E may run.
//   class D extends LibBase {}
//   class E extends D { public void m() {} }
//   class Test { public static void test(D d) { new E(); d.m(); } }
void add_unknown_virtual_target_classes(DexStoresVector& stores) {
  add_class(stores, "LDU1;", "LLibBaseU1;", {}, ACC_PUBLIC,
            {make_init("LDU1;", "LLibBaseU1;")});
  add_class(stores, "LEU1;", "LDU1;", {}, ACC_PUBLIC,
            {make_init("LEU1;", "LDU1;"),
             make_method("LEU1;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LTestU1;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU1;.test:(LDU1;)V", ACC_PUBLIC | ACC_STATIC, R"(
              ((load-param-object v0)
               (new-instance "LEU1;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LEU1;.<init>:()V")
               (invoke-virtual (v0) "LDU1;.m:()V")
               (return-void))
            )")});
}

// LibIntf has no definition, so `i.m()` has an unknown target; the
// implementation in Impl may run.
//   interface I extends LibIntf {}
//   class Impl implements I { public void m() {} }
//   class Test { public static void test(I i) { new Impl(); i.m(); } }
void add_unknown_interface_target_classes(DexStoresVector& stores) {
  add_class(stores, "LIU2;", "Ljava/lang/Object;", {"LLibIntfU2;"},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT, {});
  add_class(stores, "LImplU2;", "Ljava/lang/Object;", {"LIU2;"}, ACC_PUBLIC,
            {make_init("LImplU2;", "Ljava/lang/Object;"),
             make_method("LImplU2;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LTestU2;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU2;.test:(LIU2;)V", ACC_PUBLIC | ACC_STATIC, R"(
              ((load-param-object v0)
               (new-instance "LImplU2;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LImplU2;.<init>:()V")
               (invoke-interface (v0) "LIU2;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition, so `super.m()` has an unknown target; the default
// method in KD may run.
//   interface KD { default void m() {} }
//   class B extends LibBase implements KD {}
//   class C extends B { public void m() { super.m(); } }
//   class Test { public static void test() { new C().m(); } }
void add_unknown_super_target_classes(DexStoresVector& stores) {
  add_class(stores, "LKDU3;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LKDU3;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LBU3;", "LLibBaseU3;", {"LKDU3;"}, ACC_PUBLIC,
            {make_init("LBU3;", "LLibBaseU3;")});
  add_class(
      stores, "LCU3;", "LBU3;", {}, ACC_PUBLIC,
      {make_init("LCU3;", "LBU3;"), make_method("LCU3;.m:()V", ACC_PUBLIC, R"(
               ((load-param-object v0)
                (invoke-super (v0) "LBU3;.m:()V")
                (return-void))
             )")});
  add_class(stores, "LTestU3;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU3;.test:()V", ACC_PUBLIC | ACC_STATIC, R"(
              ((new-instance "LCU3;")
               (move-result-pseudo-object v0)
               (invoke-direct (v0) "LCU3;.<init>:()V")
               (invoke-virtual (v0) "LCU3;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition, so `super.m()` has an unknown target: a method
// LibBase may declare runs, or else K2's default method. K1's default method,
// which K2 overrides, is a possible target too.
//   interface K1 { default void m() {} }
//   interface K2 extends K1 { default void m() {} }
//   class A extends LibBase implements K1 {}
//   class B extends A implements K2 {}
//   class C extends B { public void m() { super.m(); } }
//   class Test { public static void test() { new C().m(); } }
void add_unknown_super_targets_classes(DexStoresVector& stores) {
  add_class(stores, "LK1U5;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LK1U5;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LK2U5;", "Ljava/lang/Object;", {"LK1U5;"},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LK2U5;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LAU5;", "LLibBaseU5;", {"LK1U5;"}, ACC_PUBLIC,
            {make_init("LAU5;", "LLibBaseU5;")});
  add_class(stores, "LBU5;", "LAU5;", {"LK2U5;"}, ACC_PUBLIC,
            {make_init("LBU5;", "LAU5;")});
  add_class(
      stores, "LCU5;", "LBU5;", {}, ACC_PUBLIC,
      {make_init("LCU5;", "LBU5;"), make_method("LCU5;.m:()V", ACC_PUBLIC, R"(
               ((load-param-object v0)
                (invoke-super (v0) "LBU5;.m:()V")
                (return-void))
             )")});
  add_class(stores, "LTestU5;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU5;.test:()V", ACC_PUBLIC | ACC_STATIC, R"(
              ((new-instance "LCU5;")
               (move-result-pseudo-object v0)
               (invoke-direct (v0) "LCU5;.<init>:()V")
               (invoke-virtual (v0) "LCU5;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition, so `d.m()` has an unknown target, but its
// possible receivers are D and its subclasses only: F is never instantiated,
// and O is no subclass of D.
//   class D extends LibBase {}
//   class E extends D { public void m() {} }
//   class F extends D { public void m() {} }
//   class O { public void m() {} }
//   class Test {
//     public static void test(D d) { new E(); new O(); d.m(); }
//   }
void add_unknown_virtual_target_receivers_classes(DexStoresVector& stores) {
  add_class(stores, "LDU6;", "LLibBaseU6;", {}, ACC_PUBLIC,
            {make_init("LDU6;", "LLibBaseU6;")});
  add_class(stores, "LEU6;", "LDU6;", {}, ACC_PUBLIC,
            {make_init("LEU6;", "LDU6;"),
             make_method("LEU6;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LFU6;", "LDU6;", {}, ACC_PUBLIC,
            {make_init("LFU6;", "LDU6;"),
             make_method("LFU6;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LOU6;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_init("LOU6;", "Ljava/lang/Object;"),
             make_method("LOU6;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LTestU6;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU6;.test:(LDU6;)V", ACC_PUBLIC | ACC_STATIC, R"(
              ((load-param-object v0)
               (new-instance "LEU6;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LEU6;.<init>:()V")
               (new-instance "LOU6;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LOU6;.<init>:()V")
               (invoke-virtual (v0) "LDU6;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition and may declare m(), which may return, so the code
// after `super.m()` stays although KD.m(), the only target in the program,
// never returns.
//   interface KD { default void m() { throw null; } }
//   class B extends LibBase implements KD {}
//   class C extends B { public void m() { super.m(); Test.after(); } }
//   class Test {
//     public static void test() { new C().m(); }
//     public static void after() {}
//   }
void add_unknown_super_target_may_return_classes(DexStoresVector& stores) {
  add_class(stores, "LKDU7;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LKDU7;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (const v1 0) (throw v1))")});
  add_class(stores, "LBU7;", "LLibBaseU7;", {"LKDU7;"}, ACC_PUBLIC,
            {make_init("LBU7;", "LLibBaseU7;")});
  add_class(
      stores, "LCU7;", "LBU7;", {}, ACC_PUBLIC,
      {make_init("LCU7;", "LBU7;"), make_method("LCU7;.m:()V", ACC_PUBLIC, R"(
               ((load-param-object v0)
                (invoke-super (v0) "LBU7;.m:()V")
                (invoke-static () "LTestU7;.after:()V")
                (return-void))
             )")});
  add_class(stores, "LTestU7;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU7;.test:()V", ACC_PUBLIC | ACC_STATIC, R"(
              ((new-instance "LCU7;")
               (move-result-pseudo-object v0)
               (invoke-direct (v0) "LCU7;.<init>:()V")
               (invoke-virtual (v0) "LCU7;.m:()V")
               (return-void))
            )"),
             make_method("LTestU7;.after:()V", ACC_PUBLIC | ACC_STATIC,
                         "((return-void))")});
}

// LibBase has no definition and may declare an m() that returns, so the code
// after `d.m()` stays although E.m(), the only target in the program, never
// returns.
//   class D extends LibBase {}
//   class E extends D { public void m() { throw null; } }
//   class Test {
//     public static void test(D d) { new E(); d.m(); Test.after(); }
//     public static void after() {}
//   }
void add_unknown_virtual_target_may_return_classes(DexStoresVector& stores) {
  add_class(stores, "LDU8;", "LLibBaseU8;", {}, ACC_PUBLIC,
            {make_init("LDU8;", "LLibBaseU8;")});
  add_class(stores, "LEU8;", "LDU8;", {}, ACC_PUBLIC,
            {make_init("LEU8;", "LDU8;"),
             make_method("LEU8;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (const v1 0) (throw v1))")});
  add_class(stores, "LTestU8;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU8;.test:(LDU8;)V", ACC_PUBLIC | ACC_STATIC, R"(
              ((load-param-object v0)
               (new-instance "LEU8;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LEU8;.<init>:()V")
               (invoke-virtual (v0) "LDU8;.m:()V")
               (invoke-static () "LTestU8;.after:()V")
               (return-void))
            )"),
             make_method("LTestU8;.after:()V", ACC_PUBLIC | ACC_STATIC,
                         "((return-void))")});
}

// LibBase has no definition, so `d.m()` has an unknown target; E inherits
// J's default method, which may run.
//   class D extends LibBase {}
//   interface J { default void m() {} }
//   class E extends D implements J {}
//   class Test { public static void test(D d) { new E(); d.m(); } }
void add_unknown_virtual_target_default_method_classes(
    DexStoresVector& stores) {
  add_class(stores, "LDU10;", "LLibBaseU10;", {}, ACC_PUBLIC,
            {make_init("LDU10;", "LLibBaseU10;")});
  add_class(stores, "LJU10;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LJU10;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LEU10;", "LDU10;", {"LJU10;"}, ACC_PUBLIC,
            {make_init("LEU10;", "LDU10;")});
  add_class(stores, "LTestU10;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU10;.test:(LDU10;)V", ACC_PUBLIC | ACC_STATIC,
                         R"(
              ((load-param-object v0)
               (new-instance "LEU10;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LEU10;.<init>:()V")
               (invoke-virtual (v0) "LDU10;.m:()V")
               (return-void))
            )")});
}

// The external class Lib lacks m(), as a framework class lacks a hidden
// method that the SDK jar omits, so `lib.m()` has an unknown target; the
// method of Chooser, a program class that extends Lib, may run.
//   class Chooser extends Lib { public void m() {} }
//   class Test { public static void test(Lib lib) { new Chooser(); lib.m(); } }
void add_unknown_external_target_classes(DexStoresVector& stores) {
  ClassCreator lib(DexType::make_type("LLibU11;"));
  lib.set_super(type::java_lang_Object());
  lib.set_access(ACC_PUBLIC);
  lib.set_external();
  lib.create();
  add_class(stores, "LChooserU11;", "LLibU11;", {}, ACC_PUBLIC,
            {make_init("LChooserU11;", "LLibU11;"),
             make_method("LChooserU11;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LTestU11;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU11;.test:(LLibU11;)V", ACC_PUBLIC | ACC_STATIC,
                         R"(
              ((load-param-object v0)
               (new-instance "LChooserU11;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LChooserU11;.<init>:()V")
               (invoke-virtual (v0) "LLibU11;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition, so `invoke-super LibBase.m()` has an unknown
// target; ART runs B.m(), which C inherits from its superclass. Compilers name
// the caller's superclass instead; this reference names a class above it.
//   class B extends LibBase { public void m() {} }
//   class C extends B { public void m() { invoke-super LibBase.m() } }
//   class Test { public static void test() { new C().m(); } }
void add_unknown_super_target_class_method_classes(DexStoresVector& stores) {
  add_class(stores, "LBU9;", "LLibBaseU9;", {}, ACC_PUBLIC,
            {make_init("LBU9;", "LLibBaseU9;"),
             make_method("LBU9;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(
      stores, "LCU9;", "LBU9;", {}, ACC_PUBLIC,
      {make_init("LCU9;", "LBU9;"), make_method("LCU9;.m:()V", ACC_PUBLIC, R"(
               ((load-param-object v0)
                (invoke-super (v0) "LLibBaseU9;.m:()V")
                (return-void))
             )")});
  add_class(stores, "LTestU9;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU9;.test:()V", ACC_PUBLIC | ACC_STATIC, R"(
              ((new-instance "LCU9;")
               (move-result-pseudo-object v0)
               (invoke-direct (v0) "LCU9;.<init>:()V")
               (invoke-virtual (v0) "LCU9;.m:()V")
               (return-void))
            )")});
}

// LibBase has no definition and could declare m(), so `d.m()` has an unknown
// target, although D implements I; the override in E of the interface method
// may run.
//   interface I { void m(); }
//   abstract class D extends LibBase implements I {}
//   class E extends D { public void m() {} }
//   class Test { public static void test(D d) { new E(); d.m(); } }
void add_unknown_virtual_target_of_interface_classes(DexStoresVector& stores) {
  add_class(stores, "LIU4;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {DexMethod::make_method("LIU4;.m:()V")
                 ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                 /* is_virtual */ true)});
  add_class(stores, "LDU4;", "LLibBaseU4;", {"LIU4;"},
            ACC_PUBLIC | ACC_ABSTRACT, {make_init("LDU4;", "LLibBaseU4;")});
  add_class(stores, "LEU4;", "LDU4;", {}, ACC_PUBLIC,
            {make_init("LEU4;", "LDU4;"),
             make_method("LEU4;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LTestU4;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestU4;.test:(LDU4;)V", ACC_PUBLIC | ACC_STATIC, R"(
              ((load-param-object v0)
               (new-instance "LEU4;")
               (move-result-pseudo-object v1)
               (invoke-direct (v1) "LEU4;.<init>:()V")
               (invoke-virtual (v0) "LDU4;.m:()V")
               (return-void))
            )")});
}

// The invoke-super names I, so it runs I's default method, not S.m().
//   interface I { default void m() {} }
//   class S { public void m() {} }
//   class C extends S implements I { public void m() { I.super.m(); } }
//   class Test { public static void test() { new C().m(); } }
void add_interface_super_call_classes(DexStoresVector& stores) {
  add_class(stores, "LIS1;", "Ljava/lang/Object;", {},
            ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
            {make_method("LIS1;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(stores, "LSS1;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_init("LSS1;", "Ljava/lang/Object;"),
             make_method("LSS1;.m:()V", ACC_PUBLIC,
                         "((load-param-object v0) (return-void))")});
  add_class(
      stores, "LCS1;", "LSS1;", {"LIS1;"}, ACC_PUBLIC,
      {make_init("LCS1;", "LSS1;"), make_method("LCS1;.m:()V", ACC_PUBLIC, R"(
               ((load-param-object v0)
                (invoke-super (v0) "LIS1;.m:()V")
                (return-void))
             )")});
  add_class(stores, "LTestS1;", "Ljava/lang/Object;", {}, ACC_PUBLIC,
            {make_method("LTestS1;.test:()V", ACC_PUBLIC | ACC_STATIC, R"(
              ((new-instance "LCS1;")
               (move-result-pseudo-object v0)
               (invoke-direct (v0) "LCS1;.<init>:()V")
               (invoke-virtual (v0) "LCS1;.m:()V")
               (return-void))
            )")});
}

// A config that runs `passes`, the last of which removes unreachable code and
// prunes the bodies of methods it finds uncallable, so that a test can tell
// them apart from callable ones.
Json::Value prune_uncallable_config(const std::vector<std::string>& passes) {
  Json::Value config(Json::objectValue);
  config["redex"] = Json::objectValue;
  config["redex"]["passes"] = Json::arrayValue;
  for (const auto& pass : passes) {
    config["redex"]["passes"].append(pass);
  }
  auto& options = config[passes.back()] = Json::objectValue;
  options["prune_uninstantiable_insns"] = true;
  options["prune_uncallable_instance_method_bodies"] = true;
  return config;
}

// The method keeps its own body rather than one that throws because the
// analysis found it uncallable.
bool has_original_body(DexMethod* method) {
  if (method == nullptr || method->get_code() == nullptr) {
    return false;
  }
  cfg::ScopedCFG cfg(method->get_code());
  for (auto& mie : cfg::InstructionIterable(*cfg)) {
    if (opcode::is_throw(mie.insn->opcode())) {
      return false;
    }
  }
  return true;
}

} // namespace

class RemoveUnreachableTest : public RedexIntegrationTest {
  void SetUp() override {
    create_object_class();
    auto* cls = type_class(type::java_lang_Object());
    // To make the assertion in reachability analysis happy
    cls->set_external();
  }
};

TEST_F(RemoveUnreachableTest, RelaxedInit) {
  // Regression test that makes sure that we identify that types are
  // instantiable when an instance is created with new-instance, even if the
  // invoked constructor got "relaxed".
  // Exercises L15.

  // Check that later unreachable methods are initially present
  ASSERT_TRUE(find_dmethod(*classes, "LE;", "V", "<init>", {"I"}));
  ASSERT_TRUE(find_dmethod(*classes, "LE;", "V", "bar", {}));

  // Rewrite constructor reference when creating instance of E,
  // "relaxing" it by rewriting to the base class.
  auto* test_method = find_dmethod(*classes, "LRemoveUnreachableTest;", "V",
                                   "testRelaxedInit", {});
  ASSERT_TRUE(test_method);
  auto* init_method = find_dmethod(*classes, "LE;", "V", "<init>", {"I"});
  ASSERT_TRUE(init_method);
  auto* base_init_method =
      find_dmethod(*classes, "LEBase;", "V", "<init>", {"I"});
  ASSERT_TRUE(init_method);

  size_t rewritten = 0;
  for (auto& mie : InstructionIterable(*test_method->get_code())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_DIRECT &&
        mie.insn->get_method() == init_method) {
      mie.insn->set_method(base_init_method);
      rewritten++;
    }
  }
  ASSERT_EQ(rewritten, 1);
  type_class(init_method->get_class())->remove_method(init_method);

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void testRelaxedInit();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  RedexOptions options{};
  options.min_sdk = 22; // so that IRTypeChecker allows for relaxed inits
  run_passes({new RemoveUnreachablePass()},
             std::move(pg_config),
             Json::nullValue,
             options);

  // Seed elements
  ASSERT_TRUE(find_class(*classes, "LRemoveUnreachableTest;"));
  ASSERT_TRUE(find_dmethod(*classes, "LRemoveUnreachableTest;", "V",
                           "testRelaxedInit", {}));

  // Elements transitively reachable via seeds.
  ASSERT_TRUE(find_class(*classes, "LE;"));
  ASSERT_FALSE(find_dmethod(*classes, "LE;", "V", "<init>", {"I"}));
  ASSERT_TRUE(find_vmethod(*classes, "LE;", "V", "foo", {}));
  ASSERT_TRUE(find_dmethod(*classes, "LE;", "V", "bar", {}));
}

TEST_F(RemoveUnreachableTest, InheritanceTest) {
  // Make sure some unreachable things exist before we start.
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "V", "bor", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "V", "bor", {}));

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void testMethod();
    }
    -keepclasseswithmembers class A {
      int foo;
      <init>();
      int bar();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 2);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config));

  // Seed elements
  ASSERT_TRUE(find_class(*classes, "LRemoveUnreachableTest;"));
  ASSERT_TRUE(find_class(*classes, "LA;"));
  ASSERT_TRUE(find_ifield(*classes, "LA;", "I", "foo"));
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "I", "bar", {}));

  // Elements transitively reachable via seeds.
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "I", "baz", {}));

  // Elements not reachable via seeds.
  ASSERT_FALSE(find_vmethod(*classes, "LA;", "V", "bor", {}));

  // Subclass, used by testMethod
  ASSERT_TRUE(find_class(*classes, "LD;"));

  // Overrides of reachable elements
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "I", "bar", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "I", "baz", {}));

  // Override of nonreachable elements.
  ASSERT_FALSE(find_vmethod(*classes, "LD;", "V", "bor", {}));

  // Class kept alive via array refrences
  ASSERT_TRUE(find_class(*classes, "LOnlyInArray;"));
  ASSERT_TRUE(find_ifield(*classes, "LA;", "[LOnlyInArray;", "arr"));
}

TEST_F(RemoveUnreachableTest, Inheritance2Test) {
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers class UseIt {
      void go(Child);
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config));

  // Still more inheritance trickiness.
  ASSERT_TRUE(find_class(*classes, "LParent;"));
  ASSERT_TRUE(find_class(*classes, "LChild;"));
  ASSERT_TRUE(find_vmethod(*classes, "LParent;", "V", "go", {}));
  ASSERT_FALSE(find_vmethod(*classes, "LChild;", "V", "go", {}));
}

TEST_F(RemoveUnreachableTest, Inheritance3Test) {
  auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keep class HoneyBadger
    -keepclasseswithmembers class BadgerTester {
      boolean testBadger(Badger);
    }
    -keep class HogBadger
    -keepclasseswithmembers class UseHasher {
      void test();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 4);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config));

  // Another tricky inheritance case.
  ASSERT_TRUE(find_class(*classes, "LHoneyBadger;"));
  ASSERT_FALSE(find_dmethod(*classes, "LHoneyBadger;", "V", "<init>", {"Z"}));
  ASSERT_FALSE(find_vmethod(*classes, "LHoneyBadger;", "Z", "isAwesome", {}));
  ASSERT_TRUE(
      find_dmethod(*classes, "LHoneyBadgerInstantiated;", "V", "<init>", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LHoneyBadgerInstantiated;", "Z",
                           "isAwesome", {}));
  // You might think that HogBadger.isAwesome() can be removed, since it
  // doesn't extend Badger.  But it's very tricky to remove this while still
  // getting the Guava Hasher case (below) correct.
  ASSERT_TRUE(find_vmethod(*classes, "LHogBadger;", "Z", "isAwesome", {}));

  // Inheritance case from Guava
  ASSERT_TRUE(find_class(*classes, "LHasher;"));
  ASSERT_TRUE(find_class(*classes, "LAbstractHasher;"));
  ASSERT_TRUE(find_class(*classes, "LTestHasher;"));
  ASSERT_TRUE(find_vmethod(*classes, "LHasher;", "V", "putBytes", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LTestHasher;", "V", "putBytes", {}));
}

TEST_F(RemoveUnreachableTest, InheritanceTriangleTest) {
  // I and Sub are both used within testMethod(), while Super is not
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void testMethod();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config));
  // Weird inheritance triangle scenario.
  // I.wat() is kept
  // Sub implements I
  // Sub extends Super
  // Sub does not define wat(), but Super does
  // Super.wat() is a dex member that must be kept
  ASSERT_TRUE(find_class(*classes, "LI;"));
  ASSERT_TRUE(find_class(*classes, "LSuper;"));
  ASSERT_TRUE(find_vmethod(*classes, "LI;", "V", "wat", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LSuper;", "V", "wat", {}));
}

TEST_F(RemoveUnreachableTest, TypeAnalysisInheritanceTest) {
  // Make sure some unreachable things exist before we start.
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "V", "bor", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "V", "bor", {}));

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void testMethod();
    }
    -keepclasseswithmembers class A {
      int foo;
      <init>();
      int bar();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 2);

  run_passes({new GlobalTypeAnalysisPass(),
              new TypeAnalysisAwareRemoveUnreachablePass()},
             std::move(pg_config));

  // Seed elements
  ASSERT_TRUE(find_class(*classes, "LRemoveUnreachableTest;"));
  ASSERT_TRUE(find_class(*classes, "LA;"));
  ASSERT_TRUE(find_ifield(*classes, "LA;", "I", "foo"));
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "I", "bar", {}));

  // Elements transitively reachable via seeds.
  ASSERT_TRUE(find_vmethod(*classes, "LA;", "I", "baz", {}));

  // Elements not reachable via seeds.
  ASSERT_FALSE(find_vmethod(*classes, "LA;", "V", "bor", {}));

  // Subclass, used by testMethod
  ASSERT_TRUE(find_class(*classes, "LD;"));

  // Overrides of reachable elements
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "I", "bar", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LD;", "I", "baz", {}));

  // Override of nonreachable elements.
  ASSERT_FALSE(find_vmethod(*classes, "LD;", "V", "bor", {}));

  // Class kept alive via array refrences
  ASSERT_TRUE(find_class(*classes, "LOnlyInArray;"));
  ASSERT_TRUE(find_ifield(*classes, "LA;", "[LOnlyInArray;", "arr"));
}

TEST_F(RemoveUnreachableTest, TypeAnalysisInheritance2Test) {
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers class UseIt {
      void go(Child);
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({new GlobalTypeAnalysisPass(),
              new TypeAnalysisAwareRemoveUnreachablePass()},
             std::move(pg_config));

  // Still more inheritance trickiness.
  ASSERT_TRUE(find_class(*classes, "LParent;"));
  ASSERT_TRUE(find_class(*classes, "LChild;"));
  ASSERT_TRUE(find_vmethod(*classes, "LParent;", "V", "go", {}));
  ASSERT_FALSE(find_vmethod(*classes, "LChild;", "V", "go", {}));
}

TEST_F(RemoveUnreachableTest, TypeAnalysisInheritance3Test) {
  auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keep class HoneyBadger
    -keepclasseswithmembers class BadgerTester {
      boolean testBadger(Badger);
    }
    -keep class HogBadger
    -keepclasseswithmembers class UseHasher {
      void test();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 4);

  run_passes({new GlobalTypeAnalysisPass(),
              new TypeAnalysisAwareRemoveUnreachablePass()},
             std::move(pg_config));

  // Another tricky inheritance case.
  ASSERT_TRUE(find_class(*classes, "LHoneyBadger;"));
  ASSERT_FALSE(find_dmethod(*classes, "LHoneyBadger;", "V", "<init>", {"Z"}));
  ASSERT_FALSE(find_vmethod(*classes, "LHoneyBadger;", "Z", "isAwesome", {}));
  ASSERT_TRUE(
      find_dmethod(*classes, "LHoneyBadgerInstantiated;", "V", "<init>", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LHoneyBadgerInstantiated;", "Z",
                           "isAwesome", {}));
  // You might think that HogBadger.isAwesome() can be removed, since it
  // doesn't extend Badger.  But it's very tricky to remove this while still
  // getting the Guava Hasher case (below) correct.
  ASSERT_TRUE(find_vmethod(*classes, "LHogBadger;", "Z", "isAwesome", {}));

  // Inheritance case from Guava
  ASSERT_TRUE(find_class(*classes, "LHasher;"));
  ASSERT_TRUE(find_class(*classes, "LAbstractHasher;"));
  ASSERT_TRUE(find_class(*classes, "LTestHasher;"));
  ASSERT_TRUE(find_vmethod(*classes, "LHasher;", "V", "putBytes", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LTestHasher;", "V", "putBytes", {}));
}

TEST_F(RemoveUnreachableTest, TypeAnalysisInheritanceTriangleTest) {
  // I and Sub are both used within testMethod(), while Super is not
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void testMethod();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({new GlobalTypeAnalysisPass(),
              new TypeAnalysisAwareRemoveUnreachablePass()},
             std::move(pg_config));
  // Weird inheritance triangle scenario.
  // I.wat() is kept
  // Sub implements I
  // Sub extends Super
  // Sub does not define wat(), but Super does
  // Super.wat() is a dex member that must be kept
  ASSERT_TRUE(find_class(*classes, "LI;"));
  ASSERT_TRUE(find_class(*classes, "LSuper;"));
  ASSERT_TRUE(find_vmethod(*classes, "LI;", "V", "wat", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LSuper;", "V", "wat", {}));
}

TEST_F(RemoveUnreachableTest, StaticInitializerTest) {
  // Make sure some things exist before we start.
  DexClass* a = find_class(*classes, "LA;");
  ASSERT_TRUE(a);
  DexClass* d = find_class(*classes, "LD;");
  ASSERT_TRUE(d);
  ASSERT_TRUE(a->get_clinit());
  ASSERT_TRUE(d->get_clinit());

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keep class A
    -keep class D
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 2);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config));

  // Seed elements
  a = find_class(*classes, "LA;");
  ASSERT_TRUE(a);
  d = find_class(*classes, "LD;");
  ASSERT_TRUE(d);
  ASSERT_FALSE(a->get_clinit());
  ASSERT_TRUE(d->get_clinit());
}

TEST_F(RemoveUnreachableTest, UnreferencedInterfaces) {
  // Make sure some things exist before we start.
  auto* cls = find_class(*classes, "LClassImplementingUnreferencedInterface;");
  ASSERT_TRUE(cls);
  const auto* interfaces = cls->get_interfaces();
  ASSERT_EQ(show(interfaces), "LUnreferencedInterface;");

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class RemoveUnreachableTest {
      public void unreferencedInterface();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  Json::Value config(Json::objectValue);
  config["redex"] = Json::objectValue;
  config["redex"]["passes"] = Json::arrayValue;
  config["redex"]["passes"].append("RemoveUnreachablePass");
  config["RemoveUnreachablePass"] = Json::objectValue;
  config["RemoveUnreachablePass"]["prune_unreferenced_interfaces"] = true;

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config), config);

  ASSERT_TRUE(find_class(*classes, "LClassImplementingUnreferencedInterface;"));
  ASSERT_TRUE(find_class(*classes, "LReferencedInterface;"));
  ASSERT_FALSE(find_class(*classes, "LUnreferencedInterface;"));
  interfaces = cls->get_interfaces();
  ASSERT_EQ(show(interfaces), "LReferencedInterface;");
}

namespace {

Json::Value remove_unreachable_pass_config(Json::Value pass_options) {
  Json::Value config(Json::objectValue);
  config["redex"] = Json::objectValue;
  config["redex"]["passes"] = Json::arrayValue;
  config["redex"]["passes"].append("RemoveUnreachablePass");
  config["RemoveUnreachablePass"] = std::move(pass_options);
  return config;
}

Json::Value remove_unreachable_config(bool keep_class_in_string) {
  Json::Value pass_options(Json::objectValue);
  pass_options["keep_class_in_string"] = keep_class_in_string;
  return remove_unreachable_pass_config(std::move(pass_options));
}

} // namespace

TEST_F(RemoveUnreachableTest, ThreeArgumentForNameKeepsItsTarget) {
  ASSERT_TRUE(find_class(*classes, "LForNameThreeArgumentTarget;"));

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers class ForNameRoot {
      public static java.lang.Class threeArgumentForName();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()},
             std::move(pg_config),
             remove_unreachable_config(/* keep_class_in_string */ false));

  EXPECT_TRUE(find_class(*classes, "LForNameThreeArgumentTarget;"));
}

TEST_F(RemoveUnreachableTest, ArrayForNameKeepsItsElementClass) {
  ASSERT_TRUE(find_class(*classes, "LForNameArrayElement;"));
  ASSERT_EQ(DexType::get_type("[LForNameArrayElement;"), nullptr);

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers class ForNameRoot {
      public static java.lang.Class arrayForName();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()},
             std::move(pg_config),
             remove_unreachable_config(/* keep_class_in_string */ false));

  EXPECT_TRUE(find_class(*classes, "LForNameArrayElement;"));
}

TEST_F(RemoveUnreachableTest,
       ArrayForNameKeepsItsElementClassWithKeepClassInString) {
  ASSERT_TRUE(find_class(*classes, "LForNameArrayElement;"));
  ASSERT_EQ(DexType::get_type("[LForNameArrayElement;"), nullptr);

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers class ForNameRoot {
      public static java.lang.Class arrayForName();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()},
             std::move(pg_config),
             remove_unreachable_config(/* keep_class_in_string */ true));

  EXPECT_TRUE(find_class(*classes, "LForNameArrayElement;"));
}

TEST_F(RemoveUnreachableTest, UnknownVirtualTargetKeepsOverride) {
  add_unknown_virtual_target_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU1 {
      public static void test(DU1);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  ASSERT_TRUE(find_class(*classes, "LEU1;"));
  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LEU1;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownInterfaceTargetKeepsImplementation) {
  add_unknown_interface_target_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU2 {
      public static void test(IU2);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  ASSERT_TRUE(find_class(*classes, "LImplU2;"));
  EXPECT_TRUE(
      has_original_body(find_vmethod(*classes, "LImplU2;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownSuperTargetKeepsDefaultMethod) {
  add_unknown_super_target_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU3 {
      public static void test();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  ASSERT_TRUE(find_class(*classes, "LKDU3;"));
  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LCU3;", "V", "m", {})));
  EXPECT_TRUE(
      has_original_body(find_vmethod(*classes, "LKDU3;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownSuperTargetKeepsEveryPossibleTarget) {
  add_unknown_super_targets_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU5 {
      public static void test();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  EXPECT_TRUE(
      has_original_body(find_vmethod(*classes, "LK1U5;", "V", "m", {})));
  EXPECT_TRUE(
      has_original_body(find_vmethod(*classes, "LK2U5;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownVirtualTargetSkipsImpossibleReceivers) {
  add_unknown_virtual_target_receivers_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU6 {
      public static void test(DU6);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LEU6;", "V", "m", {})));
  // F is never instantiated, so it is removed.
  EXPECT_FALSE(find_class(*classes, "LFU6;"));
  ASSERT_TRUE(find_class(*classes, "LOU6;"));
  EXPECT_FALSE(
      has_original_body(find_vmethod(*classes, "LOU6;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownSuperTargetCallMayReturn) {
  add_unknown_super_target_may_return_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU7 {
      public static void test();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  auto config = prune_uncallable_config({"RemoveUnreachablePass"});
  config["RemoveUnreachablePass"]["throw_propagation"] = true;
  run_passes({new RemoveUnreachablePass()}, std::move(pg_config), config);

  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LCU7;", "V", "m", {})));
  EXPECT_TRUE(find_dmethod(*classes, "LTestU7;", "V", "after", {}));
}

TEST_F(RemoveUnreachableTest, UnknownSuperTargetKeepsInheritedClassMethod) {
  add_unknown_super_target_class_method_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU9 {
      public static void test();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LBU9;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, UnknownVirtualTargetCallMayReturn) {
  add_unknown_virtual_target_may_return_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU8 {
      public static void test(DU8);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  auto config = prune_uncallable_config({"RemoveUnreachablePass"});
  config["RemoveUnreachablePass"]["throw_propagation"] = true;
  run_passes({new RemoveUnreachablePass()}, std::move(pg_config), config);

  EXPECT_TRUE(has_original_body(
      find_dmethod(*classes, "LTestU8;", "V", "test", {"LDU8;"})));
  EXPECT_TRUE(find_dmethod(*classes, "LTestU8;", "V", "after", {}));
}

TEST_F(RemoveUnreachableTest, UnknownVirtualTargetKeepsInheritedDefaultMethod) {
  add_unknown_virtual_target_default_method_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU10 {
      public static void test(DU10);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  // Only that the call keeps J.m(): RemoveUnreachable prunes the body of a
  // default method that a call through a class reaches, whatever the call.
  EXPECT_TRUE(find_vmethod(*classes, "LJU10;", "V", "m", {}));
}

TEST_F(RemoveUnreachableTest, UnknownExternalTargetKeepsOverride) {
  add_unknown_external_target_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU11 {
      public static void test(LibU11);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  EXPECT_TRUE(
      has_original_body(find_vmethod(*classes, "LChooserU11;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest,
       UnknownVirtualTargetKeepsOverrideOfInterfaceMethod) {
  add_unknown_virtual_target_of_interface_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestU4 {
      public static void test(DU4);
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
             prune_uncallable_config({"RemoveUnreachablePass"}));

  ASSERT_TRUE(find_class(*classes, "LEU4;"));
  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LEU4;", "V", "m", {})));
}

TEST_F(RemoveUnreachableTest, InvokeSuperOfInterfaceRunsDefaultMethod) {
  add_interface_super_call_classes(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclasseswithmembers public class TestS1 {
      public static void test();
    }
  )");
  ASSERT_TRUE(pg_config->ok);

  auto config = prune_uncallable_config({"RemoveUnreachablePass"});
  // The type checker rejects an invoke-super of an interface method of the
  // program unless validate_invoke_super is off.
  config["ir_type_checker"]["validate_invoke_super"] = false;
  run_passes({new RemoveUnreachablePass()}, std::move(pg_config), config);

  EXPECT_TRUE(has_original_body(find_vmethod(*classes, "LIS1;", "V", "m", {})));
}

// Models classes that native code creates through JNI: a member keep rule
// matches their constructors, as apps write for `@DoNotStrip`. Java code
// tests the type and calls a method; one class is also named by a class
// literal.
class RemoveUnreachableKeptConstructorTest : public RemoveUnreachableTest {
 protected:
  void run_remove_unreachable(const Json::Value& options) {
    auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
      -keepclassmembers class * {
        @KeptByRule *;
      }
      -keepclasseswithmembers class NativeConstructedUser {
        public static <methods>;
      }
    )");
    ASSERT_TRUE(pg_config->ok);

    run_passes({new RemoveUnreachablePass()}, std::move(pg_config),
               remove_unreachable_pass_config(options));
  }

  // Whether `method` still tests for `type` and still calls `callee`.
  static bool tests_and_calls(DexMethod* method,
                              const char* type,
                              const std::string& callee) {
    if (method == nullptr || method->get_code() == nullptr) {
      return false;
    }
    cfg::ScopedCFG cfg(method->get_code());
    bool tests = false;
    bool calls = false;
    for (auto& mie : cfg::InstructionIterable(*cfg)) {
      auto* insn = mie.insn;
      if (insn->opcode() == OPCODE_INSTANCE_OF &&
          insn->get_type()->str() == type) {
        tests = true;
      } else if (insn->has_method() && show(insn->get_method()) == callee) {
        calls = true;
      }
    }
    return tests && calls;
  }

  // Checks that `cls_name` stays non-abstract, that neither its annotated
  // constructor nor `method_name` is replaced by a throw, and that
  // NativeConstructedUser's `user` still tests for `cls_name` and calls
  // `method_name`.
  void expect_kept(const char* cls_name,
                   const char* method_name,
                   const char* user,
                   const char* user_param) {
    auto* cls = find_class(*classes, cls_name);
    ASSERT_TRUE(cls);
    EXPECT_FALSE(is_abstract(cls));
    EXPECT_TRUE(has_original_body(
        find_dmethod(*classes, cls_name, "V", "<init>", {"J"})));
    EXPECT_TRUE(has_original_body(
        find_vmethod(*classes, cls_name, "I", method_name, {})));
    EXPECT_TRUE(tests_and_calls(
        find_dmethod(*classes, "LNativeConstructedUser;", "I", user,
                     {user_param}),
        cls_name, std::string(cls_name) + "." + method_name + ":()I"));
  }
};

// With relaxed_keep_class_members, a member keep rule alone keeps a
// constructor only while code names its class dynamically.
TEST_F(RemoveUnreachableKeptConstructorTest,
       RelaxedKeepClassMembersKeepsOnlyDynamicallyNamedClass) {
  Json::Value options(Json::objectValue);
  options["relaxed_keep_class_members"] = true;
  options["prune_uninstantiable_insns"] = true;
  options["prune_uncallable_instance_method_bodies"] = true;
  run_remove_unreachable(options);
  expect_kept("LDynamicallyNamedNativeConstructed;", "value", "dynamicValueOf",
              "Ljava/lang/Object;");
  EXPECT_FALSE(find_class(*classes, "LNativeConstructed;"));
  EXPECT_FALSE(find_class(*classes, "LNativeConstructedChild;"));
}

namespace {

// LMissing; has no definition. It may declare m(), which a DMissing inherits
// and which implements IMissing.m. The call may therefore return although no
// method of the program that implements IMissing.m does.
//   interface IMissing { void m(); }
//   class DMissing extends Missing implements IMissing {}
//   class EMissing implements IMissing { public void m() { throw null; } }
//   class TestMissing {
//     public static void test() { IMissing i = new DMissing(); i.m(); after();
//     } static void after() {}
//   }
void add_classes_with_missing_superclass(DexClasses* classes) {
  for (const auto* cls_str : {
           R"((interface (public) "LIMissing;"
                (method "LIMissing;.m:()V")))",
           R"((class (public) "LDMissing;" extends "LMissing;"
                implements ("LIMissing;")
                (method (public constructor) "LDMissing;.<init>:()V"
                  ((load-param-object v0)
                   (invoke-direct (v0) "LMissing;.<init>:()V")
                   (return-void)))))",
           R"((class (public) "LEMissing;" implements ("LIMissing;")
                (method (public constructor) "LEMissing;.<init>:()V"
                  ((load-param-object v0)
                   (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
                   (return-void)))
                (method (public) "LEMissing;.m:()V"
                  ((load-param-object v0) (const v1 0) (throw v1)))))",
           R"((class (public) "LTestMissing;"
                (method (public static) "LTestMissing;.test:()V"
                  ((new-instance "LDMissing;")
                   (move-result-pseudo-object v0)
                   (invoke-direct (v0) "LDMissing;.<init>:()V")
                   (invoke-interface (v0) "LIMissing;.m:()V")
                   (invoke-static () "LTestMissing;.after:()V")
                   (return-void)))
                (method (public static) "LTestMissing;.makeE:()V"
                  ((new-instance "LEMissing;")
                   (move-result-pseudo-object v0)
                   (invoke-direct (v0) "LEMissing;.<init>:()V")
                   (return-void)))
                (method (static) "LTestMissing;.after:()V"
                  ((return-void)))))",
       }) {
    classes->push_back(assembler::class_from_string(cls_str));
  }
}

constexpr const char* kTestMissingKeepRules = R"(
  -keepclasseswithmembers public class TestMissing {
    public static void test();
    public static void makeE();
  }
)";

} // namespace

TEST_F(RemoveUnreachableTest, ImplementationInheritedFromMissingSuperclass) {
  add_classes_with_missing_superclass(classes);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(),
                                                   kTestMissingKeepRules);
  ASSERT_TRUE(pg_config->ok);

  Json::Value config;
  config["RemoveUnreachablePass"]["throw_propagation"] = true;
  run_passes({new RemoveUnreachablePass()}, std::move(pg_config), config);

  EXPECT_TRUE(find_dmethod(*classes, "LTestMissing;", "V", "after", {}));
}

// The type analysis infers that the receiver is a DMissing, on which the
// search for m() finds nothing.
TEST_F(RemoveUnreachableTest,
       TypeAnalysisImplementationInheritedFromMissingSuperclass) {
  add_classes_with_missing_superclass(classes);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(),
                                                   kTestMissingKeepRules);
  ASSERT_TRUE(pg_config->ok);

  Json::Value config;
  config["TypeAnalysisAwareRemoveUnreachablePass"]["throw_propagation"] = true;
  run_passes({new GlobalTypeAnalysisPass(),
              new TypeAnalysisAwareRemoveUnreachablePass()},
             std::move(pg_config), config);

  EXPECT_TRUE(find_dmethod(*classes, "LTestMissing;", "V", "after", {}));
}
