/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "SpecializeRtype.h"

class SpecializeRtypeNoOptimizationsTest : public RedexTest {};

namespace {

// A class `C` with a static `C.get()` declared to return `Object` that
// returns a `String`, specialized to return `String` where allowed.
DexMethod* specialize_static_get(bool no_optimizations) {
  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  auto* get = DexMethod::make_method("LC;.get:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  get->set_code(assembler::ircode_from_string(R"((
    (const-string "C")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  if (no_optimizations) {
    get->rstate.set_no_optimizations();
  }
  creator.add_method(get);
  auto* cls = creator.create();

  DexStore store("classes");
  store.add_classes({cls});
  DexStoresVector stores{store};
  Scope scope{cls};
  resolve_refs::MethodToInferredReturnType candidates{
      {get, type::java_lang_String()}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope);
  return get;
}

} // namespace

TEST_F(SpecializeRtypeNoOptimizationsTest, specializes_static_method) {
  create_object_class();
  auto* get = specialize_static_get(/* no_optimizations */ false);
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_String());
}

TEST_F(SpecializeRtypeNoOptimizationsTest, keeps_no_optimizations_method) {
  // The runtime version of a `no_optimizations` class may differ from the
  // one Redex sees, so callers must keep calling `C.get()` returning `Object`.
  create_object_class();
  auto* get = specialize_static_get(/* no_optimizations */ true);
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

namespace {

void specialize(const Scope& scope,
                const resolve_refs::MethodToInferredReturnType& candidates) {
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope);
}

} // namespace

// class C { static Object get() { return "C"; } }
// class Caller { static Object use() { return C.get(); } }
// `Caller.use` is no_optimizations: its code stays as it is, and the `Caller`
// that runs may not be the one in the input (the no_optimizations blocklist
// covers it), so it still calls `C.get()` returning `Object`.
TEST_F(SpecializeRtypeNoOptimizationsTest,
       keeps_method_that_no_optimizations_code_calls) {
  create_object_class();
  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(type::java_lang_Object());
  auto* get = DexMethod::make_method("LC;.get:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  get->set_code(assembler::ircode_from_string(R"((
    (const-string "C")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  c_creator.add_method(get);
  auto* c = c_creator.create();
  ClassCreator caller_creator(DexType::make_type("LCaller;"));
  caller_creator.set_super(type::java_lang_Object());
  auto* use = DexMethod::make_method("LCaller;.use:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  use->set_code(assembler::ircode_from_string(R"((
    (invoke-static () "LC;.get:()Ljava/lang/Object;")
    (move-result-object v0)
    (return-object v0)
  ))"));
  use->rstate.set_no_optimizations();
  caller_creator.add_method(use);
  auto* caller = caller_creator.create();

  specialize({c, caller}, {{get, type::java_lang_String()}});

  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

// interface I { Object get(); }
// class C implements I { public Object get() { return "C"; } }
// class Caller { static Object use(C c) { return c.get(); } }
// `Caller.use` is no_optimizations and calls `C.get()`, which implements
// `I.get()`, so neither changes its return type.
TEST_F(SpecializeRtypeNoOptimizationsTest,
       keeps_group_of_method_that_no_optimizations_code_calls) {
  create_object_class();
  ClassCreator intf_creator(DexType::make_type("LI;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* intf_get = DexMethod::make_method("LI;.get:()Ljava/lang/Object;")
                       ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true);
  intf_creator.add_method(intf_get);
  auto* intf = intf_creator.create();

  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  creator.add_interface(intf->get_type());
  auto* get = assembler::method_from_string(R"(
    (method (public) "LC;.get:()Ljava/lang/Object;"
     (
      (load-param-object v1)
      (const-string "C")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(get);
  auto* cls = creator.create();
  ClassCreator caller_creator(DexType::make_type("LCaller;"));
  caller_creator.set_super(type::java_lang_Object());
  auto* use = assembler::method_from_string(R"(
    (method (public static) "LCaller;.use:(LC;)Ljava/lang/Object;"
     (
      (load-param-object v1)
      (invoke-virtual (v1) "LC;.get:()Ljava/lang/Object;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  use->rstate.set_no_optimizations();
  caller_creator.add_method(use);
  auto* caller = caller_creator.create();

  specialize({intf, cls, caller}, {{get, type::java_lang_String()}});

  EXPECT_EQ(intf_get->get_proto()->get_rtype(), type::java_lang_Object());
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}
