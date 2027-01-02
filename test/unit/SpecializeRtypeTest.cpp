/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ClassHierarchy.h"
#include "Creators.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "SpecializeRtype.h"

class SpecializeRtypeTest : public RedexTest {};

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
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));
  return get;
}

} // namespace

TEST_F(SpecializeRtypeTest, specializes_static_method) {
  create_object_class();
  auto* get = specialize_static_get(/* no_optimizations */ false);
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_String());
}

TEST_F(SpecializeRtypeTest, keeps_no_optimizations_method) {
  // The runtime version of a `no_optimizations` class may differ from the
  // one Redex sees, so callers must keep calling `C.get()` returning `Object`.
  create_object_class();
  auto* get = specialize_static_get(/* no_optimizations */ true);
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_default_method_of_interface) {
  // `C.get()` returning `String` would override `I.get()`, which `C` does not
  // override today.
  create_object_class();
  ClassCreator intf_creator(DexType::make_type("LI;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* default_method = DexMethod::make_method("LI;.get:()Ljava/lang/String;")
                             ->make_concrete(ACC_PUBLIC, true);
  default_method->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "default")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  intf_creator.add_method(default_method);
  auto* intf = intf_creator.create();

  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  creator.add_interface(intf->get_type());
  auto* get = DexMethod::make_method("LC;.get:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC, true);
  get->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "C")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  creator.add_method(get);
  auto* cls = creator.create();

  DexStore store("classes");
  store.add_classes({intf, cls});
  DexStoresVector stores{store};
  Scope scope{intf, cls};
  resolve_refs::MethodToInferredReturnType candidates{
      {get, type::java_lang_String()}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_group_whose_root_collides) {
  // `Z.m()` is implemented by `B.m()`, which `S` inherits. Once the group of
  // `A.m()` returns `P`, `Z.m()` returning `P` would collide with it, so the
  // group of `Z.m()` keeps its signature, `B.m()` included.
  create_object_class();
  auto* q = DexType::make_type("LQ;");
  auto* p = DexType::make_type("LP;");
  auto make_class =
      [](DexType* type, DexType* super, const std::vector<DexType*>& interfaces,
         DexAccessFlags access,
         const std::vector<std::pair<std::string, bool>>& methods) {
        ClassCreator creator(type);
        creator.set_super(super);
        creator.set_access(access);
        for (auto* intf : interfaces) {
          creator.add_interface(intf);
        }
        for (const auto& [signature, abstract] : methods) {
          auto* method = DexMethod::make_method(signature)->make_concrete(
              abstract ? ACC_PUBLIC | ACC_ABSTRACT : ACC_PUBLIC, true);
          if (!abstract) {
            method->set_code(assembler::ircode_from_string(R"((
          (load-param-object v1)
          (new-instance "LP;")
          (move-result-pseudo-object v0)
          (return-object v0)
        ))"));
          }
          creator.add_method(method);
        }
        return creator.create();
      };
  const auto interface_access = ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT;
  auto* q_cls = make_class(q, type::java_lang_Object(), {}, ACC_PUBLIC, {});
  auto* p_cls = make_class(p, q, {}, ACC_PUBLIC, {});
  auto* a = make_class(DexType::make_type("LA;"), type::java_lang_Object(), {},
                       interface_access, {{"LA;.m:()LQ;", true}});
  auto* z = make_class(DexType::make_type("LZ;"), type::java_lang_Object(),
                       {a->get_type()}, interface_access,
                       {{"LZ;.m:()Ljava/lang/Object;", true}});
  auto* b = make_class(DexType::make_type("LB;"), type::java_lang_Object(), {},
                       ACC_PUBLIC, {{"LB;.m:()Ljava/lang/Object;", false}});
  auto* s = make_class(DexType::make_type("LS;"), b->get_type(),
                       {z->get_type()}, ACC_PUBLIC, {{"LS;.m:()LQ;", false}});
  auto* t = make_class(DexType::make_type("LT;"), type::java_lang_Object(),
                       {a->get_type()}, ACC_PUBLIC, {{"LT;.m:()LQ;", false}});

  Scope scope{q_cls, p_cls, a, z, b, s, t};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  auto def = [](const char* signature) {
    return DexMethod::get_method(signature)->as_def();
  };
  resolve_refs::MethodToInferredReturnType candidates{
      {def("LB;.m:()Ljava/lang/Object;"), p},
      {def("LS;.m:()LQ;"), p},
      {def("LT;.m:()LQ;"), p}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_NE(DexMethod::get_method("LA;.m:()LP;"), nullptr);
  EXPECT_NE(DexMethod::get_method("LS;.m:()LP;"), nullptr);
  EXPECT_NE(DexMethod::get_method("LT;.m:()LP;"), nullptr);
  EXPECT_NE(DexMethod::get_method("LZ;.m:()Ljava/lang/Object;"), nullptr);
  EXPECT_NE(DexMethod::get_method("LB;.m:()Ljava/lang/Object;"), nullptr);
}

TEST_F(SpecializeRtypeTest, keeps_override_whose_subclass_has_new_signature) {
  // `U.m()` returning `P` does not override `T.m()`. Once `T.m()` returns
  // `P`, it would.
  create_object_class();
  auto* p = DexType::make_type("LP;");
  auto make_method = [](const char* signature, bool abstract) {
    auto* method = DexMethod::make_method(signature)->make_concrete(
        abstract ? ACC_PUBLIC | ACC_ABSTRACT : ACC_PUBLIC, true);
    if (!abstract) {
      method->set_code(assembler::ircode_from_string(R"((
        (load-param-object v1)
        (new-instance "LP;")
        (move-result-pseudo-object v0)
        (return-object v0)
      ))"));
    }
    return method;
  };
  ClassCreator p_creator(p);
  p_creator.set_super(type::java_lang_Object());
  auto* p_cls = p_creator.create();

  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  a_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  a_creator.add_method(make_method("LA;.m:()Ljava/lang/Object;", true));
  auto* a = a_creator.create();

  ClassCreator t_creator(DexType::make_type("LT;"));
  t_creator.set_super(type::java_lang_Object());
  t_creator.add_interface(a->get_type());
  auto* t_m = make_method("LT;.m:()Ljava/lang/Object;", false);
  t_creator.add_method(t_m);
  auto* t = t_creator.create();

  ClassCreator u_creator(DexType::make_type("LU;"));
  u_creator.set_super(t->get_type());
  u_creator.add_method(make_method("LU;.m:()LP;", false));
  auto* u = u_creator.create();

  Scope scope{p_cls, a, t, u};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::MethodToInferredReturnType candidates{{t_m, p}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(t_m->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_method_whose_subclass_has_default_method) {
  // `U` inherits `T.m()` and implements `J`. Once `T.m()` returns `String`,
  // it implements `J.m()` in `U` instead of the default method.
  create_object_class();
  ClassCreator j_creator(DexType::make_type("LJ;"));
  j_creator.set_super(type::java_lang_Object());
  j_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* default_method = DexMethod::make_method("LJ;.m:()Ljava/lang/String;")
                             ->make_concrete(ACC_PUBLIC, true);
  default_method->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "default")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  j_creator.add_method(default_method);
  auto* j = j_creator.create();

  ClassCreator t_creator(DexType::make_type("LT;"));
  t_creator.set_super(type::java_lang_Object());
  auto* m = DexMethod::make_method("LT;.m:()Ljava/lang/Object;")
                ->make_concrete(ACC_PUBLIC, true);
  m->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "T")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  t_creator.add_method(m);
  auto* t = t_creator.create();

  ClassCreator u_creator(DexType::make_type("LU;"));
  u_creator.set_super(t->get_type());
  u_creator.add_interface(j->get_type());
  auto* u = u_creator.create();

  Scope scope{j, t, u};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::MethodToInferredReturnType candidates{
      {m, type::java_lang_String()}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(m->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest,
       keeps_method_whose_class_inherits_interface_method) {
  // The abstract `B` implements `I` without declaring `I.m()`. Once `C.m()`
  // returns `String`, it implements `I.m()`.
  create_object_class();
  ClassCreator intf_creator(DexType::make_type("LI;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.add_method(DexMethod::make_method("LI;.m:()Ljava/lang/String;")
                              ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true));
  auto* intf = intf_creator.create();

  ClassCreator b_creator(DexType::make_type("LB;"));
  b_creator.set_super(type::java_lang_Object());
  b_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  b_creator.add_interface(intf->get_type());
  auto* b = b_creator.create();

  ClassCreator c_creator(DexType::make_type("LC;"));
  c_creator.set_super(b->get_type());
  auto* m = DexMethod::make_method("LC;.m:()Ljava/lang/Object;")
                ->make_concrete(ACC_PUBLIC, true);
  m->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "C")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  c_creator.add_method(m);
  auto* c = c_creator.create();

  Scope scope{intf, b, c};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::MethodToInferredReturnType candidates{
      {m, type::java_lang_String()}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(m->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_interface_method_whose_implementor_has_it) {
  // `G` implements `A` through the abstract `E` and declares `m()` returning
  // `String`. Once the group of `A.m()` returns `String`, `G.m()` implements
  // `A.m()`.
  create_object_class();
  auto make_class = [](const char* name, DexType* super,
                       DexAccessFlags access) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    creator.set_access(access);
    return creator;
  };
  auto make_method = [](const char* signature, const char* value) {
    auto* method =
        DexMethod::make_method(signature)->make_concrete(ACC_PUBLIC, true);
    method->set_code(assembler::ircode_from_string(std::string(R"((
      (load-param-object v1)
      (const-string ")") + value + R"(")
      (move-result-pseudo-object v0)
      (return-object v0)
    ))"));
    return method;
  };
  auto a_creator = make_class("LA;", type::java_lang_Object(),
                              ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* a_m = DexMethod::make_method("LA;.m:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true);
  a_creator.add_method(a_m);
  auto* a = a_creator.create();

  auto t_creator = make_class("LT;", type::java_lang_Object(), ACC_PUBLIC);
  t_creator.add_interface(a->get_type());
  auto* t_m = make_method("LT;.m:()Ljava/lang/Object;", "T");
  t_creator.add_method(t_m);
  auto* t = t_creator.create();

  auto e_creator =
      make_class("LE;", type::java_lang_Object(), ACC_PUBLIC | ACC_ABSTRACT);
  e_creator.add_interface(a->get_type());
  auto* e = e_creator.create();

  auto g_creator = make_class("LG;", e->get_type(), ACC_PUBLIC);
  g_creator.add_method(make_method("LG;.m:()Ljava/lang/String;", "G"));
  auto* g = g_creator.create();

  Scope scope{a, t, e, g};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::MethodToInferredReturnType candidates{
      {t_m, type::java_lang_String()}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(a_m->get_proto()->get_rtype(), type::java_lang_Object());
  EXPECT_EQ(t_m->get_proto()->get_rtype(), type::java_lang_Object());
}

namespace {

// A class `U` whose `U.use()` holds `handle` (tool-generated here) and calls
// it with `invokeExact`, passing a null receiver if `call_proto` takes one; the
// caller fixes the prototype of the call.
DexClass* make_handle_user(const std::string& handle,
                           const std::string& call_proto) {
  auto* proto = DexProto::make_proto(call_proto);
  std::string srcs = proto->get_args()->empty() ? "v0" : "v0 v1";
  ClassCreator creator(DexType::make_type("LU;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(assembler::method_from_string(
      R"(
    (method (public static) "LU;.use:()V"
     (
      (const v1 0)
      (const-method-handle )" +
      handle + R"()
      (move-result-pseudo-object v0)
      (invoke-polymorphic ()" +
      srcs +
      R"() "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" ")" +
      call_proto + R"(")
      (return-void)
     )
    )
  )"));
  return creator.create();
}

void specialize(const Scope& scope,
                const resolve_refs::MethodToInferredReturnType& candidates) {
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));
}

} // namespace

TEST_F(SpecializeRtypeTest, keeps_static_method_named_by_method_handle) {
  // The handle has the type `()Object`, which `invokeExact` expects.
  create_object_class();
  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  auto* get = assembler::method_from_string(R"(
    (method (public static) "LC;.get:()Ljava/lang/Object;"
     (
      (const-string "C")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  creator.add_method(get);
  auto* cls = creator.create();
  auto* user =
      make_handle_user(R"(invoke-static "LC;.get:()Ljava/lang/Object;")",
                       "()Ljava/lang/Object;");

  specialize({cls, user}, {{get, type::java_lang_String()}});

  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

// class Base extends Missing {}  // Missing is not in the input
// class Sub extends Base { Object get() { return "S"; } }
// The method handle of `Base.get` resolves to no method, so calling it may run
// `Sub.get`, which keeps its return type.
TEST_F(SpecializeRtypeTest, keeps_possible_target_of_unresolved_method_handle) {
  create_object_class();
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LMissing;"));
  auto* base = base_creator.create();
  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base->get_type());
  auto* get = assembler::method_from_string(R"(
    (method (public) "LSub;.get:()Ljava/lang/Object;"
     (
      (load-param-object v1)
      (const-string "S")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  sub_creator.add_method(get);
  auto* sub = sub_creator.create();
  auto* user =
      make_handle_user(R"(invoke-instance "LBase;.get:()Ljava/lang/Object;")",
                       "(LBase;)Ljava/lang/Object;");

  specialize({base, sub, user}, {{get, type::java_lang_String()}});

  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_interface_method_named_by_method_handle) {
  // The handle names `I.get()`, the root of the group of `C.get()`.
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
  auto* user =
      make_handle_user(R"(invoke-interface "LI;.get:()Ljava/lang/Object;")",
                       "(LI;)Ljava/lang/Object;");

  specialize({intf, cls, user}, {{get, type::java_lang_String()}});

  EXPECT_EQ(intf_get->get_proto()->get_rtype(), type::java_lang_Object());
  EXPECT_EQ(get->get_proto()->get_rtype(), type::java_lang_Object());
}

namespace {

// interface I { Object get(); } // abstract, or a default method
// abstract class D extends Missing implements I {} // Missing is not in the
//                                                  // input
// class E extends D { Object get() { return "E"; } }
// Object use(D d) { return d.get(); }
// `Missing` could declare `get()`, so `d.get()` has an unknown target, yet it
// runs `E.get()` for an `E`. The call names `D.get()` returning `Object`,
// which specialization does not rewrite, so `I.get()` and `E.get()` keep
// their return type.
DexMethod* specialize_through_unknown_target_call(bool default_method) {
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_get = DexMethod::make_method("LI;.get:()Ljava/lang/Object;")
                    ->make_concrete(default_method ? ACC_PUBLIC
                                                   : ACC_PUBLIC | ACC_ABSTRACT,
                                    /* is_virtual */ true);
  if (default_method) {
    i_get->set_code(assembler::ircode_from_string(R"((
      (load-param-object v1)
      (const-string "I")
      (move-result-pseudo-object v0)
      (return-object v0)
    ))"));
  }
  i_creator.add_method(i_get);
  auto* i = i_creator.create();

  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LMissing;"));
  d_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  d_creator.add_interface(i->get_type());
  auto* d = d_creator.create();

  ClassCreator e_creator(DexType::make_type("LE;"));
  e_creator.set_super(d->get_type());
  auto* e_get = DexMethod::make_method("LE;.get:()Ljava/lang/Object;")
                    ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  e_get->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (const-string "E")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  e_creator.add_method(e_get);
  auto* use = assembler::method_from_string(R"(
    (method (public static) "LE;.use:(LD;)Ljava/lang/Object;"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "LD;.get:()Ljava/lang/Object;")
      (move-result-object v1)
      (return-object v1)
     )
    )
  )");
  e_creator.add_method(use);
  auto* e = e_creator.create();
  for (auto* m : {e_get, use}) {
    m->get_code()->build_cfg();
  }
  if (default_method) {
    i_get->get_code()->build_cfg();
  }

  DexStore store("classes");
  store.add_classes({i, d, e});
  DexStoresVector stores{store};
  Scope scope{i, d, e};
  resolve_refs::MethodToInferredReturnType candidates{
      {e_get, type::java_lang_String()}};
  if (default_method) {
    candidates.emplace(i_get, type::java_lang_String());
  }
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));
  return e_get;
}

} // namespace

TEST_F(SpecializeRtypeTest, keeps_abstract_possible_target_of_unknown_call) {
  create_object_class();
  auto* e_get = specialize_through_unknown_target_call(
      /* default_method */ false);
  EXPECT_EQ(e_get->get_proto()->get_rtype(), type::java_lang_Object());
}

TEST_F(SpecializeRtypeTest, keeps_default_possible_target_of_unknown_call) {
  create_object_class();
  auto* e_get = specialize_through_unknown_target_call(
      /* default_method */ true);
  EXPECT_EQ(e_get->get_proto()->get_rtype(), type::java_lang_Object());
}

// class C { static Object get() { return "C"; } }
// class Caller { static Object use() { return C.get(); } }
// `Caller.use` is no_optimizations: its code stays as it is, and the `Caller`
// that runs may not be the one in the input (the no_optimizations blocklist
// covers it), so it still calls `C.get()` returning `Object`.
TEST_F(SpecializeRtypeTest, keeps_method_that_no_optimizations_code_calls) {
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
TEST_F(SpecializeRtypeTest,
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

TEST_F(SpecializeRtypeTest, keeps_default_method_implemented_by_missing) {
  // `LMissing;` has no definition and may declare `m()` returning `Object`,
  // which `D` inherits as its implementation of `A.m()` instead of the default
  // method. Once `A.m()` returns `P`, a call of `A.m()` on a `D` would run the
  // default method instead.
  create_object_class();
  auto* p_cls = assembler::class_from_string(R"((class (public) "LP;"))");
  ClassCreator intf_creator(DexType::make_type("LA;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* a_m = DexMethod::make_method("LA;.m:()Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC, true);
  a_m->set_code(assembler::ircode_from_string(R"((
    (load-param-object v1)
    (new-instance "LP;")
    (move-result-pseudo-object v0)
    (return-object v0)
  ))"));
  intf_creator.add_method(a_m);
  auto* intf = intf_creator.create();
  auto* d_cls = assembler::class_from_string(
      R"((class (public) "LD;" extends "LMissing;" implements ("LA;")))");

  Scope scope{p_cls, intf, d_cls};
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  resolve_refs::MethodToInferredReturnType candidates{
      {a_m, DexType::get_type("LP;")}};
  resolve_refs::RtypeSpecialization specialization(
      candidates, XStoreRefs(stores, /* normal_primary_dex */ false));
  specialization.specialize_rtypes(scope, build_subtype_maps(scope));

  EXPECT_EQ(a_m->get_proto()->get_rtype(), type::java_lang_Object());
}
