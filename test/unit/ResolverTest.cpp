/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <optional>
#include <string>

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexClass.h"
#include "DexMethodHandle.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Resolver.h"

DexFieldRef* make_field_ref(DexType* cls, const char* name, DexType* type) {
  return DexField::make_field(cls, DexString::make_string(name), type);
}

DexField* make_field_def(DexType* cls,
                         const char* name,
                         DexType* type,
                         DexAccessFlags access = ACC_PUBLIC,
                         bool external = false) {
  auto* field = dynamic_cast<DexField*>(
      DexField::make_field(cls, DexString::make_string(name), type));
  if (external) {
    field->set_access(access);
    field->set_external();
  } else {
    field->make_concrete(access);
  }
  return field;
}

DexClass* create_class(DexType* type,
                       DexType* super,
                       std::vector<DexType*>& intfs,
                       std::vector<DexField*>& fields,
                       DexAccessFlags access = ACC_PUBLIC,
                       bool external = false) {
  ClassCreator creator(type);
  creator.set_access(access);
  if (external) {
    creator.set_external();
  }
  if (super != nullptr) {
    creator.set_super(super);
  }
  for (auto* const intf : intfs) {
    creator.add_interface(intf);
  }
  for (const auto& field : fields) {
    creator.add_field(field);
  }
  return creator.create();
}

DexClass* create_class(DexType* type,
                       DexType* super,
                       std::vector<DexField*>& fields,
                       DexAccessFlags access = ACC_PUBLIC,
                       bool external = false) {
  std::vector<DexType*> intfs{};
  return create_class(type, super, intfs, fields, access, external);
}

DexMethodRef* create_method(DexClass* cls,
                            const char* method_name,
                            DexAccessFlags access = ACC_PUBLIC,
                            bool concrete = true,
                            bool is_virtual = true) {
  DexProto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  DexMethodRef* method_ref = DexMethod::make_method(
      cls->get_type(), DexString::make_string(method_name), proto);
  if (concrete) {
    DexMethod* method = method_ref->make_concrete(access, is_virtual);
    cls->add_method(method);
  }
  return method_ref;
}

/**
 * Create the following hierarchy:
 *
 * interface IntF
 *   static final int fin_f
 * external class A
 *   int f1
 * class B extends A
 *   static String f2
 * class C extends B
 *
 * class D
 *   A f
 *
 * class E extends U
 */
void create_field_scope() {
  auto* obj_t = DexType::make_type("Ljava/lang/Object;");
  auto* int_t = DexType::make_type("I");
  auto* string_t = DexType::make_type("Ljava/lang/String;");
  auto* intf = DexType::make_type("Intf");
  auto* a = DexType::make_type("A");
  auto* b = DexType::make_type("B");
  auto* c = DexType::make_type("C");
  auto* d = DexType::make_type("D");
  [[maybe_unused]] auto* u = DexType::make_type("U");
  auto* e = DexType::make_type("E");
  std::vector<DexField*> intf_fields{make_field_def(
      intf, "fin_f", int_t, ACC_PUBLIC | ACC_STATIC | ACC_FINAL, true)};
  [[maybe_unused]] auto* class_Intf =
      create_class(intf, obj_t, intf_fields, ACC_PUBLIC | ACC_INTERFACE);
  std::vector<DexField*> a_fields{
      make_field_def(a, "f1", int_t, ACC_PUBLIC, true)};
  [[maybe_unused]] auto* cls_A =
      create_class(a, obj_t, a_fields, ACC_PUBLIC, true);
  std::vector<DexField*> b_fields{
      make_field_def(b, "f2", string_t, ACC_PUBLIC | ACC_STATIC)};
  std::vector<DexType*> intfs{intf};
  [[maybe_unused]] auto* cls_B = create_class(b, a, intfs, b_fields);
  std::vector<DexField*> no_fields{};
  [[maybe_unused]] auto* cls_C = create_class(c, b, no_fields);
  std::vector<DexField*> d_fields{make_field_def(d, "f", a)};
  [[maybe_unused]] auto* cls_D = create_class(d, obj_t, d_fields);
  [[maybe_unused]] auto* cls_E = create_class(e, obj_t, no_fields);
}

/**
 * Create the following hierarchy:
 *
 * interface A
 *   void method()
 * class B implements A
 *   void method()
 *   static void surprise()
 * class C extends B
 *   void surprise()
 *
 * class D extends C
 *   void method()
 *
 * interface E
 *   void method()
 * abstract class F implements E
 * abstract class G extends F
 * class H extends G
 *   void method()
 */
void create_method_scope() {
  auto* obj_t = DexType::make_type("Ljava/lang/Object;");
  auto* a = DexType::make_type("A");
  auto* b = DexType::make_type("B");
  auto* c = DexType::make_type("C");
  auto* d = DexType::make_type("D");
  auto* e = DexType::make_type("E");
  auto* f = DexType::make_type("F");
  auto* g = DexType::make_type("G");
  auto* h = DexType::make_type("H");
  std::vector<DexField*> no_fields{};
  std::vector<DexType*> interfaces_a{a};
  std::vector<DexType*> no_interfaces{};
  std::vector<DexType*> interfaces_e{e};
  auto* interface_a =
      create_class(a, obj_t, no_fields, ACC_PUBLIC | ACC_INTERFACE);
  create_method(interface_a, "method", ACC_PUBLIC | ACC_INTERFACE);
  auto* cls_b = create_class(b, obj_t, interfaces_a, no_fields, ACC_PUBLIC);
  create_method(cls_b, "method", ACC_PUBLIC);
  create_method(cls_b, "surprise", ACC_PUBLIC | ACC_STATIC, /* concrete */ true,
                /* is_virtual */ false);
  auto* cls_c = create_class(c, b, interfaces_a, no_fields, ACC_PUBLIC);
  create_method(cls_c, "method", ACC_PUBLIC, /* concrete */ false);
  create_method(cls_c, "surprise", ACC_PUBLIC);
  auto* cls_d = create_class(d, c, interfaces_a, no_fields, ACC_PUBLIC);
  create_method(cls_d, "method", ACC_PUBLIC);

  auto* interface_e =
      create_class(e, obj_t, no_fields, ACC_PUBLIC | ACC_INTERFACE);
  create_method(interface_e, "method", ACC_PUBLIC | ACC_INTERFACE);
  auto* cls_f = create_class(f, obj_t, interfaces_e, no_fields,
                             ACC_PUBLIC | ACC_ABSTRACT);
  create_method(cls_f, "method", ACC_PUBLIC, /* concrete */ false);
  auto* cls_g =
      create_class(g, f, no_interfaces, no_fields, ACC_PUBLIC | ACC_ABSTRACT);
  create_method(cls_g, "method", ACC_PUBLIC, /* concrete */ false);
  auto* cls_h = create_class(h, g, no_interfaces, no_fields, ACC_PUBLIC);
  create_method(cls_h, "method", ACC_PUBLIC);
}

class ResolverTest : public RedexTest {};

TEST_F(ResolverTest, ResolveField) {
  create_field_scope();

  // different cases for int A.f1
  DexFieldRef* fdef =
      DexField::get_field(DexType::get_type("A"), DexString::get_string("f1"),
                          DexType::get_type("I"));
  EXPECT_TRUE(fdef != nullptr && fdef->is_def());
  DexFieldRef* fref =
      make_field_ref(DexType::get_type("A"), "f1", DexType::get_type("I"));
  EXPECT_TRUE(fdef->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == fdef);
  EXPECT_TRUE(resolve_field(DexType::get_type("A"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("D"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("B"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Instance) == fdef);
  EXPECT_TRUE(resolve_field(DexType::get_type("B"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("C"),
                            DexString::get_string("f1"),
                            DexType::get_type("I")) == fdef);
  EXPECT_TRUE(resolve_field(DexType::get_type("C"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Static) == nullptr);
  fref = make_field_ref(DexType::get_type("B"), "f1", DexType::get_type("I"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == nullptr);
  fref = make_field_ref(DexType::get_type("C"), "f1", DexType::get_type("I"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == nullptr);

  // different cases for static String B.f2
  fdef =
      DexField::get_field(DexType::get_type("B"), DexString::get_string("f2"),
                          DexType::get_type("Ljava/lang/String;"));
  EXPECT_TRUE(fdef != nullptr && fdef->is_def());
  fref = make_field_ref(DexType::get_type("A"), "f2",
                        DexType::get_type("Ljava/lang/String;"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == nullptr);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == nullptr);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == nullptr);
  fref = make_field_ref(DexType::get_type("B"), "f2",
                        DexType::get_type("Ljava/lang/String;"));
  EXPECT_TRUE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == fdef);
  fref = make_field_ref(DexType::get_type("C"), "f2",
                        DexType::get_type("Ljava/lang/String;"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == nullptr);

  // different cases for D.f
  fdef = DexField::get_field(DexType::get_type("D"), DexString::get_string("f"),
                             DexType::get_type("A"));
  EXPECT_TRUE(fdef != nullptr && fdef->is_def());
  EXPECT_TRUE(resolve_field(fdef) == fdef);
  EXPECT_TRUE(resolve_field(fdef, FieldSearch::Instance) == fdef);

  // interface final field
  fdef = DexField::get_field(DexType::get_type("Intf"),
                             DexString::get_string("fin_f"),
                             DexType::get_type("I"));
  EXPECT_TRUE(fdef != nullptr && fdef->is_def());
  EXPECT_TRUE(resolve_field(fdef) == fdef);
  EXPECT_TRUE(resolve_field(fdef, FieldSearch::Static) == fdef);
  fref =
      make_field_ref(DexType::get_type("B"), "fin_f", DexType::get_type("I"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == nullptr);
  fref =
      make_field_ref(DexType::get_type("C"), "fin_f", DexType::get_type("I"));
  EXPECT_FALSE(fref->is_def());
  EXPECT_TRUE(resolve_field(fref) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Static) == fdef);
  EXPECT_TRUE(resolve_field(fref, FieldSearch::Instance) == nullptr);

  // random non existent field
  fdef =
      DexField::make_field(DexType::get_type("U"), DexString::get_string("f"),
                           DexType::get_type("I"));
  EXPECT_FALSE(fdef->is_def());
  EXPECT_TRUE(resolve_field(fdef) == nullptr);
  EXPECT_TRUE(resolve_field(fdef, FieldSearch::Instance) == nullptr);
  EXPECT_TRUE(resolve_field(fdef, FieldSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("E"),
                            DexString::get_string("f1"),
                            DexType::get_type("I"),
                            FieldSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("E"),
                            DexString::get_string("f1"),
                            DexType::get_type("Ljava/lang/String;"),
                            FieldSearch::Instance) == nullptr);
  EXPECT_TRUE(resolve_field(DexType::get_type("E"),
                            DexString::get_string("f1"),
                            DexType::get_type("I")) == nullptr);
}

TEST_F(ResolverTest, ResolveMethod) {
  create_method_scope();

  auto* a_method = DexMethod::get_method("A.method:()V");
  EXPECT_TRUE(a_method != nullptr && a_method->is_def());

  auto* b_method = DexMethod::get_method("B.method:()V");
  EXPECT_TRUE(b_method != nullptr && b_method->is_def());
  auto* b_surprise = DexMethod::get_method("B.surprise:()V");
  EXPECT_TRUE(b_surprise != nullptr && b_surprise->is_def());

  auto* c_method = DexMethod::get_method("C.method:()V");
  EXPECT_TRUE(c_method != nullptr && !c_method->is_def());
  auto* c_surprise = DexMethod::get_method("C.surprise:()V");
  EXPECT_TRUE(c_surprise != nullptr && c_surprise->is_def());

  auto* d_method = DexMethod::get_method("D.method:()V");
  EXPECT_TRUE(d_method != nullptr && d_method->is_def());

  auto* a_method_def = a_method->as_def();
  auto* b_method_def = b_method->as_def();
  auto* c_surprise_def = c_surprise->as_def();
  auto* d_method_def = d_method->as_def();

  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Direct) ==
              a_method);
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Static) ==
              a_method);
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Virtual) ==
              a_method);
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Any) ==
              a_method);
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Interface) ==
              a_method);

  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Direct) ==
              b_method);
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Static) ==
              b_method);
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Virtual) ==
              b_method);
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Any) ==
              b_method);
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Interface) ==
              b_method);

  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Direct) ==
              nullptr);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Static) ==
              nullptr);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Virtual) ==
              b_method);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Any) ==
              b_method);

  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Direct) ==
              d_method);
  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Static) ==
              d_method);
  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Virtual) ==
              d_method);
  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Any) ==
              d_method);
  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Interface) ==
              d_method);

  // Super class of A doesn't have such method.
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Super,
                                        a_method_def) == nullptr);
  EXPECT_TRUE(
      resolve_method_deprecated(type_class(a_method->get_class()),
                                a_method->get_name(), a_method->get_proto(),
                                MethodSearch::Super, a_method_def) == nullptr);
  // A is an interface, B cannot use invoke-super on method def in A.
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Super,
                                        b_method_def) == nullptr);
  EXPECT_TRUE(
      resolve_method_deprecated(type_class(b_method->get_class()),
                                b_method->get_name(), b_method->get_proto(),
                                MethodSearch::Super, b_method_def) == nullptr);
  // Generally class in the method ref doesn't matter.
  EXPECT_TRUE(resolve_method_deprecated(a_method, MethodSearch::Super,
                                        d_method_def) == b_method);
  EXPECT_TRUE(
      resolve_method_deprecated(type_class(a_method->get_class()),
                                a_method->get_name(), a_method->get_proto(),
                                MethodSearch::Super, d_method_def) == b_method);
  EXPECT_TRUE(resolve_method_deprecated(b_method, MethodSearch::Super,
                                        d_method_def) == b_method);
  EXPECT_TRUE(
      resolve_method_deprecated(type_class(b_method->get_class()),
                                b_method->get_name(), b_method->get_proto(),
                                MethodSearch::Super, d_method_def) == b_method);
  EXPECT_TRUE(resolve_method_deprecated(d_method, MethodSearch::Super,
                                        d_method_def) == b_method);
  EXPECT_TRUE(
      resolve_method_deprecated(type_class(d_method->get_class()),
                                d_method->get_name(), d_method->get_proto(),
                                MethodSearch::Super, d_method_def) == b_method);
  // Super search doesn't consider static methods
  EXPECT_TRUE(resolve_method_deprecated(c_surprise, MethodSearch::Super,
                                        c_surprise_def) == nullptr);

  MethodRefCache ref_cache;
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Direct,
                                        ref_cache) == nullptr);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Static,
                                        ref_cache) == nullptr);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Virtual,
                                        ref_cache) == b_method);
  EXPECT_TRUE(resolve_method_deprecated(c_method, MethodSearch::Any,
                                        ref_cache) == b_method);

  auto* e_method = DexMethod::get_method("E.method:()V");
  EXPECT_TRUE(e_method != nullptr && e_method->is_def());

  auto* f_method = DexMethod::get_method("F.method:()V");
  EXPECT_TRUE(f_method != nullptr && !f_method->is_def());

  auto* g_method = DexMethod::get_method("G.method:()V");
  EXPECT_TRUE(g_method != nullptr && !g_method->is_def());

  auto* h_method = DexMethod::get_method("H.method:()V");
  EXPECT_TRUE(h_method != nullptr && h_method->is_def());

  EXPECT_TRUE(resolve_method_deprecated(e_method, MethodSearch::Direct) ==
              e_method);
  EXPECT_TRUE(resolve_method_deprecated(h_method, MethodSearch::Virtual) ==
              h_method);
  EXPECT_TRUE(resolve_method_deprecated(h_method, MethodSearch::Any) ==
              h_method);
  EXPECT_TRUE(resolve_method_deprecated(f_method, MethodSearch::Virtual) ==
              nullptr);
  EXPECT_TRUE(resolve_method_deprecated(g_method, MethodSearch::Virtual) ==
              nullptr);
  EXPECT_TRUE(resolve_method_deprecated(
                  f_method, MethodSearch::InterfaceVirtual) == e_method);
  EXPECT_TRUE(resolve_method_deprecated(
                  g_method, MethodSearch::InterfaceVirtual) == e_method);
}

namespace {

// `LBase;` declares `x` of `base_access`, and its subclass `LChild;` declares
// a field of the same name and type, `x` of `child_access`.
void make_shadowing_fields(DexAccessFlags base_access,
                           DexAccessFlags child_access) {
  ClassCreator base(DexType::make_type("LBase;"));
  base.set_super(type::java_lang_Object());
  base.add_field(
      DexField::make_field("LBase;.x:I")->make_concrete(base_access));
  auto* base_cls = base.create();
  ClassCreator child(DexType::make_type("LChild;"));
  child.set_super(base_cls->get_type());
  child.add_field(
      DexField::make_field("LChild;.x:I")->make_concrete(child_access));
  child.create();
}

DexField* resolve_handle_of_child_x(MethodHandleType type) {
  return resolve_field_handle(redex::make_method_handle(type, "LChild;.x:I"));
}

} // namespace

// A static handle of `LChild;.x` reaches the static `LBase;.x`, past the
// instance field that `LChild;` declares.
TEST_F(ResolverTest, ResolveFieldHandleSkipsInstanceFieldForStaticHandle) {
  make_shadowing_fields(ACC_PUBLIC | ACC_STATIC, ACC_PUBLIC);
  auto* base_x = DexField::get_field("LBase;.x:I")->as_def();
  auto* child_x = DexField::get_field("LChild;.x:I")->as_def();
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_STATIC_GET), base_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_STATIC_PUT), base_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_INSTANCE_GET),
            child_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_INSTANCE_PUT),
            child_x);
}

// An instance handle of `LChild;.x` reaches the instance field `LBase;.x`,
// past the static field that `LChild;` declares.
TEST_F(ResolverTest, ResolveFieldHandleSkipsStaticFieldForInstanceHandle) {
  make_shadowing_fields(ACC_PUBLIC, ACC_PUBLIC | ACC_STATIC);
  auto* base_x = DexField::get_field("LBase;.x:I")->as_def();
  auto* child_x = DexField::get_field("LChild;.x:I")->as_def();
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_INSTANCE_GET), base_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_INSTANCE_PUT), base_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_STATIC_GET), child_x);
  EXPECT_EQ(resolve_handle_of_child_x(METHOD_HANDLE_TYPE_STATIC_PUT), child_x);
}

TEST_F(ResolverTest, ResolveFieldHandleOfMethodHandle) {
  EXPECT_EQ(resolve_field_handle(redex::make_method_handle(
                METHOD_HANDLE_TYPE_INVOKE_STATIC, "LA;.m:()V")),
            nullptr);
}

namespace {

DexClass* make_handle_class(const char* name, const DexType* super) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(const_cast<DexType*>(super));
  return creator.create();
}

DexMethod* add_m(DexClass* cls) {
  auto* method = DexMethod::make_method(show(cls->get_type()) + ".m:()V")
                     ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  cls->add_method(method);
  return method;
}

// A static method of `cls`, which holds the handles.
DexMethod* add_holder(DexClass* cls) {
  auto* method =
      DexMethod::make_method(show(cls->get_type()) + ".hold:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  cls->add_method(method);
  return method;
}

DexMethodHandle direct_handle(const char* method) {
  return DexMethodHandle(METHOD_HANDLE_TYPE_INVOKE_DIRECT,
                         DexMethod::make_method(method));
}

} // namespace

// `LC;` extends `LB;`, which overrides `m` of `LA;`, which overrides `m` of
// `LG;`. ART runs an invoke-direct handle of a method that is not private held
// by `LC;` by taking `LC;`'s implementation, `LB;.m`, which Android 9 runs.
// Android 10 and later run it only when the named class declares it, and
// otherwise the named class's superclass's implementation.
TEST_F(ResolverTest, ResolveNonvirtualMethodHandle) {
  auto* g = make_handle_class("LG;", type::java_lang_Object());
  auto* g_m = add_m(g);
  auto* a = make_handle_class("LA;", g->get_type());
  add_m(a);
  auto* b = make_handle_class("LB;", a->get_type());
  auto* b_m = add_m(b);
  auto* c = make_handle_class("LC;", b->get_type());
  auto* holder = add_holder(c);

  // `LB;` declares `LB;.m`, so every version runs it.
  auto names_b = direct_handle("LB;.m:()V");
  EXPECT_EQ(resolve_method_handle(&names_b, holder), b_m);
  EXPECT_EQ(resolve_method_handle_callees(&names_b, holder),
            std::vector<DexMethod*>{b_m});
  // `LC;` inherits `LB;.m` from its superclass, so every version runs it.
  auto names_c = direct_handle("LC;.m:()V");
  EXPECT_EQ(resolve_method_handle(&names_c, holder), b_m);
  // `LA;` does not declare `LB;.m`: Android 10 and later run `LG;.m`.
  auto names_a = direct_handle("LA;.m:()V");
  EXPECT_EQ(resolve_method_handle(&names_a, holder), nullptr);
  EXPECT_EQ(resolve_method_handle_callees(&names_a, holder),
            (std::vector<DexMethod*>{b_m, g_m}));
  // `LG;`'s superclass has no `m`, so Android 10 and later take a vtable entry
  // of `Ljava/lang/Object;` that is not `m`.
  auto names_g = direct_handle("LG;.m:()V");
  EXPECT_EQ(resolve_method_handle(&names_g, holder), nullptr);
  EXPECT_EQ(resolve_method_handle_callees(&names_g, holder),
            std::vector<DexMethod*>{b_m});
}

// ART takes the vtable entry of the named method in the holder's class, which
// is not known to be that method when the holder does not inherit it.
TEST_F(ResolverTest, ResolveNonvirtualMethodHandleOfUnrelatedClass) {
  auto* a = make_handle_class("LA;", type::java_lang_Object());
  add_m(a);
  auto* d = make_handle_class("LD;", type::java_lang_Object());
  add_m(d);
  auto* holder = add_holder(d);

  auto names_a = direct_handle("LA;.m:()V");
  EXPECT_EQ(resolve_method_handle(&names_a, holder), nullptr);
  EXPECT_TRUE(resolve_method_handle_callees(&names_a, holder).empty());
}

// `Lp/B;.m` is package-private, so `Lq/C;.m` in another package cannot
// override it and takes a slot of its own. An invoke-direct handle of
// `Lp/B;.m` held by `Lp/D; extends Lq/C;` runs `Lp/B;.m`, the method in that
// slot, though a search by name and prototype from `Lp/D;` finds `Lq/C;.m`.
TEST_F(ResolverTest, ResolveNonvirtualMethodHandlePastPackagePrivateMethod) {
  auto add_package_private_m = [](DexClass* cls) {
    auto* method =
        DexMethod::make_method(show(cls->get_type()) + ".m:()V")
            ->make_concrete(DexAccessFlags(0), /* is_virtual */ true);
    cls->add_method(method);
    return method;
  };
  auto* b = make_handle_class("Lp/B;", type::java_lang_Object());
  auto* b_m = add_package_private_m(b);
  auto* c = make_handle_class("Lq/C;", b->get_type());
  auto* c_m = add_package_private_m(c);
  auto* d = make_handle_class("Lp/D;", c->get_type());
  auto* holder = add_holder(d);

  auto names_b = direct_handle("Lp/B;.m:()V");
  auto callees = resolve_method_handle_callees(&names_b, holder);
  EXPECT_NE(std::find(callees.begin(), callees.end(), b_m), callees.end());
  EXPECT_NE(resolve_method_handle(&names_b, holder), c_m);
}

namespace {

// Makes `name` with superclass `super` and a public virtual `m:()V`, unless
// `declares_m` is false.
DexClass* make_class_with_m(const char* name,
                            const DexType* super,
                            bool declares_m = true) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(const_cast<DexType*>(super));
  if (declares_m) {
    creator.add_method(DexMethod::make_method(std::string(name) + ".m:()V")
                           ->make_concrete(ACC_PUBLIC,
                                           std::unique_ptr<IRCode>(nullptr),
                                           /* is_virtual */ true));
  }
  return creator.create();
}

DexMethod* m_of(const char* cls) {
  return DexMethod::get_method(std::string(cls) + ".m:()V")->as_def();
}

} // namespace

// An invoke and a call through most method handles resolve to the method that
// they name, found by the invoke's or the handle's kind.
TEST_F(ResolverTest, ResolveCallOfInvokeAndHandle) {
  auto* a = make_class_with_m("LA;", type::java_lang_Object());
  make_class_with_m("LB;", a->get_type(), /* declares_m */ false);
  auto* b_m = DexMethod::make_method("LB;.m:()V");

  EXPECT_EQ(resolve_call(OPCODE_INVOKE_VIRTUAL, b_m, nullptr, nullptr),
            m_of("LA;"));
  auto* handle = redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_INSTANCE,
                                           "LB;.m:()V");
  EXPECT_EQ(resolve_call(OPCODE_INVOKE_VIRTUAL, b_m, handle, nullptr),
            m_of("LA;"));
}

// An invoke-direct handle of `A.m` held by `C extends B extends A`, where `B`
// overrides `m`, resolves to `A.m`, which ART checks access to, though it runs
// `B.m` on Android 9 and `A`'s superclass's method on Android 10 and later.
TEST_F(ResolverTest, ResolveCallOfInvokeDirectHandleIsNamedMethod) {
  auto* a = make_class_with_m("LA;", type::java_lang_Object());
  auto* b = make_class_with_m("LB;", a->get_type());
  auto* c = make_class_with_m("LC;", b->get_type(), /* declares_m */ false);
  auto* user = DexMethod::make_method("LC;.use:()V")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                   std::unique_ptr<IRCode>(nullptr),
                                   /* is_virtual */ false);
  c->add_method(user);
  auto* handle =
      redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_DIRECT, "LA;.m:()V");

  EXPECT_EQ(
      resolve_call(OPCODE_INVOKE_SUPER, handle->methodref(), handle, user),
      m_of("LA;"));
  EXPECT_EQ(resolve_method_handle(handle, user), nullptr);
}

namespace {

// Makes `type` with superclass `super` and interfaces `intfs`, an interface
// when `access` says so. `method_access` gives it a virtual `m:()V`:
// `ACC_PUBLIC` a concrete (for an interface, default) one, `kAbstract` an
// abstract one, `std::nullopt` none.
DexClass* make_class_with_intfs(
    const char* type,
    const DexType* super,
    const std::vector<const char*>& intfs,
    std::optional<DexAccessFlags> method_access = std::nullopt,
    DexAccessFlags access = ACC_PUBLIC) {
  ClassCreator creator(DexType::make_type(type));
  creator.set_super(const_cast<DexType*>(super));
  creator.set_access(access);
  for (const auto* intf : intfs) {
    creator.add_interface(DexType::make_type(intf));
  }
  if (method_access) {
    creator.add_method(DexMethod::make_method(std::string(type) + ".m:()V")
                           ->make_concrete(*method_access,
                                           /* is_virtual */ true));
  }
  return creator.create();
}

const DexAccessFlags kInterface = ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT;
const DexAccessFlags kAbstract = ACC_PUBLIC | ACC_ABSTRACT;

DexClass* make_interface(const char* type,
                         const std::vector<const char*>& intfs,
                         std::optional<DexAccessFlags> method_access) {
  return make_class_with_intfs(type, type::java_lang_Object(), intfs,
                               method_access, kInterface);
}

DexMethod* resolve_m(const DexClass* cls) {
  return resolve_virtual(cls, DexString::make_string("m"),
                         DexProto::make_proto("()V"));
}

} // namespace

TEST_F(ResolverTest, ResolveVirtualFindsDefaultMethod) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"});

  EXPECT_EQ(resolve_m(c), m_of("LI;"));
}

TEST_F(ResolverTest, ResolveVirtualFindsAbstractInterfaceMethod) {
  create_object_class();
  make_interface("LI;", {}, kAbstract);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"});

  EXPECT_EQ(resolve_m(c), m_of("LI;"));
}

// `Undefined` could declare `m()` itself: a default `m()` would conflict with
// `I.m()`, so the target is unknown.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedInterface) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(),
                                  {"LI;", "LUndefined;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

// `J` extends `Undefined`, which could declare a default `m()` that conflicts
// with `I.m()`.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedSuperInterface) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  make_interface("LJ;", {"LUndefined;"}, std::nullopt);
  auto* c =
      make_class_with_intfs("LC;", type::java_lang_Object(), {"LJ;", "LI;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

// `B` implements `Undefined`, which could declare a default `m()` that
// conflicts with `I.m()`.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedInterfaceOfSuperclass) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* b =
      make_class_with_intfs("LB;", type::java_lang_Object(), {"LUndefined;"});
  auto* c = make_class_with_intfs("LC;", b->get_type(), {"LI;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

// `J` extends `Undefined`. If `Undefined` extends `K`, the abstract `J.m()`
// hides `K.m()` and is the target; otherwise `K.m()` is.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedInterfaceBetweenCandidates) {
  create_object_class();
  make_interface("LK;", {}, ACC_PUBLIC);
  make_interface("LJ;", {"LUndefined;"}, kAbstract);
  auto* c =
      make_class_with_intfs("LC;", type::java_lang_Object(), {"LJ;", "LK;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

// As above, with `J` extending a defined `U` that extends `K`.
TEST_F(ResolverTest, ResolveVirtualFindsMoreSpecificCandidate) {
  create_object_class();
  make_interface("LK;", {}, ACC_PUBLIC);
  make_interface("LU;", {"LK;"}, std::nullopt);
  make_interface("LJ;", {"LU;"}, kAbstract);
  auto* c =
      make_class_with_intfs("LC;", type::java_lang_Object(), {"LJ;", "LK;"});

  EXPECT_EQ(resolve_m(c), m_of("LJ;"));
}

// A method of `I` overrides whatever `I`'s superinterfaces declare.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedInterfaceAboveMatch) {
  create_object_class();
  make_interface("LI;", {"LUndefined;"}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"});

  EXPECT_EQ(resolve_m(c), m_of("LI;"));
}

// `Undefined` could declare `m()`, and a class method takes precedence over
// interface methods.
TEST_F(ResolverTest, ResolveVirtualWithUndefinedSuperclass) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* c =
      make_class_with_intfs("LC;", DexType::make_type("LUndefined;"), {"LI;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

TEST_F(ResolverTest, ResolveVirtualFindsClassMethodBeforeUndefinedTypes) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* b = make_class_with_intfs("LB;", DexType::make_type("LUndefined;"),
                                  {"LUndefinedIntf;"}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", b->get_type(), {"LI;"});

  EXPECT_EQ(resolve_m(c), m_of("LB;"));
}

// `I.super.m()` from `C.m()`: `I` extends `J` and `K`, and `J` extends
// `Undefined`, which could declare a default `m()` that conflicts with
// `K.m()`.
TEST_F(ResolverTest, ResolveSuperOfInterfaceWithUndefinedSuperInterface) {
  create_object_class();
  make_interface("LK;", {}, ACC_PUBLIC);
  make_interface("LJ;", {"LUndefined;"}, std::nullopt);
  make_interface("LI;", {"LJ;", "LK;"}, std::nullopt);
  make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"}, ACC_PUBLIC);
  auto* ref = DexMethod::make_method("LI;.m:()V");

  EXPECT_EQ(resolve_method(ref, MethodSearch::Super, m_of("LC;")), nullptr);
}
