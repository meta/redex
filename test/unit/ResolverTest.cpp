/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "ClassHierarchy.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "DexClass.h"
#include "DexMethodHandle.h"
#include "DexUtil.h"
#include "IRInstruction.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Resolver.h"
#include "Show.h"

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
  create_object_class();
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

  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Direct) == a_method);
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Static) == a_method);
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Virtual) == a_method);
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Any) == a_method);
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Interface) == a_method);

  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Direct) == b_method);
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Static) == b_method);
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Virtual) == b_method);
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Any) == b_method);
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Interface) == b_method);

  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Direct) == nullptr);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Static) == nullptr);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Virtual) == b_method);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Any) == b_method);

  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Direct) == d_method);
  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Static) == d_method);
  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Virtual) == d_method);
  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Any) == d_method);
  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Interface) == d_method);

  // An invoke-super of an interface method resolves in that interface.
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Super, a_method_def) ==
              a_method);
  EXPECT_TRUE(resolve_method(type_class(a_method->get_class()),
                             a_method->get_name(), a_method->get_proto(),
                             MethodSearch::Super, a_method_def) == a_method);
  // The superclass of B, java.lang.Object, has no such method.
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Super, b_method_def) ==
              nullptr);
  EXPECT_TRUE(resolve_method(type_class(b_method->get_class()),
                             b_method->get_name(), b_method->get_proto(),
                             MethodSearch::Super, b_method_def) == nullptr);
  EXPECT_TRUE(resolve_method(a_method, MethodSearch::Super, d_method_def) ==
              a_method);
  EXPECT_TRUE(resolve_method(type_class(a_method->get_class()),
                             a_method->get_name(), a_method->get_proto(),
                             MethodSearch::Super, d_method_def) == a_method);
  // For a class method, the class in the method ref doesn't matter.
  EXPECT_TRUE(resolve_method(b_method, MethodSearch::Super, d_method_def) ==
              b_method);
  EXPECT_TRUE(resolve_method(type_class(b_method->get_class()),
                             b_method->get_name(), b_method->get_proto(),
                             MethodSearch::Super, d_method_def) == b_method);
  EXPECT_TRUE(resolve_method(d_method, MethodSearch::Super, d_method_def) ==
              b_method);
  EXPECT_TRUE(resolve_method(type_class(d_method->get_class()),
                             d_method->get_name(), d_method->get_proto(),
                             MethodSearch::Super, d_method_def) == b_method);
  // Super search doesn't consider static methods
  EXPECT_TRUE(resolve_method(c_surprise, MethodSearch::Super, c_surprise_def) ==
              nullptr);

  MethodRefCache ref_cache;
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Direct, ref_cache) ==
              nullptr);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Static, ref_cache) ==
              nullptr);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Virtual, ref_cache) ==
              b_method);
  EXPECT_TRUE(resolve_method(c_method, MethodSearch::Any, ref_cache) ==
              b_method);

  auto* e_method = DexMethod::get_method("E.method:()V");
  EXPECT_TRUE(e_method != nullptr && e_method->is_def());

  auto* f_method = DexMethod::get_method("F.method:()V");
  EXPECT_TRUE(f_method != nullptr && !f_method->is_def());

  auto* g_method = DexMethod::get_method("G.method:()V");
  EXPECT_TRUE(g_method != nullptr && !g_method->is_def());

  auto* h_method = DexMethod::get_method("H.method:()V");
  EXPECT_TRUE(h_method != nullptr && h_method->is_def());

  EXPECT_TRUE(resolve_method(e_method, MethodSearch::Direct) == e_method);
  EXPECT_TRUE(resolve_method(h_method, MethodSearch::Virtual) == h_method);
  EXPECT_TRUE(resolve_method(h_method, MethodSearch::Any) == h_method);
  // `F.method()` is declared only in the interface `E`.
  EXPECT_TRUE(resolve_method(f_method, MethodSearch::Virtual) == e_method);
  EXPECT_TRUE(resolve_method(g_method, MethodSearch::Virtual) == e_method);
}

/*
 * interface I0 { void m(); }
 * interface I1 extends I0 { void m(); }
 * interface I2 extends IMissing {}  // IMissing has no definition
 * class C implements I1
 * class D implements I2
 */
TEST_F(ResolverTest, FindMostSpecificInterfaceMethods) {
  create_object_class();
  auto* obj_t = type::java_lang_Object();
  std::vector<DexField*> no_fields{};
  auto* i0 = DexType::make_type("LI0;");
  auto* i1 = DexType::make_type("LI1;");
  auto* i2 = DexType::make_type("LI2;");
  auto* missing = DexType::make_type("LIMissing;");
  std::vector<DexType*> no_interfaces{};
  std::vector<DexType*> extends_i0{i0};
  std::vector<DexType*> extends_i1{i1};
  std::vector<DexType*> extends_missing{missing};
  std::vector<DexType*> extends_i2{i2};
  auto* cls_i0 = create_class(i0, obj_t, no_interfaces, no_fields,
                              ACC_PUBLIC | ACC_INTERFACE);
  auto* m0 = create_method(cls_i0, "m", ACC_PUBLIC | ACC_ABSTRACT);
  auto* cls_i1 = create_class(i1, obj_t, extends_i0, no_fields,
                              ACC_PUBLIC | ACC_INTERFACE);
  auto* m1 = create_method(cls_i1, "m", ACC_PUBLIC | ACC_ABSTRACT);
  create_class(i2, obj_t, extends_missing, no_fields,
               ACC_PUBLIC | ACC_INTERFACE);
  auto* cls_c =
      create_class(DexType::make_type("LC;"), obj_t, extends_i1, no_fields);
  auto* cls_d =
      create_class(DexType::make_type("LD;"), obj_t, extends_i2, no_fields);
  const auto* name = m0->get_name();
  const auto* proto = m0->get_proto();

  // I1's method is more specific than I0's.
  auto all = find_most_specific_interface_methods(
      cls_c, name, proto, /* walk_through_super */ true,
      [](const DexMethod*) { return true; });
  ASSERT_TRUE(all);
  EXPECT_EQ(*all, std::vector<DexMethod*>{m1->as_def()});

  // When I1's method is not accepted, the search goes on into I0.
  auto only_i0 = find_most_specific_interface_methods(
      cls_c, name, proto, /* walk_through_super */ true,
      [&](const DexMethod* m) { return m == m0; });
  ASSERT_TRUE(only_i0);
  EXPECT_EQ(*only_i0, std::vector<DexMethod*>{m0->as_def()});

  // A missing interface leaves the answer unknown.
  EXPECT_FALSE(find_most_specific_interface_methods(
      cls_d, name, proto, /* walk_through_super */ true,
      [](const DexMethod*) { return true; }));
}

TEST_F(ResolverTest, HasSignatureCollision) {
  auto* string_proto = DexProto::make_proto(type::java_lang_String(),
                                            DexTypeList::make_type_list({}));
  auto add_method = [](ClassCreator& creator, const std::string& signature,
                       DexAccessFlags access, bool is_virtual) {
    auto* method =
        DexMethod::make_method(signature)->make_concrete(access, is_virtual);
    creator.add_method(method);
    return method;
  };
  auto make_interface = [&](const char* name, const char* method_name,
                            DexAccessFlags access,
                            const std::vector<DexClass*>& super_intfs) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    for (auto* super_intf : super_intfs) {
      creator.add_interface(super_intf->get_type());
    }
    add_method(creator,
               std::string(name) + "." + method_name + ":()Ljava/lang/String;",
               access, true);
    return creator.create();
  };
  const auto abstract = ACC_PUBLIC | ACC_ABSTRACT;
  // `I` extends `I2`, which extends `I3` with a default method.
  auto* deep_intf = make_interface("LI3;", "from_deep_default", ACC_PUBLIC, {});
  auto* middle_intf =
      make_interface("LI2;", "from_middle_interface", abstract, {deep_intf});
  auto* intf = make_interface("LI;", "from_interface", abstract, {middle_intf});
  // `Base` implements `J` without declaring its method.
  auto* super_intf =
      make_interface("LJ;", "from_super_interface", abstract, {});
  // The subclass `D` implements `K`, which extends `K2`.
  auto* sub_super_intf =
      make_interface("LK2;", "from_subclass_super_interface", abstract, {});
  auto* sub_intf = make_interface("LK;", "from_subclass_interface", abstract,
                                  {sub_super_intf});

  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_interface(super_intf->get_type());
  add_method(base_creator, "LBase;.inherited_static:()Ljava/lang/String;",
             ACC_PUBLIC | ACC_STATIC, false);
  add_method(base_creator, "LBase;.inherited_virtual:()Ljava/lang/String;",
             ACC_PUBLIC, true);
  add_method(base_creator, "LBase;.static_hidden:()Ljava/lang/String;",
             ACC_PUBLIC | ACC_STATIC, false);
  auto* base = base_creator.create();

  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(base->get_type());
  creator.add_interface(intf->get_type());
  auto add_candidate = [&](const std::string& name) {
    return add_method(creator, "LC;." + name + ":()Ljava/lang/Object;",
                      ACC_PUBLIC, true);
  };
  auto add_static_candidate = [&](const std::string& name) {
    return add_method(creator, "LC;." + name + ":()Ljava/lang/Object;",
                      ACC_PUBLIC | ACC_STATIC, false);
  };
  auto* no_collision = add_candidate("no_collision");
  auto* own = add_candidate("own");
  add_method(creator, "LC;.own:()Ljava/lang/String;", ACC_PUBLIC | ACC_STATIC,
             false);
  auto* interned = add_candidate("interned");
  DexMethod::make_method("LC;.interned:()Ljava/lang/String;");
  auto* inherited_static = add_candidate("inherited_static");
  auto* inherited_virtual = add_candidate("inherited_virtual");
  auto* from_interface = add_candidate("from_interface");
  auto* from_super_interface = add_candidate("from_super_interface");
  auto* in_subclass = add_candidate("in_subclass");
  auto* referenced_on_subclass = add_candidate("referenced_on_subclass");
  auto* from_subclass_interface = add_candidate("from_subclass_interface");
  auto* from_middle_interface = add_candidate("from_middle_interface");
  auto* from_deep_default = add_candidate("from_deep_default");
  auto* from_subclass_super_interface =
      add_candidate("from_subclass_super_interface");
  auto* static_own = add_static_candidate("static_own");
  add_method(creator, "LC;.static_own:()Ljava/lang/String;",
             ACC_PUBLIC | ACC_STATIC, false);
  auto* static_hidden = add_static_candidate("static_hidden");
  auto* static_in_subclass = add_static_candidate("static_in_subclass");
  auto* cls = creator.create();

  ClassCreator sub_creator(DexType::make_type("LD;"));
  sub_creator.set_super(cls->get_type());
  sub_creator.add_interface(sub_intf->get_type());
  add_method(sub_creator, "LD;.in_subclass:()Ljava/lang/String;", ACC_PUBLIC,
             true);
  add_method(sub_creator, "LD;.static_in_subclass:()Ljava/lang/String;",
             ACC_PUBLIC, true);
  auto* sub = sub_creator.create();
  DexMethod::make_method("LD;.referenced_on_subclass:()Ljava/lang/String;");

  // Interface methods: `Impl` implements `L` and declares the new signature;
  // `Derived` implements `L` and inherits it from `Unrelated`.
  ClassCreator l_creator(DexType::make_type("LL;"));
  l_creator.set_super(type::java_lang_Object());
  l_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* in_implementor = add_method(
      l_creator, "LL;.in_implementor:()Ljava/lang/Object;", abstract, true);
  auto* inherited_by_implementor =
      add_method(l_creator, "LL;.inherited_by_implementor:()Ljava/lang/Object;",
                 abstract, true);
  auto* l_intf = l_creator.create();
  // `N` extends `M`, which declares the new signature; `N` has no implementor.
  auto* m_intf = make_interface("LM;", "from_super_of_interface", abstract, {});
  ClassCreator n_creator(DexType::make_type("LN;"));
  n_creator.set_super(type::java_lang_Object());
  n_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  n_creator.add_interface(m_intf->get_type());
  auto* from_super_of_interface =
      add_method(n_creator, "LN;.from_super_of_interface:()Ljava/lang/Object;",
                 abstract, true);
  auto* n_intf = n_creator.create();
  // `Q` extends `P` and declares the new signature.
  ClassCreator p_creator(DexType::make_type("LP;"));
  p_creator.set_super(type::java_lang_Object());
  p_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* in_subinterface = add_method(
      p_creator, "LP;.in_subinterface:()Ljava/lang/Object;", abstract, true);
  auto* p_intf = p_creator.create();
  auto* q_intf = make_interface("LQ;", "in_subinterface", abstract, {p_intf});
  ClassCreator impl_creator(DexType::make_type("LImpl;"));
  impl_creator.set_super(type::java_lang_Object());
  impl_creator.add_interface(l_intf->get_type());
  add_method(impl_creator, "LImpl;.in_implementor:()Ljava/lang/String;",
             ACC_PUBLIC, true);
  auto* impl = impl_creator.create();
  ClassCreator unrelated_creator(DexType::make_type("LUnrelated;"));
  unrelated_creator.set_super(type::java_lang_Object());
  add_method(unrelated_creator,
             "LUnrelated;.inherited_by_implementor:()Ljava/lang/String;",
             ACC_PUBLIC, true);
  auto* unrelated = unrelated_creator.create();
  ClassCreator derived_creator(DexType::make_type("LDerived;"));
  derived_creator.set_super(unrelated->get_type());
  derived_creator.add_interface(l_intf->get_type());
  auto* derived = derived_creator.create();

  SubtypeMaps subtype_maps =
      build_subtype_maps({base, cls, sub, l_intf, n_intf, p_intf, q_intf, impl,
                          unrelated, derived});

  EXPECT_FALSE(
      has_signature_collision(subtype_maps, no_collision, string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, own, string_proto));
  // A reference on the method's own class holds the key it would take.
  EXPECT_TRUE(has_signature_collision(subtype_maps, interned, string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, inherited_static, string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, inherited_virtual, string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, from_interface, string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, from_super_interface,
                                      string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, in_subclass, string_proto));
  // References are resolved to their definitions, so a reference that no
  // definition backs does not count.
  EXPECT_FALSE(has_signature_collision(subtype_maps, referenced_on_subclass,
                                       string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, from_subclass_interface,
                                      string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, from_middle_interface,
                                      string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, from_deep_default, string_proto));
  EXPECT_TRUE(has_signature_collision(
      subtype_maps, from_subclass_super_interface, string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, in_implementor, string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, inherited_by_implementor,
                                      string_proto));
  EXPECT_TRUE(has_signature_collision(subtype_maps, from_super_of_interface,
                                      string_proto));
  EXPECT_TRUE(
      has_signature_collision(subtype_maps, in_subinterface, string_proto));
  // Static methods are not inherited, so only their own class counts.
  EXPECT_TRUE(has_signature_collision(subtype_maps, static_own, string_proto));
  EXPECT_FALSE(
      has_signature_collision(subtype_maps, static_hidden, string_proto));
  EXPECT_FALSE(
      has_signature_collision(subtype_maps, static_in_subclass, string_proto));
}

TEST_F(ResolverTest, HasSignatureCollisionForConstructors) {
  // `Sub.<init>(I)` taking `(Impl)` collides only with a constructor of `Sub`
  // itself, not with the ones of its superclass and subclass.
  auto make_class = [](const char* name, DexType* super,
                       const std::vector<const char*>& ctors) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    for (const auto* ctor : ctors) {
      creator.add_method(
          DexMethod::make_method(std::string(name) + ".<init>:" + ctor)
              ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, false));
    }
    return creator.create();
  };
  auto* base = make_class("LBase;", type::java_lang_Object(), {"(LImpl;)V"});
  auto* sub = make_class("LSub;", base->get_type(), {"(LI;)V"});
  auto* subsub = make_class("LSubSub;", sub->get_type(), {"(LImpl;)V"});
  auto* other =
      make_class("LOther;", type::java_lang_Object(), {"(LI;)V", "(LImpl;)V"});
  SubtypeMaps subtype_maps = build_subtype_maps({base, sub, subsub, other});
  auto* impl_proto = DexProto::make_proto(
      type::_void(),
      DexTypeList::make_type_list({DexType::make_type("LImpl;")}));

  EXPECT_FALSE(has_signature_collision(
      subtype_maps, sub->get_dmethods().front(), impl_proto));
  auto* other_ctor = DexMethod::get_method("LOther;.<init>:(LI;)V")->as_def();
  EXPECT_TRUE(has_signature_collision(subtype_maps, other_ctor, impl_proto));
}

TEST_F(ResolverTest, HasSignatureCollisionWithUndefinedInterface) {
  // `C` implements `Undefined`, which has no definition.
  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  creator.add_interface(DexType::make_type("LUndefined;"));
  auto* method = DexMethod::make_method("LC;.m:()Ljava/lang/Object;")
                     ->make_concrete(ACC_PUBLIC, true);
  creator.add_method(method);
  auto* cls = creator.create();
  auto* string_proto = DexProto::make_proto(type::java_lang_String(),
                                            DexTypeList::make_type_list({}));

  EXPECT_FALSE(
      has_signature_collision(build_subtype_maps({cls}), method, string_proto));
}

namespace {

DexClass* make_class(const char* name,
                     DexAccessFlags access,
                     const char* super = nullptr,
                     const char* intf = nullptr) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_access(access);
  creator.set_super(super == nullptr ? type::java_lang_Object()
                                     : DexType::make_type(super));
  if (intf != nullptr) {
    creator.add_interface(DexType::make_type(intf));
  }
  return creator.create();
}

DexMethod* add_method(DexClass* cls, const char* name) {
  auto* method =
      DexMethod::make_method(show(cls->get_type()) + "." + name + ":()V")
          ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  cls->add_method(method);
  return method;
}

} // namespace

// class S { public void m() {} }
// invoke-interface S.m()V, as in code compiled against a version of S that was
// an interface: the verifier accepts it, and it throws when it runs.
TEST_F(ResolverTest, ResolveInterfaceMethodOfClass) {
  create_object_class();
  auto* s = make_class("LS;", ACC_PUBLIC);
  add_method(s, "m");

  const auto* name = DexString::make_string("m");
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  EXPECT_EQ(resolve_method(s, name, proto, MethodSearch::Interface), nullptr);
  EXPECT_EQ(resolve_interface_method(s, name, proto), nullptr);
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

DexMethod* m_of(const DexClass* cls) { return m_of(cls->get_name()->c_str()); }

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

template <typename Named>
std::set<std::string> indirectly_named_types(const Named& named) {
  std::set<std::string> types;
  for_each_indirectly_named_type(
      named, [&](const DexType* type) { types.insert(show(type)); });
  return types;
}

} // namespace

TEST_F(ResolverTest, ForEachIndirectlyNamedType) {
  using Types = std::set<std::string>;

  IRInstruction handle(OPCODE_CONST_METHOD_HANDLE);
  handle.set_methodhandle(redex::make_method_handle(
      METHOD_HANDLE_TYPE_INVOKE_INSTANCE, "LA;.m:([[LB;)LC;"));
  EXPECT_EQ(indirectly_named_types(&handle), (Types{"LA;", "[[LB;", "LC;"}));

  IRInstruction field_handle(OPCODE_CONST_METHOD_HANDLE);
  field_handle.set_methodhandle(
      redex::make_method_handle(METHOD_HANDLE_TYPE_INSTANCE_GET, "LA;.f:LB;"));
  EXPECT_EQ(indirectly_named_types(&field_handle), (Types{"LA;", "LB;"}));

  IRInstruction method_type(OPCODE_CONST_METHOD_TYPE);
  method_type.set_proto(DexProto::make_proto("(LD;)[LE;"));
  EXPECT_EQ(indirectly_named_types(&method_type), (Types{"LD;", "[LE;"}));

  std::vector<std::unique_ptr<DexEncodedValue>> args;
  args.push_back(
      std::make_unique<DexEncodedValueType>(DexType::make_type("LF;")));
  IRInstruction invoke_custom(OPCODE_INVOKE_CUSTOM);
  invoke_custom.set_callsite(
      redex::make_callsite("run", "(LG;)V", std::move(args)));
  auto custom_types = indirectly_named_types(&invoke_custom);
  EXPECT_TRUE(custom_types.contains("LF;"));
  EXPECT_TRUE(custom_types.contains("LG;"));

  // Type, field and method operands are not named indirectly.
  IRInstruction const_class(OPCODE_CONST_CLASS);
  const_class.set_type(DexType::make_type("LA;"));
  EXPECT_TRUE(indirectly_named_types(&const_class).empty());
  IRInstruction iget(OPCODE_IGET_OBJECT);
  iget.set_field(DexField::make_field("LA;.f:LB;"));
  EXPECT_TRUE(indirectly_named_types(&iget).empty());
  IRInstruction invoke(OPCODE_INVOKE_STATIC);
  invoke.set_method(DexMethod::make_method("LA;.s:(LB;)V"));
  EXPECT_TRUE(indirectly_named_types(&invoke).empty());

  // A value outside code, here an array, names the same types inside its
  // method handles and method types, but not as a type value.
  auto* elements = new DexEncodedValueArray::Storage();
  elements->push_back(
      std::make_unique<DexEncodedValueMethodHandle>(redex::make_method_handle(
          METHOD_HANDLE_TYPE_INVOKE_INSTANCE, "LA;.m:([[LB;)LC;")));
  elements->push_back(std::make_unique<DexEncodedValueMethodHandle>(
      redex::make_method_handle(METHOD_HANDLE_TYPE_INSTANCE_GET, "LH;.f:LI;")));
  elements->push_back(std::make_unique<DexEncodedValueMethodType>(
      DexProto::make_proto("(LD;)[LE;")));
  elements->push_back(
      std::make_unique<DexEncodedValueType>(DexType::make_type("LF;")));
  DexEncodedValueArray array(elements);
  EXPECT_EQ(indirectly_named_types(array),
            (Types{"LA;", "[[LB;", "LC;", "LH;", "LI;", "LD;", "[LE;"}));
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

// The call throws an IncompatibleClassChangeError at runtime.
TEST_F(ResolverTest, ResolveVirtualWithConflictingDefaultMethods) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  make_interface("LJ;", {}, ACC_PUBLIC);
  auto* c =
      make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;", "LJ;"});

  EXPECT_EQ(resolve_m(c), nullptr);
}

// An abstract method of an unrelated interface does not hide a default method.
TEST_F(ResolverTest, ResolveVirtualToDefaultBesideAbstractMethod) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  make_interface("LJ;", {}, kAbstract);
  auto* c =
      make_class_with_intfs("LC;", type::java_lang_Object(), {"LJ;", "LI;"});

  EXPECT_EQ(resolve_m(c), m_of("LI;"));
}

// `I.super.m()` from `C` with an abstract `I.m()` throws an AbstractMethodError
// at runtime, like an invoke-super of an abstract class method.
TEST_F(ResolverTest, ResolveSuperOfAbstractInterfaceMethod) {
  create_object_class();
  make_interface("LI;", {}, kAbstract);
  make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"}, ACC_PUBLIC);

  EXPECT_EQ(resolve_method(DexMethod::get_method("LI;.m:()V"),
                           MethodSearch::Super, m_of("LC;")),
            m_of("LI;"));
}

namespace {

std::vector<DexMethod*> possible_call_targets(const Scope& scope,
                                              DexMethodRef* ref) {
  std::vector<DexMethod*> methods;
  PossibleCallTargets(scope).for_each(
      ref, MethodSearch::Virtual, resolve_method(ref, MethodSearch::Virtual),
      [&](DexMethod* method) { methods.push_back(method); });
  return methods;
}

// Like `make_interface`, but the interface is external.
DexClass* create_external_interface(const char* type,
                                    const std::vector<const char*>& intfs,
                                    std::optional<DexAccessFlags> m_access) {
  ClassCreator creator(DexType::make_type(type));
  creator.set_super(type::java_lang_Object());
  creator.set_access(kInterface);
  creator.set_external();
  for (const auto* intf : intfs) {
    creator.add_interface(DexType::make_type(intf));
  }
  if (m_access) {
    auto* m = dynamic_cast<DexMethod*>(
        DexMethod::make_method(std::string(type) + ".m:()V"));
    m->set_access(*m_access);
    m->set_virtual(true);
    m->set_external();
    creator.add_method(m);
  }
  return creator.create();
}

} // namespace

// `Missing` could override `I.m()`, so `c.m()` resolves to nullptr, but it may
// still run `I.m()`.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetInSuperinterface) {
  create_object_class();
  auto* i = make_interface("LI;", {}, ACC_PUBLIC);
  auto* j = make_interface("LJ;", {"LI;", "LMissing;"}, std::nullopt);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(), {"LJ;"});
  auto* ref = DexMethod::make_method("LC;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({i, j, c}, ref),
            std::vector<DexMethod*>{m_of(i)});
}

// `Base` declares no `m()` and `Missing` has no definition, so `b.m()`
// resolves to nullptr, but it runs `Sub.m()` for a `Sub`.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetInSubclass) {
  create_object_class();
  auto* base =
      make_class_with_intfs("LBase;", DexType::make_type("LMissing;"), {});
  auto* sub = make_class_with_intfs("LSub;", base->get_type(), {}, ACC_PUBLIC);
  auto* ref = DexMethod::make_method("LBase;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({base, sub}, ref),
            std::vector<DexMethod*>{m_of(sub)});
}

// `Other.m()` has the name and proto of `b.m()`, but a `Base` is never an
// `Other`: `Base` is a class of the program, and a type missing from the input
// is not its subtype. Exercises L10.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetSkipUnrelatedClasses) {
  create_object_class();
  auto* base =
      make_class_with_intfs("LBase;", DexType::make_type("LMissing;"), {});
  auto* sub = make_class_with_intfs("LSub;", base->get_type(), {}, ACC_PUBLIC);
  auto* other = make_class_with_intfs("LOther;", type::java_lang_Object(), {},
                                      ACC_PUBLIC);
  auto* ref = DexMethod::make_method("LBase;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({base, sub, other}, ref),
            std::vector<DexMethod*>{m_of(sub)});
}

// class Base extends Missing {}
// interface I { default void m() {} }
// class Sub extends Base implements I {}
// `b.m()` runs `I.m()` on a `Sub` unless `Missing` declares `m()`, although `I`
// is neither a subtype nor a supertype of `Base`.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetInheritedBySubclass) {
  create_object_class();
  auto* base =
      make_class_with_intfs("LBase;", DexType::make_type("LMissing;"), {});
  auto* i = make_interface("LI;", {}, ACC_PUBLIC);
  auto* sub = make_class_with_intfs("LSub;", base->get_type(), {"LI;"});
  auto* other = make_class_with_intfs("LOther;", type::java_lang_Object(), {},
                                      ACC_PUBLIC);
  auto* ref = DexMethod::make_method("LBase;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({base, i, sub, other}, ref),
            std::vector<DexMethod*>{m_of(i)});
}

// `c.m()` resolves to `I.m()`, so `D.m()`, which has the same name and proto,
// is not a target.
TEST_F(ResolverTest, PossibleCallTargetsOfResolvedCall) {
  create_object_class();
  auto* i = make_interface("LI;", {}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", type::java_lang_Object(), {"LI;"});
  auto* d =
      make_class_with_intfs("LD;", type::java_lang_Object(), {}, ACC_PUBLIC);

  EXPECT_EQ(
      possible_call_targets({i, c, d}, DexMethod::make_method("LC;.m:()V")),
      std::vector<DexMethod*>{m_of(i)});
}

// `m.m()` on a `Missing m = new Sub()` names a class missing from the input,
// but runs `Sub.m()`.
TEST_F(ResolverTest, PossibleCallTargetsOfCallThroughUndefinedClass) {
  create_object_class();
  auto* sub = make_class_with_intfs("LSub;", DexType::make_type("LMissing;"),
                                    {}, ACC_PUBLIC);

  EXPECT_EQ(
      possible_call_targets({sub}, DexMethod::make_method("LMissing;.m:()V")),
      std::vector<DexMethod*>{m_of(sub)});
}

namespace {

// Adds `String getId()` to `cls`.
DexMethod* add_get_id(DexClass* cls) {
  auto* method = DexMethod::make_method(std::string(cls->get_name()->str()) +
                                        ".getId:()Ljava/lang/String;")
                     ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  cls->add_method(method);
  return method;
}

} // namespace

// `icon.getId()` on a `Missing icon` runs `C.getId()` for a `C`, but never
// `Unrelated.getId()`: a type missing from the input is not a subtype of
// `Unrelated`, and `Unrelated` is not a subtype of `Missing`.
// Exercises L10.
TEST_F(ResolverTest, PossibleCallTargetsOfCallThroughMissingClass) {
  create_object_class();
  auto* c = make_class_with_intfs("LC;", DexType::make_type("LMissing;"), {});
  auto* c_get_id = add_get_id(c);
  auto* unrelated =
      make_class_with_intfs("LUnrelated;", type::java_lang_Object(), {});
  add_get_id(unrelated);
  auto* ref = DexMethod::make_method("LMissing;.getId:()Ljava/lang/String;");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({c, unrelated}, ref),
            std::vector<DexMethod*>{c_get_id});
}

// class Base extends Other {} // Other is not in the input either
// class C extends Base { String getId() }
// `icon.getId()` on a `Missing icon` may run `C.getId()`, since `Other` may
// extend `Missing`, but never `Unrelated.getId()`.
TEST_F(ResolverTest,
       PossibleCallTargetsOfCallThroughMissingClassWithUndefinedSupertype) {
  create_object_class();
  auto* base =
      make_class_with_intfs("LBase;", DexType::make_type("LOther;"), {});
  auto* c = make_class_with_intfs("LC;", base->get_type(), {});
  auto* c_get_id = add_get_id(c);
  auto* unrelated =
      make_class_with_intfs("LUnrelated;", type::java_lang_Object(), {});
  add_get_id(unrelated);
  auto* ref = DexMethod::make_method("LMissing;.getId:()Ljava/lang/String;");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({base, c, unrelated}, ref),
            std::vector<DexMethod*>{c_get_id});
}

// class Task implements Runnable { String getId() }
// class SubTask extends LibraryTask { String getId() }
// `LibraryTask` is a library class that implements `Runnable`. A call to a
// `Runnable.getId()` that the library does not declare runs `Task.getId()` or
// `SubTask.getId()`, but never `Unrelated.getId()`.
TEST_F(ResolverTest, PossibleCallTargetsOfCallThroughLibraryInterface) {
  create_object_class();
  create_external_interface("Ljava/lang/Runnable;", {}, std::nullopt);
  ClassCreator library_task(DexType::make_type("LLibraryTask;"));
  library_task.set_super(type::java_lang_Object());
  library_task.add_interface(DexType::make_type("Ljava/lang/Runnable;"));
  library_task.set_external();
  library_task.create();
  auto* task = make_class_with_intfs("LTask;", type::java_lang_Object(),
                                     {"Ljava/lang/Runnable;"});
  auto* task_get_id = add_get_id(task);
  auto* sub_task = make_class_with_intfs(
      "LSubTask;", DexType::make_type("LLibraryTask;"), {});
  auto* sub_task_get_id = add_get_id(sub_task);
  auto* unrelated =
      make_class_with_intfs("LUnrelated;", type::java_lang_Object(), {});
  add_get_id(unrelated);
  auto* ref =
      DexMethod::make_method("Ljava/lang/Runnable;.getId:()Ljava/lang/String;");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Interface), nullptr);
  std::vector<DexMethod*> methods;
  Scope scope{task, sub_task, unrelated};
  PossibleCallTargets(scope).for_each(
      ref, MethodSearch::Interface, nullptr,
      [&](DexMethod* method) { methods.push_back(method); });
  std::vector<DexMethod*> expected{task_get_id, sub_task_get_id};
  std::sort(expected.begin(), expected.end(), compare_dexmethods);
  EXPECT_EQ(methods, expected);
}

// interface Library {} // external, declares no getId()
// class LibraryImpl implements Library { String getId() } // external
// class Sub extends LibraryImpl { String getId() }
// A scope may hold library classes, as Mariana Trench's does. A call to
// `Library.getId()` may run the external `LibraryImpl.getId()` or
// `Sub.getId()`.
TEST_F(ResolverTest, PossibleCallTargetsInExternalClassesOfScope) {
  create_object_class();
  auto* library = create_external_interface("LLibrary;", {}, std::nullopt);
  ClassCreator library_impl_creator(DexType::make_type("LLibraryImpl;"));
  library_impl_creator.set_super(type::java_lang_Object());
  library_impl_creator.add_interface(library->get_type());
  library_impl_creator.set_external();
  auto* library_impl_get_id = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LLibraryImpl;.getId:()Ljava/lang/String;"));
  library_impl_get_id->set_access(ACC_PUBLIC);
  library_impl_get_id->set_virtual(true);
  library_impl_get_id->set_external();
  library_impl_creator.add_method(library_impl_get_id);
  auto* library_impl = library_impl_creator.create();
  auto* sub = make_class_with_intfs("LSub;", library_impl->get_type(), {});
  auto* sub_get_id = add_get_id(sub);
  auto* ref = DexMethod::make_method("LLibrary;.getId:()Ljava/lang/String;");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Interface), nullptr);
  std::vector<DexMethod*> methods;
  Scope scope{library, library_impl, sub};
  PossibleCallTargets(scope).for_each(
      ref, MethodSearch::Interface, nullptr,
      [&](DexMethod* method) { methods.push_back(method); });
  std::vector<DexMethod*> expected{library_impl_get_id, sub_get_id};
  std::sort(expected.begin(), expected.end(), compare_dexmethods);
  EXPECT_EQ(methods, expected);
}

// `a.clone()` on an array runs `Object.clone()`, never a program method.
TEST_F(ResolverTest, PossibleCallTargetsOfArrayMethod) {
  create_object_class();
  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(DexMethod::make_method("LC;.clone:()Ljava/lang/Object;")
                         ->make_concrete(ACC_PUBLIC, /* is_virtual */ true));
  auto* c = creator.create();

  EXPECT_TRUE(possible_call_targets(
                  {c}, DexMethod::make_method("[I.clone:()Ljava/lang/Object;"))
                  .empty());
}

// `new Missing()` calls `Missing.<init>()`, which runs no method of the
// program, although `C.<init>()` has the same name and proto.
TEST_F(ResolverTest, PossibleCallTargetsOfDirectCallWithUnknownTarget) {
  create_object_class();
  ClassCreator creator(DexType::make_type("LC;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(DexMethod::make_method("LC;.<init>:()V")
                         ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                                         /* is_virtual */ false));
  auto* c = creator.create();
  auto* ref = DexMethod::make_method("LMissing;.<init>:()V");
  std::vector<DexMethod*> methods;

  Scope scope{c};
  PossibleCallTargets(scope).for_each(
      ref, MethodSearch::Direct, resolve_method(ref, MethodSearch::Direct),
      [&](DexMethod* method) { methods.push_back(method); });

  EXPECT_TRUE(methods.empty());
}

// class D extends Missing implements I {} // Missing is not in the input
// interface I { default void m() {} }
// `d.m()` resolves to nullptr, since `Missing` could declare `m()`, but it
// runs `I.m()` unless it does.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetInInterfaceOfClass) {
  create_object_class();
  auto* i = make_interface("LI;", {}, ACC_PUBLIC);
  auto* d =
      make_class_with_intfs("LD;", DexType::make_type("LMissing;"), {"LI;"});
  auto* other = make_class_with_intfs("LOther;", type::java_lang_Object(), {},
                                      ACC_PUBLIC);
  auto* ref = DexMethod::make_method("LD;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({i, d, other}, ref),
            std::vector<DexMethod*>{m_of(i)});
}

// `Sub.m()` is static and `Other.m()` private, so a call `b.m()` never
// dispatches to either, although they have its name and proto.
TEST_F(ResolverTest, PossibleCallTargetsOfUnknownTargetSkipNonVirtualMethods) {
  create_object_class();
  auto* base =
      make_class_with_intfs("LBase;", DexType::make_type("LMissing;"), {});
  auto make_sub = [&](const char* type, DexAccessFlags access) {
    ClassCreator creator(DexType::make_type(type));
    creator.set_super(base->get_type());
    creator.add_method(DexMethod::make_method(std::string(type) + ".m:()V")
                           ->make_concrete(access, /* is_virtual */ false));
    return creator.create();
  };
  auto* sub = make_sub("LSub;", ACC_PUBLIC | ACC_STATIC);
  auto* other = make_sub("LOther;", ACC_PRIVATE);
  auto* ref = DexMethod::make_method("LBase;.m:()V");

  ASSERT_EQ(resolve_method(ref, MethodSearch::Virtual), nullptr);
  EXPECT_EQ(possible_call_targets({base, sub, other}, ref),
            std::vector<DexMethod*>{});
}

TEST_F(ResolverTest, FindClassChainVmethodIgnoresInterfaces) {
  create_object_class();
  make_interface("LI;", {}, ACC_PUBLIC);
  auto* b =
      make_class_with_intfs("LB;", type::java_lang_Object(), {}, ACC_PUBLIC);
  auto* c = make_class_with_intfs("LC;", b->get_type(), {"LI;"});
  auto* d = make_class_with_intfs("LD;", type::java_lang_Object(), {"LI;"});
  const auto* name = DexString::make_string("m");

  EXPECT_EQ(find_class_chain_vmethod(c, name, DexProto::make_proto("()V")),
            m_of(b));
  EXPECT_EQ(find_class_chain_vmethod(d, name, DexProto::make_proto("()V")),
            nullptr);
}

namespace {

// Class `name` extends `super` and declares `m()` with `access`. The class is
// public so a subclass in another package can extend it.
DexClass* make_class_with_m(const char* name,
                            const DexType* super,
                            DexAccessFlags access) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(const_cast<DexType*>(super));
  creator.set_access(ACC_PUBLIC);
  creator.add_method(DexMethod::make_method(std::string(name) + ".m:()V")
                         ->make_concrete(access, /* is_virtual */ true));
  return creator.create();
}

} // namespace

// `q.C.m` does not override package-private `p.B.m`. On the same `q.C`
// receiver, calls that name those two methods run different methods.
TEST_F(ResolverTest,
       ResolveVirtualTargetDeclinesWhenPackagesPreventAnOverride) {
  create_object_class();
  auto* base =
      make_class_with_m("Lp/B;", type::java_lang_Object(), DexAccessFlags(0));
  auto* child = make_class_with_m("Lq/C;", base->get_type(), ACC_PUBLIC);
  const auto* name = DexString::make_string("m");
  const auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));

  EXPECT_EQ(resolve_virtual(child, name, proto), m_of("Lq/C;"));
  EXPECT_FALSE(resolve_virtual_target(child, name, proto).has_value());
}

// In the same package, `p.D.m` overrides package-private `p.B.m`.
TEST_F(ResolverTest, ResolveVirtualTargetReturnsSamePackageOverride) {
  create_object_class();
  auto* base =
      make_class_with_m("Lp/B;", type::java_lang_Object(), DexAccessFlags(0));
  auto* child = make_class_with_m("Lp/D;", base->get_type(), ACC_PUBLIC);
  const auto* name = DexString::make_string("m");
  const auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));

  EXPECT_EQ(resolve_virtual_target(child, name, proto), m_of("Lp/D;"));
  EXPECT_EQ(resolve_virtual_target(child, DexString::make_string("n"), proto),
            std::optional<DexMethod*>(nullptr));
}
