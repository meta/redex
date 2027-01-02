/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ClassUtil.h"

#include "Creators.h"
#include "RedexTest.h"
#include "TypeUtil.h"

class ClassUtilTest : public RedexTest {};

namespace {

DexClass* make_class(const char* name,
                     const DexType* super,
                     const std::vector<DexType*>& interfaces = {}) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(const_cast<DexType*>(super));
  for (auto* intf : interfaces) {
    creator.add_interface(intf);
  }
  return creator.create();
}

DexClass* make_interface(const char* name, const char* method) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(type::java_lang_Object());
  creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  creator.add_method(DexMethod::make_method(method)->make_concrete(
      ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  return creator.create();
}

} // namespace

// The superclasses and interfaces, transitively, of a class whose hierarchy
// the input defines.
TEST_F(ClassUtilTest, add_supertypes_of_defined_hierarchy) {
  create_object_class();
  ClassCreator intf_creator(DexType::make_type("LI;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* intf = intf_creator.create();
  auto* base =
      make_class("LBase;", type::java_lang_Object(), {intf->get_type()});
  auto* sub = make_class("LSub;", base->get_type());

  UnorderedSet<const DexType*> supertypes;
  EXPECT_TRUE(klass::add_supertypes(sub, &supertypes));
  EXPECT_EQ(supertypes.size(), 3);
  EXPECT_EQ(supertypes.count(base->get_type()), 1);
  EXPECT_EQ(supertypes.count(intf->get_type()), 1);
  EXPECT_EQ(supertypes.count(type::java_lang_Object()), 1);
}

// A supertype missing from the input may declare any method.
TEST_F(ClassUtilTest, add_supertypes_of_class_with_missing_supertype) {
  create_object_class();
  auto* missing = DexType::make_type("LVendorRoot;");
  auto* adapter = make_class("LAdapter;", missing);

  UnorderedSet<const DexType*> supertypes;
  EXPECT_FALSE(klass::add_supertypes(adapter, &supertypes));
  EXPECT_EQ(supertypes.count(missing), 1);
}

// The answer covers every supertype of the class, also when `supertypes`
// already holds some of them from an earlier call.
TEST_F(ClassUtilTest, add_supertypes_into_a_set_that_holds_some_already) {
  create_object_class();
  auto* missing = DexType::make_type("LVendorRoot;");
  auto* adapter = make_class("LAdapter;", missing);
  auto* sub = make_class("LSubAdapter;", adapter->get_type());

  UnorderedSet<const DexType*> supertypes;
  EXPECT_FALSE(klass::add_supertypes(adapter, &supertypes));
  EXPECT_FALSE(klass::add_supertypes(sub, &supertypes));
  EXPECT_EQ(supertypes.count(adapter->get_type()), 1);
  EXPECT_EQ(supertypes.count(missing), 1);
}

// class Adapter extends VendorRoot implements Sink {}  // VendorRoot is missing
// class Own extends VendorRoot implements OwnSink {
//   public void accept() {}
// }
// A call of `Sink.accept` or `Adapter.accept` on an `Adapter` may run the
// `accept` it inherits from `VendorRoot`; one of `OwnSink.accept` or
// `Own.accept` on an `Own` runs `Own.accept`.
TEST_F(ClassUtilTest, missing_inheritance_of_class_with_missing_superclass) {
  create_object_class();
  auto* sink = make_interface("LSink;", "LSink;.accept:()V");
  auto* own_sink = make_interface("LOwnSink;", "LOwnSink;.accept:()V");
  auto* unrelated = make_interface("LUnrelated;", "LUnrelated;.accept:()V");
  auto* missing = DexType::make_type("LVendorRoot;");
  auto* adapter = make_class("LAdapter;", missing, {sink->get_type()});
  auto* own = make_class("LOwn;", missing, {own_sink->get_type()});
  own->add_method(DexMethod::make_method("LOwn;.accept:()V")
                      ->make_concrete(ACC_PUBLIC, /* is_virtual */ true));

  klass::MissingInheritance inheritance(
      {sink, own_sink, unrelated, adapter, own});
  EXPECT_TRUE(inheritance.may_run_missing_method(
      DexMethod::get_method("LSink;.accept:()V")));
  EXPECT_TRUE(inheritance.may_run_missing_method(
      DexMethod::make_method("LAdapter;.accept:()V")));
  EXPECT_FALSE(inheritance.may_run_missing_method(
      DexMethod::get_method("LOwnSink;.accept:()V")));
  EXPECT_FALSE(inheritance.may_run_missing_method(
      DexMethod::get_method("LOwn;.accept:()V")));
  EXPECT_FALSE(inheritance.may_run_missing_method(
      DexMethod::get_method("LUnrelated;.accept:()V")));
}

// class Plugin implements Sink, VendorApi {}  // VendorApi is missing
// A call of `Sink.accept` on a `Plugin` may run a default `accept` that
// `VendorApi` declares.
TEST_F(ClassUtilTest, missing_inheritance_of_class_with_missing_interface) {
  create_object_class();
  auto* sink = make_interface("LSink;", "LSink;.accept:()V");
  auto* plugin =
      make_class("LPlugin;", type::java_lang_Object(),
                 {sink->get_type(), DexType::make_type("LVendorApi;")});

  klass::MissingInheritance inheritance({sink, plugin});
  EXPECT_TRUE(inheritance.may_run_missing_method(
      DexMethod::get_method("LSink;.accept:()V")));
}

// abstract class Base extends VendorRoot implements Sink {}
// class Adapter extends Base {}
// `VendorRoot` is missing. No object is a direct instance of `Base`, so without
// a subclass `Base` adds no method that a call may run. An `Adapter` inherits
// its `accept` from `VendorRoot` through `Base`.
TEST_F(ClassUtilTest, missing_inheritance_through_abstract_class) {
  create_object_class();
  auto* sink = make_interface("LSink;", "LSink;.accept:()V");
  auto* base = make_class("LBase;", DexType::make_type("LVendorRoot;"),
                          {sink->get_type()});
  base->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  auto* accept = DexMethod::get_method("LSink;.accept:()V");
  EXPECT_FALSE(
      klass::MissingInheritance({sink, base}).may_run_missing_method(accept));

  auto* adapter = make_class("LAdapter;", base->get_type());
  EXPECT_TRUE(klass::MissingInheritance({sink, base, adapter})
                  .may_run_missing_method(accept));
}
