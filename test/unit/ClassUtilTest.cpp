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
