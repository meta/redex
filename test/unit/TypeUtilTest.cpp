/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "TypeUtil.h"

#include <latch>
#include <thread>
#include <vector>

#include "Creators.h"
#include "FrameworkApi.h"
#include "RedexTest.h"

class TypeUtilTest : public RedexTest {

 protected:
  const std::array<char, 9> PRIMS{
      {'Z', 'B', 'S', 'C', 'I', 'J', 'F', 'D', 'V'}};
};

TEST_F(TypeUtilTest, test_reference_type_wrappers) {
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("Z")),
            DexType::make_type("Ljava/lang/Boolean;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("B")),
            DexType::make_type("Ljava/lang/Byte;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("S")),
            DexType::make_type("Ljava/lang/Short;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("C")),
            DexType::make_type("Ljava/lang/Character;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("I")),
            DexType::make_type("Ljava/lang/Integer;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("J")),
            DexType::make_type("Ljava/lang/Long;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("F")),
            DexType::make_type("Ljava/lang/Float;"));
  EXPECT_EQ(type::get_boxed_reference_type(DexType::make_type("D")),
            DexType::make_type("Ljava/lang/Double;"));
}

TEST_F(TypeUtilTest, is_valid_empty) {
  using namespace type;

  EXPECT_FALSE(is_valid(""));
}

TEST_F(TypeUtilTest, is_valid_primitive) {
  using namespace type;

  for (char c : PRIMS) {
    std::string str(1, c);
    EXPECT_TRUE(is_valid(str)) << str;
    str.append("X");
    EXPECT_FALSE(is_valid(str)) << str;
  }
}

TEST_F(TypeUtilTest, is_valid_primitive_array) {
  using namespace type;

  EXPECT_FALSE(is_valid("["));

  std::string prefix = "[";

  for (char c : PRIMS) {
    std::string ok = prefix + c;
    EXPECT_TRUE(is_valid(ok)) << ok;

    std::string not_ok = ok + 'X';
    EXPECT_FALSE(is_valid(not_ok)) << not_ok;

    std::string nested_ok = prefix + ok;
    EXPECT_TRUE(is_valid(nested_ok)) << nested_ok;

    std::string nested_not_ok = nested_ok + 'X';
    EXPECT_FALSE(is_valid(nested_not_ok)) << nested_not_ok;
  }
}

namespace {

std::array<std::pair<std::string, bool>, 8> REF_SAMPLES = {
    std::make_pair<std::string, bool>("Foo", false),
    std::make_pair<std::string, bool>("LFoo", false),
    std::make_pair<std::string, bool>("LFoo;", true),
    std::make_pair<std::string, bool>("LFoo;;", false),

    std::make_pair<std::string, bool>("LFoo_Bar-Baz$A0123;", true),

    std::make_pair<std::string, bool>("Lfoo/bar/Baz;", true),
    std::make_pair<std::string, bool>("Lfoo;bar/Baz;", false),
    std::make_pair<std::string, bool>("Lfoo//Baz;", false),
};

} // namespace

TEST_F(TypeUtilTest, is_valid_reference) {
  using namespace type;

  for (const auto& p : REF_SAMPLES) {
    EXPECT_EQ(p.second, is_valid(p.first)) << p.first;
  }
}

TEST_F(TypeUtilTest, is_valid_reference_array) {
  using namespace type;

  std::string prefix = "[";

  for (const auto& p : REF_SAMPLES) {
    std::string single = prefix + p.first;
    EXPECT_EQ(p.second, is_valid(single)) << single;

    std::string not_ok = single + 'X';
    EXPECT_FALSE(is_valid(not_ok)) << not_ok;

    std::string nested = prefix + single;
    EXPECT_EQ(p.second, is_valid(nested)) << nested;

    std::string nested_not_ok = nested + 'X';
    EXPECT_FALSE(is_valid(nested_not_ok)) << nested_not_ok;
  }
}

TEST_F(TypeUtilTest, is_valid_array) {
  using namespace type;

  // Invalid arrays.
  EXPECT_FALSE(is_valid("["));
  EXPECT_FALSE(is_valid("[["));
  EXPECT_FALSE(is_valid("[o"));
  EXPECT_FALSE(is_valid("[L;"));
  EXPECT_FALSE(is_valid("[;"));
}

TEST_F(TypeUtilTest, check_cast_array) {
  using namespace type;

  EXPECT_FALSE(check_cast(DexType::make_type("[I"), DexType::make_type("[J")));
  EXPECT_FALSE(check_cast(DexType::make_type("[Z"), DexType::make_type("[B")));
  EXPECT_FALSE(check_cast(DexType::make_type("[F"), DexType::make_type("[D")));
  EXPECT_TRUE(check_cast(DexType::make_type("[I"),
                         DexType::make_type("Ljava/lang/Object;")));

  EXPECT_TRUE(check_cast(DexType::make_type("[Ljava/lang/Object;"),
                         DexType::make_type("[Ljava/lang/Object;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[Ljava/lang/Object;"),
                         DexType::make_type("Ljava/lang/Object;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[[Ljava/lang/Object;"),
                         DexType::make_type("[[Ljava/lang/Object;")));
  EXPECT_FALSE(check_cast(DexType::make_type("[Ljava/lang/Object;"),
                          DexType::make_type("[[Ljava/lang/Object;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[[Ljava/lang/Object;"),
                         DexType::make_type("[Ljava/lang/Object;")));

  // Every array is Cloneable and Serializable, and so is every element of an
  // array of arrays.
  EXPECT_TRUE(check_cast(DexType::make_type("[I"),
                         DexType::make_type("Ljava/lang/Cloneable;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[Ljava/lang/String;"),
                         DexType::make_type("Ljava/io/Serializable;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[[I"),
                         DexType::make_type("[Ljava/lang/Cloneable;")));
  EXPECT_FALSE(check_cast(DexType::make_type("[I"),
                          DexType::make_type("Ljava/lang/Comparable;")));
  EXPECT_FALSE(check_cast(DexType::make_type("[I"),
                          DexType::make_type("[Ljava/lang/Cloneable;")));
  EXPECT_TRUE(check_cast(DexType::make_type("[[[I"),
                         DexType::make_type("[[Ljava/io/Serializable;")));
  EXPECT_FALSE(check_cast(DexType::make_type("[[[I"),
                          DexType::make_type("[[Ljava/lang/String;")));
}

// An array of an app class cast to its own type is acceptable at any API
// level; an array whose element type the input never names is not, except
// cast to an array of Object of the same rank, and the element type is not
// created.
TEST_F(TypeUtilTest, is_min_sdk_acceptable_for_an_array_of_arrays) {
  ClassCreator creator(DexType::make_type("LSeenComponent;"));
  creator.set_super(type::java_lang_Object());
  creator.create();
  const auto* nested = DexType::make_type("[[[LSeenComponent;");
  const auto api = api::AndroidSDK::from_string(
      "Ljava/lang/Object; 1 Ljava/lang/Object; 0 0 0");
  EXPECT_TRUE(type::is_min_sdk_acceptable(nested, nested, api));
  const auto* missing = DexType::make_type("[[Lmissing/Elem;");
  ASSERT_EQ(DexType::get_type("Lmissing/Elem;"), nullptr);
  EXPECT_FALSE(type::is_min_sdk_acceptable(missing, missing, api));
  EXPECT_TRUE(type::is_min_sdk_acceptable(
      missing, DexType::make_type("[[Ljava/lang/Object;"), api));
  EXPECT_EQ(DexType::get_type("Lmissing/Elem;"), nullptr);
  // Each `int[]` is a Cloneable and a Serializable at every API level, even
  // one whose SDK lists neither.
  EXPECT_TRUE(type::is_min_sdk_acceptable(
      DexType::make_type("[[I"), DexType::make_type("[Ljava/lang/Cloneable;"),
      api));
  EXPECT_TRUE(type::is_min_sdk_acceptable(
      DexType::make_type("[[[I"),
      DexType::make_type("[[Ljava/io/Serializable;"), api));
}

// A dex file can name an array type without its element type.
TEST_F(TypeUtilTest, check_cast_to_array_of_missing_type) {
  auto* missing_array = DexType::make_type("[Lmissing/T;");
  ASSERT_EQ(DexType::get_type("Lmissing/T;"), nullptr);
  EXPECT_FALSE(type::check_cast(DexType::make_type("[[I"), missing_array));
  EXPECT_EQ(DexType::get_type("Lmissing/T;"), nullptr);
}

// Like a dex whose code uses `Cell[][]` but never `Cell[]`.
TEST_F(TypeUtilTest, check_cast_array_does_not_create_types) {
  using namespace type;
  ClassCreator(java_lang_Object()).create();
  ClassCreator creator(DexType::make_type("LCell;"));
  creator.set_super(java_lang_Object());
  creator.create();
  auto* cells = DexType::make_type("[[LCell;");
  auto* objects = DexType::make_type("[Ljava/lang/Object;");

  EXPECT_TRUE(check_cast(cells, objects));
  EXPECT_TRUE(check_cast(cells, DexType::make_type("[[Ljava/lang/Object;")));
  EXPECT_FALSE(check_cast(cells, DexType::make_type("[[Ljava/lang/String;")));
  EXPECT_FALSE(check_cast(DexType::make_type("[Lmissing/T;"), objects));
  EXPECT_FALSE(check_cast(cells, DexType::make_type("[[Lmissing/U;")));
  EXPECT_EQ(DexType::get_type("[LCell;"), nullptr);
  EXPECT_EQ(DexType::get_type("Lmissing/T;"), nullptr);
  EXPECT_EQ(DexType::get_type("Lmissing/U;"), nullptr);
}

TEST_F(TypeUtilTest, same_package) {
  using namespace type;

  EXPECT_TRUE(same_package(DexType::make_type("Ljava/lang/Object;"),
                           DexType::make_type("Ljava/lang/Object;")));

  EXPECT_TRUE(same_package(DexType::make_type("Ljava/lang/Object;"),
                           DexType::make_type("Ljava/lang/String;")));

  EXPECT_FALSE(same_package(DexType::make_type("Ljava/lang/Object;"),
                            DexType::make_type("Ljava/util/List;")));
}

TEST_F(TypeUtilTest, same_package_sub_package) {
  using namespace type;

  EXPECT_TRUE(same_package(DexType::make_type("Ljava/lang/Object;"),
                           DexType::make_type("Ljava/lang/Object;")));

  EXPECT_FALSE(same_package(DexType::make_type("Ljava/lang/Object;"),
                            DexType::make_type("Ljava/lang/reflect/Method;")));
}

TEST_F(TypeUtilTest, array_lookups_return_existing_types) {
  using namespace type;

  auto* object = DexType::make_type("Ljava/lang/Object;");
  auto* array = DexType::make_type("[Ljava/lang/Object;");
  auto* nested = DexType::make_type("[[Ljava/lang/Object;");

  EXPECT_EQ(get_array_component_type(array), object);
  EXPECT_EQ(get_array_component_type(nested), array);
  EXPECT_EQ(get_array_element_type(nested), object);
  EXPECT_EQ(get_element_type_if_array(nested), object);
}

TEST_F(TypeUtilTest, array_lookups_do_not_create_types) {
  using namespace type;

  auto* nested = DexType::make_type("[[Lmissing/T;");

  EXPECT_EQ(get_array_component_type(nested), nullptr);
  EXPECT_EQ(get_array_element_type(nested), nullptr);
  EXPECT_EQ(get_element_type_if_array(nested), nullptr);
  EXPECT_EQ(DexType::get_type("[Lmissing/T;"), nullptr);
  EXPECT_EQ(DexType::get_type("Lmissing/T;"), nullptr);
}

TEST_F(TypeUtilTest, array_lookups_on_non_array_types) {
  using namespace type;

  auto* object = DexType::make_type("Ljava/lang/Object;");

  EXPECT_EQ(get_array_component_type(object), nullptr);
  EXPECT_EQ(get_array_element_type(object), nullptr);
  EXPECT_EQ(get_element_type_if_array(object), object);
}

TEST_F(TypeUtilTest, array_checks_do_not_create_component_types) {
  using namespace type;

  auto* array = DexType::make_type("[Lmissing/T;");

  EXPECT_FALSE(is_java_lang_object_array(array));
  EXPECT_FALSE(is_enum_array(array));
  EXPECT_TRUE(is_reference_array(array));
  EXPECT_EQ(DexType::get_type("Lmissing/T;"), nullptr);
}

TEST_F(TypeUtilTest, array_checks) {
  using namespace type;

  EXPECT_TRUE(
      is_java_lang_object_array(DexType::make_type("[Ljava/lang/Object;")));
  EXPECT_FALSE(
      is_java_lang_object_array(DexType::make_type("[[Ljava/lang/Object;")));
  EXPECT_FALSE(is_java_lang_object_array(java_lang_Object()));
  EXPECT_TRUE(is_enum_array(DexType::make_type("[Ljava/lang/Enum;")));
  EXPECT_FALSE(is_enum_array(java_lang_Enum()));
  EXPECT_TRUE(is_reference_array(DexType::make_type("[[I")));
  EXPECT_FALSE(is_reference_array(DexType::make_type("[I")));
  EXPECT_FALSE(is_reference_array(java_lang_Object()));
}

// A fresh context loads its well-known pointers on first use, which may come
// from several threads at once.
TEST_F(TypeUtilTest, concurrent_first_use_of_well_known_types) {
  constexpr size_t kThreads = 8;
  std::latch start(kThreads);
  std::vector<DexType*> objects(kThreads);
  std::vector<std::thread> threads;
  threads.reserve(kThreads);
  for (size_t i = 0; i < kThreads; i++) {
    threads.emplace_back([&start, &objects, i] {
      start.arrive_and_wait();
      objects[i] = type::java_lang_Object();
    });
  }
  for (auto& thread : threads) {
    thread.join();
  }
  auto* object = DexType::get_type("Ljava/lang/Object;");
  ASSERT_NE(object, nullptr);
  for (auto* loaded : objects) {
    EXPECT_EQ(loaded, object);
  }
}

TEST_F(TypeUtilTest, is_instance_of_if_known) {
  using namespace type;
  auto* object = java_lang_Object();
  auto* serializable = DexType::make_type("Ljava/io/Serializable;");
  auto* number = DexType::make_type("Ljava/lang/Number;");
  auto* integer = java_lang_Integer();
  // Unlike `check_cast`, no answer while Integer's hierarchy is unknown.
  EXPECT_EQ(is_instance_of_if_known(integer, serializable), std::nullopt);

  ClassCreator(object).create();
  ClassCreator sc(serializable);
  sc.set_super(object);
  sc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  sc.create();
  ClassCreator nc(number);
  nc.set_super(object);
  nc.add_interface(serializable);
  nc.create();
  ClassCreator ic(integer);
  ic.set_super(number);
  ic.create();

  EXPECT_EQ(is_instance_of_if_known(integer, serializable), true);
  EXPECT_EQ(is_instance_of_if_known(integer, java_lang_String()), false);
  EXPECT_EQ(is_instance_of_if_known(number, integer), false);

  // class Bar implements LibMarker {}  // LibMarker is not loaded
  // Only interfaces lie behind LibMarker, so Bar is no Number, but may be
  // Serializable.
  auto* bar = DexType::make_type("LBar;");
  ClassCreator bc(bar);
  bc.set_super(object);
  bc.add_interface(DexType::make_type("LLibMarker;"));
  bc.create();
  EXPECT_EQ(is_instance_of_if_known(bar, number), false);
  EXPECT_EQ(is_instance_of_if_known(bar, serializable), std::nullopt);

  // class Baz extends LibBase implements Serializable {}  // LibBase unloaded
  // Serializable, as every interface, leads to Object.
  auto* baz = DexType::make_type("LBaz;");
  ClassCreator zc(baz);
  zc.set_super(DexType::make_type("LLibBase;"));
  zc.add_interface(serializable);
  zc.create();
  EXPECT_EQ(is_instance_of_if_known(baz, object), true);
  EXPECT_EQ(is_instance_of_if_known(baz, number), std::nullopt);
}

// I0 extends A1 and B1, A1 and B1 extend both A2 and B2, and so on: an
// interface hierarchy with 2^40 paths to its top, which a walk that visits an
// interface more than once does not finish.
TEST_F(TypeUtilTest, is_instance_of_if_known_shared_interface_ancestors) {
  using namespace type;
  ClassCreator(java_lang_Object()).create();
  auto make_interface = [](const std::string& name,
                           const std::vector<DexType*>& supers) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    for (auto* super : supers) {
      creator.add_interface(super);
    }
    return creator.create()->get_type();
  };
  constexpr int kLayers = 40;
  std::vector<DexType*> layer;
  for (int i = kLayers; i > 0; --i) {
    auto n = std::to_string(i);
    layer = {make_interface("LA" + n + ";", layer),
             make_interface("LB" + n + ";", layer)};
  }
  auto* top = make_interface("LI0;", layer);
  auto* unrelated = make_interface("LJ;", {});
  ClassCreator cc(DexType::make_type("LC;"));
  cc.set_super(java_lang_Object());
  cc.add_interface(top);
  auto* c = cc.create()->get_type();

  EXPECT_EQ(is_instance_of_if_known(top, unrelated), false);
  EXPECT_FALSE(check_cast(c, unrelated));
  EXPECT_TRUE(check_cast(c, DexType::make_type("LB40;")));
}

// An array can lose its bound at a merge unless its innermost element type is
// a primitive or a class with no interface among its supertypes, all known.
TEST_F(TypeUtilTest, merge_can_lose_array_bound) {
  using namespace type;
  ClassCreator(java_lang_Object()).create();
  auto make_class = [](const char* name, DexType* super,
                       DexType* interface = nullptr) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    if (interface != nullptr) {
      creator.add_interface(interface);
    }
    return creator.create()->get_type();
  };
  ClassCreator ic(DexType::make_type("LI;"));
  ic.set_super(java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i = ic.create()->get_type();
  make_class("LC;", java_lang_Object(), i);
  auto* p = make_class("LP;", java_lang_Object());
  make_class("LQ;", p);
  auto* k = make_class("LK;", java_lang_Object(), i);
  make_class("LL;", k);
  make_class("LV;", DexType::make_type("LMissingSuper;"));
  auto lose = [](const char* name) {
    return merge_can_lose_array_bound(DexType::make_type(name));
  };
  struct Row {
    const char* type;
    bool can_lose;
  };
  for (const auto& row : std::vector<Row>{
           {"LC;", false},
           {"[I", false},
           {"[[I", false},
           {"[Ljava/lang/Object;", false},
           {"[LI;", true},
           {"[[LI;", true},
           {"[LC;", true},
           {"[LP;", false},
           {"[LQ;", false},
           {"[LL;", true},
           {"[LV;", true},
           {"[LUnknown;", true},
       }) {
    EXPECT_EQ(lose(row.type), row.can_lose) << row.type;
  }
  // An array type whose element type the input never names.
  auto* no_element = DexType::make_type("[LNeverNamed;");
  EXPECT_EQ(DexType::get_type("LNeverNamed;"), nullptr);
  EXPECT_TRUE(merge_can_lose_array_bound(no_element));
}

// A method may name a class that is public or in its own package, as on the
// device; the private flag of a class does not matter.
TEST_F(TypeUtilTest, can_access_a_class) {
  auto make_class = [](const char* name, DexAccessFlags access) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(access);
    return creator.create();
  };
  auto make_method = [](const char* name) {
    return DexMethod::make_method(name)->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                                       false);
  };
  auto* hidden = make_class("Lp/Hidden;", DexAccessFlags(0));
  auto* nested = make_class("Lp/Outer$Nested;", ACC_PRIVATE);
  auto* open = make_class("Lp/Open;", ACC_PUBLIC);
  auto* in_p = make_method("Lp/User;.run:()V");
  auto* in_q = make_method("Lq/User;.run:()V");

  EXPECT_TRUE(type::can_access(in_p, hidden));
  EXPECT_TRUE(type::can_access(in_p, nested));
  EXPECT_TRUE(type::can_access(in_p, open));
  EXPECT_FALSE(type::can_access(in_q, hidden));
  EXPECT_FALSE(type::can_access(in_q, nested));
  EXPECT_TRUE(type::can_access(in_q, open));
  EXPECT_TRUE(type::can_access(in_q, static_cast<const DexClass*>(nullptr)));
}

// Code a pass adds may name any app class when a later pass makes every app
// class public; an external class keeps its access. An array is named by
// its element class.
TEST_F(TypeUtilTest, can_name_a_type) {
  auto make_class = [](const char* name, bool external) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(DexAccessFlags(0));
    if (external) {
      creator.set_external();
    }
    return creator.create()->get_type();
  };
  auto* app = make_class("Lp/AppHidden;", /* external */ false);
  auto* framework = make_class("Lp/FrameworkHidden;", /* external */ true);
  auto* app_array = DexType::make_type("[[Lp/AppHidden;");
  auto* in_q = DexMethod::make_method("Lq/Adder;.run:()V")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);

  EXPECT_FALSE(type::can_name_type(in_q, app, false));
  EXPECT_FALSE(type::can_name_type(in_q, app_array, false));
  EXPECT_FALSE(type::can_name_type(in_q, framework, false));
  EXPECT_TRUE(type::can_name_type(in_q, app, true));
  EXPECT_TRUE(type::can_name_type(in_q, app_array, true));
  EXPECT_FALSE(type::can_name_type(in_q, framework, true));
}

// Code a pass adds may not name a class Redex has no definition of, while a
// check of existing code assumes such a class accessible. Primitive types are
// always nameable.
TEST_F(TypeUtilTest, can_name_only_a_type_redex_can_see) {
  auto* unknown = DexType::make_type("Lp/Unknown;");
  auto* unknown_array = DexType::make_type("[Lp/Unknown;");
  auto* in_q = DexMethod::make_method("Lq/Adder2;.run:()V")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);

  EXPECT_TRUE(type::can_access_type(in_q, unknown));
  EXPECT_FALSE(type::can_name_type(in_q, unknown, false));
  EXPECT_FALSE(type::can_name_type(in_q, unknown, true));
  EXPECT_FALSE(type::can_name_type(in_q, unknown_array, true));
  EXPECT_TRUE(type::can_name_type(in_q, type::_int(), false));
  EXPECT_TRUE(type::can_name_type(in_q, DexType::make_type("[I"), false));
  // An array type whose element type was never created.
  EXPECT_FALSE(
      type::can_name_type(in_q, DexType::make_type("[Lp/Uncreated;"), true));
}

// An external class may be defined by another class loader, and so be in
// another runtime package than an app class of a package of the same name.
TEST_F(TypeUtilTest, can_name_external_class_only_if_public) {
  for (const auto& [name, access] :
       std::vector<std::pair<const char*, DexAccessFlags>>{
           {"Lp/LibHidden;", DexAccessFlags(0)},
           {"Lp/LibPublic;", ACC_PUBLIC},
           {"Lp/AppHidden;", DexAccessFlags(0)}}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(access);
    if (std::string(name).find("Lib") != std::string::npos) {
      creator.set_external();
    }
    creator.create();
  }
  auto* in_p = DexMethod::make_method("Lp/Caller;.run:()V")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  EXPECT_FALSE(
      type::can_name_type(in_p, DexType::make_type("Lp/LibHidden;"), false));
  EXPECT_FALSE(
      type::can_name_type(in_p, DexType::make_type("[Lp/LibHidden;"), true));
  EXPECT_TRUE(
      type::can_name_type(in_p, DexType::make_type("Lp/LibPublic;"), false));
  EXPECT_TRUE(
      type::can_name_type(in_p, DexType::make_type("Lp/AppHidden;"), false));
}

TEST_F(TypeUtilTest, is_instance_of_if_known_arrays) {
  using namespace type;
  auto* object = java_lang_Object();
  auto* number = DexType::make_type("Ljava/lang/Number;");
  auto* integer = java_lang_Integer();
  auto* integer_array = make_array_type(integer);
  auto* number_array = make_array_type(number);
  // Every array is an Object, a Cloneable and a Serializable.
  EXPECT_EQ(is_instance_of_if_known(DexType::make_type("[I"), object), true);
  EXPECT_EQ(is_instance_of_if_known(
                integer_array, DexType::make_type("Ljava/lang/Cloneable;")),
            true);
  EXPECT_EQ(is_instance_of_if_known(
                make_array_type(integer_array),
                make_array_type(DexType::make_type("Ljava/io/Serializable;"))),
            true);
  // Arrays of primitives are only themselves.
  EXPECT_EQ(is_instance_of_if_known(DexType::make_type("[I"),
                                    DexType::make_type("[J")),
            false);
  // Component types decide, unknown while Integer's hierarchy is.
  EXPECT_EQ(is_instance_of_if_known(integer_array, number_array), std::nullopt);
  // An array is no other class, and only an array is an array, whatever lies
  // above Integer.
  EXPECT_EQ(is_instance_of_if_known(integer_array, number), false);
  EXPECT_EQ(is_instance_of_if_known(integer, number_array), false);
  EXPECT_EQ(
      is_instance_of_if_known(integer_array, make_array_type(number_array)),
      false);

  ClassCreator(object).create();
  ClassCreator nc(number);
  nc.set_super(object);
  nc.create();
  ClassCreator ic(integer);
  ic.set_super(number);
  ic.create();

  EXPECT_EQ(is_instance_of_if_known(integer_array, number_array), true);
  EXPECT_EQ(is_instance_of_if_known(number_array, integer_array), false);

  // Arrays of arrays compare by their element types, also where a dex file
  // names no array of lower rank.
  auto* integers4 = DexType::make_type("[[[[Ljava/lang/Integer;");
  auto* numbers4 = DexType::make_type("[[[[Ljava/lang/Number;");
  ASSERT_EQ(DexType::get_type("[[[Ljava/lang/Integer;"), nullptr);
  ASSERT_EQ(DexType::get_type("[[[Ljava/lang/Number;"), nullptr);
  EXPECT_EQ(is_instance_of_if_known(integers4, integers4), true);
  EXPECT_EQ(is_instance_of_if_known(integers4, numbers4), true);
  EXPECT_EQ(is_instance_of_if_known(numbers4, integers4), false);
  EXPECT_EQ(DexType::get_type("[[[Ljava/lang/Integer;"), nullptr);
}

// Whether an array of a known class is an array of a type that the input does
// not define, does not depend on whether some code named that type.
TEST_F(TypeUtilTest, is_instance_of_if_known_array_of_unnamed_type) {
  if (type_class(type::java_lang_Object()) == nullptr) {
    ClassCreator(type::java_lang_Object()).create();
  }
  ClassCreator creator(DexType::make_type("LKnownX;"));
  creator.set_super(type::java_lang_Object());
  auto* known = creator.create()->get_type();
  auto* known_array = type::make_array_type(known);
  auto* missing_array = DexType::make_type("[Lmissing/Leaf;");
  ASSERT_EQ(DexType::get_type("Lmissing/Leaf;"), nullptr);
  auto unnamed = type::is_instance_of_if_known(known_array, missing_array);
  DexType::make_type("Lmissing/Leaf;");
  EXPECT_EQ(unnamed, type::is_instance_of_if_known(known_array, missing_array));
  EXPECT_EQ(unnamed, false);
}

namespace {

DexType* make_class(const char* name,
                    DexType* super_cls,
                    const std::vector<DexType*>& interfaces,
                    bool external,
                    bool is_interface = false) {
  auto* type = DexType::make_type(name);
  ClassCreator cc(type);
  cc.set_super(super_cls);
  for (auto* interface : interfaces) {
    cc.add_interface(interface);
  }
  cc.set_access(is_interface ? ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT
                             : ACC_PUBLIC);
  if (external) {
    cc.set_external();
  }
  cc.create();
  return type;
}

} // namespace

// A framework class that the min SDK describes takes its superclass and
// interfaces from the description, not from today's class.
TEST_F(TypeUtilTest, is_subtype_at_min_sdk_framework_class) {
  auto* object = type::java_lang_Object();
  auto* closeable = make_class("Ljava/lang/AutoCloseable;", object, {},
                               /* external */ true, /* is_interface */ true);
  auto* retriever = make_class("Landroid/media/MediaMetadataRetriever;", object,
                               {closeable}, /* external */ true);
  auto api_28 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 0 0 0
  )");
  auto api_29 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 1 0 0
      I Ljava/lang/AutoCloseable;
  )");

  EXPECT_FALSE(type::is_subtype_at_min_sdk(retriever, closeable, api_28));
  EXPECT_TRUE(type::is_subtype_at_min_sdk(retriever, closeable, api_29));
}

// The walk follows a superclass that only the min SDK has: at API 23, `NfcA`
// implements `TagTechnology` through `BasicTagTechnology`.
TEST_F(TypeUtilTest, is_subtype_at_min_sdk_superclass_removed_later) {
  auto* object = type::java_lang_Object();
  auto* tag_technology =
      make_class("Landroid/nfc/tech/TagTechnology;", object, {},
                 /* external */ true, /* is_interface */ true);
  auto* nfc_a = make_class("Landroid/nfc/tech/NfcA;", object, {tag_technology},
                           /* external */ true);
  auto api_23 = api::AndroidSDK::from_string(R"(
    Landroid/nfc/tech/TagTechnology; 1537 Ljava/lang/Object; 0 0 0
    Landroid/nfc/tech/BasicTagTechnology; 1024 Ljava/lang/Object; 1 0 0
      I Landroid/nfc/tech/TagTechnology;
    Landroid/nfc/tech/NfcA; 17 Landroid/nfc/tech/BasicTagTechnology; 0 0 0
  )");

  EXPECT_TRUE(type::is_subtype_at_min_sdk(nfc_a, tag_technology, api_23));
}

// An app class keeps its own superclass and interfaces, and reaches the
// framework through them.
TEST_F(TypeUtilTest, is_subtype_at_min_sdk_app_class) {
  auto* object = type::java_lang_Object();
  auto* closeable = make_class("Ljava/lang/AutoCloseable;", object, {},
                               /* external */ true, /* is_interface */ true);
  auto* retriever = make_class("Landroid/media/MediaMetadataRetriever;", object,
                               {closeable}, /* external */ true);
  auto* app_retriever =
      make_class("LAppRetriever;", retriever, {}, /* external */ false);
  auto* app_closeable =
      make_class("LAppCloseable;", object, {closeable}, /* external */ false);
  auto api_28 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
    Landroid/media/MediaMetadataRetriever; 1 Ljava/lang/Object; 0 0 0
  )");

  EXPECT_FALSE(type::is_subtype_at_min_sdk(app_retriever, closeable, api_28));
  EXPECT_TRUE(type::is_subtype_at_min_sdk(app_closeable, closeable, api_28));
}

// An external class that the min SDK lacks ends the walk: nothing is known
// about its hierarchy there.
TEST_F(TypeUtilTest, is_subtype_at_min_sdk_missing_external_class) {
  auto* object = type::java_lang_Object();
  auto* closeable = make_class("Ljava/lang/AutoCloseable;", object, {},
                               /* external */ true, /* is_interface */ true);
  auto* missing = make_class("Ljava/nio/channels/AsynchronousSocketChannel;",
                             object, {closeable}, /* external */ true);
  auto* app_channel =
      make_class("LAppChannel;", missing, {}, /* external */ false);
  auto api_23 = api::AndroidSDK::from_string(R"(
    Ljava/lang/AutoCloseable; 1537 Ljava/lang/Object; 0 0 0
  )");

  EXPECT_FALSE(type::is_subtype_at_min_sdk(missing, closeable, api_23));
  EXPECT_FALSE(type::is_subtype_at_min_sdk(app_channel, closeable, api_23));
  EXPECT_TRUE(type::is_subtype_at_min_sdk(app_channel, app_channel, api_23));
}

// A cycle in the described hierarchy ends the walk instead of looping.
TEST_F(TypeUtilTest, is_subtype_at_min_sdk_cycle) {
  auto* object = type::java_lang_Object();
  auto* a = make_class("LFrameworkA;", object, {}, /* external */ true);
  auto* unrelated = make_class("LUnrelated;", object, {}, /* external */ true);
  auto api = api::AndroidSDK::from_string(R"(
    LFrameworkA; 1 LFrameworkB; 0 0 0
    LFrameworkB; 1 LFrameworkA; 0 0 0
    LUnrelated; 1 Ljava/lang/Object; 0 0 0
  )");

  EXPECT_FALSE(type::is_subtype_at_min_sdk(a, unrelated, api));
}

namespace {

// Gives `Enum` and its supertypes external definitions, as the build's library
// jar does.
DexType* make_enum_base() {
  auto* object = type::java_lang_Object();
  make_class("Ljava/lang/Object;", nullptr, {}, /* external */ true);
  auto* comparable = make_class("Ljava/lang/Comparable;", object, {},
                                /* external */ true, /* is_interface */ true);
  auto* serializable = make_class("Ljava/io/Serializable;", object, {},
                                  /* external */ true, /* is_interface */ true);
  return make_class("Ljava/lang/Enum;", object, {comparable, serializable},
                    /* external */ true);
}

} // namespace

// A supertype that a definition lists proves a match: `Enum` implements
// `Comparable` and `Serializable`, and extends `Object`.
TEST_F(TypeUtilTest, is_instance_on_device_if_known_keeps_an_enums_supertypes) {
  auto* enum_type = make_enum_base();
  auto* e = make_class("LE;", enum_type, {}, /* external */ false);

  EXPECT_EQ(type::is_instance_on_device_if_known(
                e, DexType::get_type("Ljava/lang/Comparable;")),
            true);
  EXPECT_EQ(type::is_instance_on_device_if_known(
                e, DexType::get_type("Ljava/io/Serializable;")),
            true);
  EXPECT_EQ(type::is_instance_on_device_if_known(e, enum_type), true);
  EXPECT_EQ(type::is_instance_on_device_if_known(e, type::java_lang_Object()),
            true);
  // The fixture does not mark `String` final, so this answer does not rely on
  // finality; a test below marks it final. `String` is a class other than
  // `Object`, so the search follows only the superclass chain from `E`:
  // `Enum`, then `Object`. `E` is a class of the app and the other two are
  // well-known types, so the chain is complete, and `String` is not on it.
  make_class("Ljava/lang/String;", type::java_lang_Object(), {},
             /* external */ true);
  EXPECT_EQ(type::is_instance_on_device_if_known(e, type::java_lang_String()),
            false);
}

// In API 35, `Executor` is the only superinterface that `ExecutorService`
// declares; Android 16 (API 36) adds `AutoCloseable`. So on API 36, an enum
// compiled against API 35 that implements `ExecutorService` is an
// `AutoCloseable`. The fixture models the API 35 relationship, so for `E`
// against `AutoCloseable` the ordinary query answers false. The on-device
// query answers unknown because `ExecutorService` may have a superinterface
// that the fixture does not list.
//
//   enum E implements ExecutorService { X; ... }
TEST_F(TypeUtilTest,
       is_instance_on_device_if_known_interface_may_gain_a_supertype) {
  auto* enum_type = make_enum_base();
  auto* object = type::java_lang_Object();
  auto* executor = make_class("Ljava/util/concurrent/Executor;", object, {},
                              /* external */ true, /* is_interface */ true);
  auto* executor_service =
      make_class("Ljava/util/concurrent/ExecutorService;", object, {executor},
                 /* external */ true, /* is_interface */ true);
  auto* auto_closeable =
      make_class("Ljava/lang/AutoCloseable;", object, {},
                 /* external */ true, /* is_interface */ true);
  auto* e = make_class("LE;", enum_type, {executor_service},
                       /* external */ false);
  ASSERT_FALSE(type::has_stable_supertypes(type_class(executor_service)));

  EXPECT_EQ(type::is_instance_of_if_known(e, auto_closeable), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(e, auto_closeable),
            std::nullopt);
  // The superinterfaces that `ExecutorService` declares may be incomplete, but
  // they already prove that it extends `Executor`.
  EXPECT_EQ(type::is_instance_on_device_if_known(e, executor), true);
}

// Isolates `ExecutorService` as the only cause of nullopt. `C` and `D` extend
// `Object`, a well-known type. `D` reaches only `Object`, so its answer for
// `AutoCloseable` is false. `C` also reaches the external `ExecutorService`.
// The fixture gives it no superinterfaces, but Redex does not treat its list
// as complete, so the answer for `C` is nullopt. The enum test above cannot
// show this: through `Enum`, `E` also reaches `Comparable` and `Serializable`.
// Neither is a well-known type, so `E`'s `AutoCloseable` answer would be
// nullopt even without `ExecutorService`.
//
//   class C implements ExecutorService { ... }
//   class D {}
TEST_F(TypeUtilTest,
       is_instance_on_device_if_known_unknown_only_through_executor_service) {
  auto* object = type::java_lang_Object();
  make_class("Ljava/lang/Object;", nullptr, {}, /* external */ true);
  auto* executor_service =
      make_class("Ljava/util/concurrent/ExecutorService;", object, {},
                 /* external */ true, /* is_interface */ true);
  auto* auto_closeable =
      make_class("Ljava/lang/AutoCloseable;", object, {},
                 /* external */ true, /* is_interface */ true);
  auto* c = make_class("LC;", object, {executor_service}, /* external */ false);
  auto* d = make_class("LD;", object, {}, /* external */ false);

  EXPECT_EQ(type::is_instance_on_device_if_known(c, auto_closeable),
            std::nullopt);
  EXPECT_EQ(type::is_instance_on_device_if_known(d, auto_closeable), false);
}

// The app defines class `C` and interfaces `I` and `J`. `C` implements `J`,
// not `I`, on every device.
//
//   interface I {}
//   interface J {}
//   class C implements J {}
TEST_F(TypeUtilTest, is_instance_on_device_if_known_app_hierarchy_is_exact) {
  auto* object = type::java_lang_Object();
  make_class("Ljava/lang/Object;", nullptr, {}, /* external */ true);
  auto* i = make_class("LI;", object, {}, /* external */ false,
                       /* is_interface */ true);
  auto* j = make_class("LJ;", object, {}, /* external */ false,
                       /* is_interface */ true);
  auto* c = make_class("LC;", object, {j}, /* external */ false);

  EXPECT_EQ(type::is_instance_on_device_if_known(c, i), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(c, j), true);
}

// A newer device cannot make `ExecutorService` or `View` inherit
// `AppListener` or `AppBase` from the app's dex. So visiting those external
// classes does not by itself make the answer unknown for either app target.
//
//   interface AppListener {}
//   class AppBase {}
//   enum E implements ExecutorService { X; ... }
//   class Widget extends android.view.View { ... }
TEST_F(TypeUtilTest,
       is_instance_on_device_if_known_app_target_with_external_ancestors) {
  auto* enum_type = make_enum_base();
  auto* object = type::java_lang_Object();
  auto* executor_service =
      make_class("Ljava/util/concurrent/ExecutorService;", object, {},
                 /* external */ true, /* is_interface */ true);
  auto* view = make_class("Landroid/view/View;", object, {},
                          /* external */ true);
  auto* app_listener =
      make_class("LAppListener;", object, {},
                 /* external */ false, /* is_interface */ true);
  auto* app_base = make_class("LAppBase;", object, {}, /* external */ false);
  auto* e = make_class("LE;", enum_type, {executor_service},
                       /* external */ false);
  auto* widget = make_class("LWidget;", view, {}, /* external */ false);
  ASSERT_FALSE(type::has_stable_supertypes(type_class(executor_service)));
  ASSERT_FALSE(type::has_stable_supertypes(type_class(view)));

  EXPECT_EQ(type::is_instance_on_device_if_known(e, app_listener), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(widget, app_listener), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(widget, app_base), false);
  // The fixture's `View` does not implement `AutoCloseable`. Unlike
  // `AppListener`, `AutoCloseable` is external, so a newer device could add it
  // as a supertype of `View`.
  auto* auto_closeable =
      make_class("Ljava/lang/AutoCloseable;", object, {},
                 /* external */ true, /* is_interface */ true);
  EXPECT_EQ(type::is_instance_on_device_if_known(widget, auto_closeable),
            std::nullopt);
}

// The fixture makes `Integer` extend the external class `Number` and marks
// `String`, `Void` and `Optional` final. A newer device might change
// `Number`'s supertypes, but the query assumes that the well-known classes
// `String` and `Void` stay final, so neither can become a supertype of
// `Integer`. `Optional` is not a well-known type, so the query does not trust
// its `final` flag and answers unknown for `Integer` against `Optional`.
// Tests against `Void` occur in real code: Kotlin's
// `kotlin.collections.EmptySet` implements `Set<Nothing>`, and `Nothing` has
// no values. `EmptySet.contains(element: Nothing)` compiles to a method that
// takes a `java.lang.Void`, so the generated `contains(Object)` tests its
// argument against `Void` before calling that method:
//
//   public boolean contains(Object o) {
//     if (!(o instanceof Void)) return false;
//     ...
//   }
TEST_F(TypeUtilTest,
       is_instance_on_device_if_known_integer_against_final_external_classes) {
  auto* object = type::java_lang_Object();
  make_class("Ljava/lang/Object;", nullptr, {}, /* external */ true);
  auto* number =
      make_class("Ljava/lang/Number;", object, {}, /* external */ true);
  auto make_final_class = [](const char* name, DexType* super_cls) {
    auto* type = DexType::make_type(name);
    ClassCreator cc(type);
    cc.set_super(super_cls);
    cc.set_access(ACC_PUBLIC | ACC_FINAL);
    cc.set_external();
    cc.create();
    return type;
  };
  auto* integer = make_final_class("Ljava/lang/Integer;", number);
  auto* string = make_final_class("Ljava/lang/String;", object);
  auto* void_type = make_final_class("Ljava/lang/Void;", object);
  auto* optional = make_final_class("Ljava/util/Optional;", object);
  ASSERT_FALSE(type::has_stable_supertypes(type_class(number)));
  ASSERT_TRUE(type::has_stable_supertypes(type_class(string)));
  ASSERT_TRUE(type::has_stable_supertypes(type_class(void_type)));

  EXPECT_EQ(type::is_instance_on_device_if_known(integer, string), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(integer, void_type), false);
  EXPECT_EQ(type::is_instance_on_device_if_known(integer, optional),
            std::nullopt);
}
