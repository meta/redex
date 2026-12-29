/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <optional>
#include <sstream>
#include <string>
#include <vector>

#include "Creators.h"
#include "DexClass.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Show.h"

using namespace keep_rules;

using NameSpec = ClassSpecification::ClassNameSpec;

class ProguardMatcherTest : public RedexTest {
 public:
  static ClassSpecification create_class_spec(
      DexAccessFlags setAccessFlags = DexAccessFlags(0),
      DexAccessFlags unsetAccessFlags = DexAccessFlags(0),
      std::string annotationType = "",
      std::vector<NameSpec> classNames = {},
      std::string extendsAnnotationType = "",
      std::string extendsClassName = "",
      std::vector<MemberSpecification> fieldSpecifications = {},
      std::vector<MemberSpecification> methodSpecifications = {}) {
    ClassSpecification class_spec;
    class_spec.setAccessFlags = setAccessFlags;
    class_spec.unsetAccessFlags = unsetAccessFlags;
    class_spec.annotationType = std::move(annotationType);
    class_spec.classNames = std::move(classNames);
    class_spec.extendsAnnotationType = std::move(extendsAnnotationType);
    class_spec.extendsClassName = std::move(extendsClassName);
    class_spec.fieldSpecifications = std::move(fieldSpecifications);
    class_spec.methodSpecifications = std::move(methodSpecifications);
    return class_spec;
  }

  static ClassSpecification create_class_spec(
      std::vector<NameSpec> classNames) {
    return create_class_spec(DexAccessFlags(0),
                             DexAccessFlags(0),
                             "",
                             std::move(classNames),
                             "",
                             "",
                             {},
                             {});
  }

  static std::unique_ptr<KeepSpec> create_spec(ClassSpecification class_spec) {
    auto res = std::make_unique<KeepSpec>();
    res->class_spec = std::move(class_spec);
    return res;
  }

  static DexClass* create_class(
      const std::string& name,
      std::optional<std::string> super_klass = std::nullopt) {
    auto* existing_type = DexType::get_type(name);
    if (existing_type != nullptr) {
      auto* existing_class = type_class(existing_type);
      if (existing_class != nullptr) {
        return existing_class;
      }
    }

    ClassCreator cc{DexType::make_type(name)};
    cc.set_super(super_klass ? DexType::make_type(*super_klass)
                             : type::java_lang_Object());
    return cc.create();
  }

  static bool matches(const KeepSpec& ks, const std::string& class_name) {
    auto* klass = create_class(class_name);
    return keep_rules::testing::matches(ks, klass);
  }
};

TEST_F(ProguardMatcherTest, DefaultConditionalConsequentRemainsUnconditional) {
  auto* foo = create_class("Lk/Foo;");
  auto* foo_serializer = create_class("Lk/Foo$$serializer;");
  auto* bar_serializer = create_class("Lk/Bar$$serializer;");
  ProguardConfiguration config;
  std::istringstream input(
      "-keep class k.Foo "
      "-if class k.Missing -keep class k.Foo$$serializer "
      "-if class k.Bar -keep class k.Bar$$serializer");
  auto stats = proguard_parser::parse(input, &config);
  EXPECT_EQ(0, stats.parse_errors);
  EXPECT_EQ(2, stats.skipped_if_rules);
  EXPECT_TRUE(config.conditional_rules.empty());
  process_proguard_rules(ProguardMap(), {foo, foo_serializer, bar_serializer},
                         {}, config, false);
  EXPECT_TRUE(root(foo));
  EXPECT_TRUE(root(foo_serializer));
  EXPECT_TRUE(root(bar_serializer));
}

// Make sure we can parse an empty string
TEST_F(ProguardMatcherTest, exact_class) {
  auto ks = create_spec(create_class_spec({NameSpec("Foo", false)}));

  EXPECT_TRUE(matches(*ks, "LFoo;"));
  EXPECT_FALSE(matches(*ks, "LBar;"));
}

TEST_F(ProguardMatcherTest, star_class) {
  {
    auto ks = create_spec(create_class_spec({NameSpec("*", false)}));

    EXPECT_TRUE(matches(*ks, "LFoo;"));
    EXPECT_TRUE(matches(*ks, "LBar;"));
  }

  {
    auto ks = create_spec(create_class_spec({NameSpec("Foo*", false)}));

    EXPECT_TRUE(matches(*ks, "LFoo;"));
    EXPECT_TRUE(matches(*ks, "LFoo1;"));
    EXPECT_FALSE(matches(*ks, "LBar1;"));
  }
}

TEST_F(ProguardMatcherTest, list_class) {
  auto ks = create_spec(
      create_class_spec({NameSpec("Bar", false), NameSpec("Foo", false)}));

  EXPECT_TRUE(matches(*ks, "LFoo;"));
  EXPECT_TRUE(matches(*ks, "LBar;"));
  EXPECT_FALSE(matches(*ks, "LBaz;"));
}

TEST_F(ProguardMatcherTest, list_star_class) {
  auto ks = create_spec(
      create_class_spec({NameSpec("Bar", false), NameSpec("Foo*", false)}));

  EXPECT_TRUE(matches(*ks, "LFoo;"));
  EXPECT_TRUE(matches(*ks, "LFoo2;"));
  EXPECT_TRUE(matches(*ks, "LBar;"));
  EXPECT_FALSE(matches(*ks, "LBaz;"));
}

TEST_F(ProguardMatcherTest, negate_class) {
  auto ks = create_spec(
      create_class_spec({NameSpec("Bar", true), NameSpec("Foo", false)}));

  EXPECT_TRUE(matches(*ks, "LFoo;"));
  EXPECT_FALSE(matches(*ks, "LBar;"));
}

TEST_F(ProguardMatcherTest, negate_star_class) {
  {
    auto ks = create_spec(
        create_class_spec({NameSpec("FooBar", true), NameSpec("Foo*", false)}));

    EXPECT_TRUE(matches(*ks, "LFoo;"));
    EXPECT_TRUE(matches(*ks, "LFoo1;"));
    EXPECT_FALSE(matches(*ks, "LFooBar;"));
    EXPECT_TRUE(matches(*ks, "LFooBar1;"));
  }

  {
    auto ks = create_spec(
        create_class_spec({NameSpec("FooB*", true), NameSpec("Foo*", false)}));

    EXPECT_TRUE(matches(*ks, "LFoo;"));
    EXPECT_TRUE(matches(*ks, "LFoo1;"));
    EXPECT_FALSE(matches(*ks, "LFooBar;"));
    EXPECT_FALSE(matches(*ks, "LFooBaz;"));
  }

  {
    auto ks = create_spec(
        create_class_spec({NameSpec("Foo*", false), NameSpec("FooBar", true)}));

    EXPECT_TRUE(matches(*ks, "LFoo;"));
    EXPECT_TRUE(matches(*ks, "LFoo1;"));
    EXPECT_TRUE(matches(*ks, "LFooBar;"));
    EXPECT_TRUE(matches(*ks, "LFooBaz;"));
  }
}

TEST_F(ProguardMatcherTest, negate_class_longer_list) {
  auto ks = create_spec(create_class_spec({
      NameSpec("F*", true),
      NameSpec("H*", false),
      NameSpec("HA*", true), // Should not matter, above applies first.
      NameSpec("Ioo*", true),
      NameSpec("I*", false),
      NameSpec("Joo*", true),
      NameSpec("J*", false),
  }));

  EXPECT_FALSE(matches(*ks, "LFoo;"));

  EXPECT_TRUE(matches(*ks, "LHoo;"));
  EXPECT_TRUE(matches(*ks, "LHA;"));

  EXPECT_TRUE(matches(*ks, "LI;"));
  EXPECT_TRUE(matches(*ks, "LIo;"));
  EXPECT_TRUE(matches(*ks, "LIo1;"));
  EXPECT_FALSE(matches(*ks, "LIoo;"));
  EXPECT_FALSE(matches(*ks, "LIoo1;"));

  EXPECT_TRUE(matches(*ks, "LJ;"));
  EXPECT_TRUE(matches(*ks, "LJo;"));
  EXPECT_TRUE(matches(*ks, "LJo1;"));
  EXPECT_FALSE(matches(*ks, "LJoo;"));
  EXPECT_FALSE(matches(*ks, "LJoo1;"));
}

// Compose library rules use `...` against every method of every class. A
// method with many reference parameters must not make matching blow up.
TEST_F(ProguardMatcherTest, any_args_many_reference_params) {
  constexpr auto rule =
      "-assumenosideeffects class * {\n"
      "  static androidx.compose.animation."
      "LookaheadAnimationVisualDebugConfig *(...);\n"
      "}\n";
  ProguardConfiguration pg_config;
  std::istringstream rule_text(rule);
  auto stats = proguard_parser::parse(rule_text, &pg_config);
  ASSERT_EQ(stats.parse_errors, 0u);

  const std::vector<const char*> params(32, "Ljava/lang/Object;");
  auto make_static = [&](const char* name, const char* rtype) {
    return DexMethod::make_method("LFoo;", name, rtype, params)
        ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                        /* is_virtual */ false);
  };
  ClassCreator cc{DexType::make_type("LFoo;")};
  cc.set_super(type::java_lang_Object());
  auto* config = make_static(
      "config",
      "Landroidx/compose/animation/LookaheadAnimationVisualDebugConfig;");
  auto* other = make_static("other", "V");
  cc.add_method(config);
  cc.add_method(other);
  Scope scope{cc.create()};

  ProguardMap pg_map;
  apply_deobfuscated_names({scope}, pg_map);
  process_proguard_rules(pg_map, scope, /* external_classes */ {}, pg_config,
                         /* keep_all_annotation_classes */ true);

  EXPECT_TRUE(config->rstate.assumenosideeffects());
  EXPECT_FALSE(other->rstate.assumenosideeffects());
}

// `return null` gives a member of a reference type the value null. A member of
// a primitive type cannot hold null, so the rule gives it no value.
TEST_F(ProguardMatcherTest, assume_null_value) {
  constexpr auto rules =
      "-assumenosideeffects class * {\n"
      "  static androidx.compose.animation."
      "LookaheadAnimationVisualDebugConfig *(...) return null;\n"
      "}\n"
      "-assumevalues class Foo {\n"
      "  static int count() return null;\n"
      "  static java.lang.Object obj return null;\n"
      "}\n";
  ProguardConfiguration pg_config;
  std::istringstream rule_text(rules);
  auto stats = proguard_parser::parse(rule_text, &pg_config);
  ASSERT_EQ(stats.parse_errors, 0u);

  ClassCreator cc{DexType::make_type("LFoo;")};
  cc.set_super(type::java_lang_Object());
  auto* config = DexMethod::make_method(
                     "LFoo;.config:()Landroidx/compose/animation/"
                     "LookaheadAnimationVisualDebugConfig;")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                                     /* is_virtual */ false);
  auto* count = DexMethod::make_method("LFoo;.count:()I")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                                    /* is_virtual */ false);
  auto* obj = DexField::make_field("LFoo;.obj:Ljava/lang/Object;")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  cc.add_method(config);
  cc.add_method(count);
  cc.add_field(obj);
  Scope scope{cc.create()};

  ProguardMap pg_map;
  apply_deobfuscated_names({scope}, pg_map);
  process_proguard_rules(pg_map, scope, /* external_classes */ {}, pg_config,
                         /* keep_all_annotation_classes */ true);

  EXPECT_TRUE(config->rstate.assumenosideeffects());
  auto* config_value = g_redex->get_return_value(config);
  ASSERT_NE(config_value, nullptr);
  EXPECT_EQ(config_value->value_type, keep_rules::AssumeReturnValue::ValueNull);
  EXPECT_EQ(g_redex->get_return_value(count), nullptr);
  auto* obj_value = g_redex->get_field_value(obj);
  ASSERT_NE(obj_value, nullptr);
  EXPECT_EQ(obj_value->value_type, keep_rules::AssumeReturnValue::ValueNull);
}

// `includedescriptorclasses` keeps the classes named in the descriptors of the
// members a rule keeps, including the element classes of array types:
//
//   class Holder { native Other[][] bind(Peer[] peers); }
//
// Native code registers `bind` by its signature
// `([Lcom/example/Peer;)[[Lcom/example/Other;`, so neither `Peer` nor `Other`
// may be renamed.
TEST_F(ProguardMatcherTest, includedescriptorclasses_keeps_array_elements) {
  auto* peer = create_class("Lcom/example/Peer;");
  auto* other = create_class("Lcom/example/Other;");
  ClassCreator holder_creator{DexType::make_type("Lcom/example/Holder;")};
  holder_creator.set_super(type::java_lang_Object());
  holder_creator.add_method(
      DexMethod::make_method(
          "Lcom/example/Holder;.bind:([Lcom/example/Peer;)[[Lcom/example/"
          "Other;")
          ->make_concrete(ACC_PUBLIC | ACC_NATIVE, /* is_virtual */ true));
  auto* holder = holder_creator.create();

  ProguardConfiguration pg_config;
  std::istringstream rules(
      "-keepclasseswithmembernames,includedescriptorclasses class * {\n"
      "  native <methods>;\n"
      "}\n");
  proguard_parser::parse(rules, &pg_config);
  ASSERT_TRUE(pg_config.ok);

  Scope scope{peer, other, holder};
  ProguardMap pg_map;
  apply_deobfuscated_names({scope}, pg_map);
  process_proguard_rules(pg_map, scope, /* external_classes */ {}, pg_config,
                         /* keep_all_annotation_classes */ false);

  EXPECT_FALSE(can_rename(peer));
  EXPECT_FALSE(can_rename(other));
}

// Keep rules with a wildcard class name are matched in parallel. A rule that
// matches a class also applies its member specifications to the members of the
// class's superclasses, so rules matching different subclasses write the keep
// state of the same superclass members concurrently.
TEST_F(ProguardMatcherTest, parallel_rules_keep_shared_superclass_members) {
  constexpr size_t kMethods = 64;
  constexpr size_t kSubclasses = 32;
  const std::string base_name = "Lcom/redextest/Base;";

  Scope scope;
  ClassCreator base_creator(DexType::make_type(base_name));
  base_creator.set_super(type::java_lang_Object());
  std::vector<DexMethod*> base_methods;
  for (size_t i = 0; i < kMethods; ++i) {
    auto* method =
        DexMethod::make_method(base_name + ".m" + std::to_string(i) + ":()V")
            ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
    method->set_deobfuscated_name(show(method));
    base_creator.add_method(method);
    base_methods.push_back(method);
  }
  scope.push_back(base_creator.create());

  std::ostringstream rules;
  for (size_t i = 0; i < kSubclasses; ++i) {
    auto sub = "Sub" + std::to_string(i) + "X";
    scope.push_back(create_class("Lcom/redextest/" + sub + ";", base_name));
    rules << (i % 2 == 0 ? "-keep" : "-keep,allowshrinking")
          << " class com.redextest." << sub << "* { <methods>; }\n";
  }

  ProguardConfiguration config;
  std::istringstream rules_stream(rules.str());
  proguard_parser::parse(rules_stream, &config);
  ASSERT_TRUE(config.ok);
  process_proguard_rules(ProguardMap(), scope, {}, config,
                         /* keep_all_annotation_classes */ false);

  // A -keep rule without allowshrinking matches every Base method.
  for (const auto* method : base_methods) {
    EXPECT_FALSE(method->rstate.can_delete()) << show(method);
  }
}

// A -keep,includedescriptorclasses rule keeps the classes in the descriptors of
// the members it keeps. Rules matching different classes keep the same
// descriptor class concurrently with a rule that matches it directly.
TEST_F(ProguardMatcherTest, parallel_rules_keep_shared_descriptor_class) {
  constexpr size_t kHolders = 32;
  const std::string desc_name = "Lcom/redextest/Desc;";

  Scope scope;
  auto* desc = create_class(desc_name);
  scope.push_back(desc);

  std::ostringstream rules;
  rules << "-keep class com.redextest.Desc* { *; }\n";
  for (size_t i = 0; i < kHolders; ++i) {
    auto holder = "Holder" + std::to_string(i) + "X";
    auto holder_name = "Lcom/redextest/" + holder + ";";
    ClassCreator holder_creator(DexType::make_type(holder_name));
    holder_creator.set_super(type::java_lang_Object());
    auto* use =
        DexMethod::make_method(holder_name + ".use:(" + desc_name + ")V")
            ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
    use->set_deobfuscated_name(show(use));
    holder_creator.add_method(use);
    scope.push_back(holder_creator.create());
    rules << "-keep,includedescriptorclasses class com.redextest." << holder
          << "* { <methods>; }\n";
  }

  ProguardConfiguration config;
  std::istringstream rules_stream(rules.str());
  proguard_parser::parse(rules_stream, &config);
  ASSERT_TRUE(config.ok);
  process_proguard_rules(ProguardMap(), scope, {}, config,
                         /* keep_all_annotation_classes */ false);

  EXPECT_FALSE(desc->rstate.can_delete());
  EXPECT_FALSE(desc->rstate.can_rename());
}

// `includedescriptorclasses` keeps the classes in a kept member's descriptor.
// The member's own class is not part of its descriptor, and
// `-keepclassmembers` keeps no class, so `A` stays removable and renamable.
TEST_F(ProguardMatcherTest, includedescriptorclasses_method_keeps_no_owner) {
  auto* arg_cls = create_class("LArg;");
  auto* ret_cls = create_class("LRet;");
  ClassCreator creator{DexType::make_type("LA;")};
  creator.set_super(type::java_lang_Object());
  auto* method = DexMethod::make_method("LA;.f:(LArg;)LRet;")
                     ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  creator.add_method(method);
  auto* a_cls = creator.create();

  auto pg_config = process_and_get_proguard_config({{a_cls, arg_cls, ret_cls}},
                                                   R"(
    -keepclassmembers,includedescriptorclasses class A { Ret f(Arg); }
  )");
  ASSERT_TRUE(pg_config->ok);

  EXPECT_TRUE(root(method));
  EXPECT_TRUE(root(arg_cls));
  EXPECT_TRUE(root(ret_cls));
  EXPECT_TRUE(can_delete(a_cls));
  EXPECT_TRUE(can_rename(a_cls));
}

TEST_F(ProguardMatcherTest, includedescriptorclasses_field_keeps_no_owner) {
  auto* type_cls = create_class("LT;");
  ClassCreator creator{DexType::make_type("LA;")};
  creator.set_super(type::java_lang_Object());
  auto* field = DexField::make_field("LA;.f:LT;")->make_concrete(ACC_PUBLIC);
  creator.add_field(field);
  auto* a_cls = creator.create();

  auto pg_config = process_and_get_proguard_config({{a_cls, type_cls}}, R"(
    -keepclassmembers,includedescriptorclasses class A { T f; }
  )");
  ASSERT_TRUE(pg_config->ok);

  EXPECT_TRUE(root(field));
  EXPECT_TRUE(root(type_cls));
  EXPECT_TRUE(can_delete(a_cls));
  EXPECT_TRUE(can_rename(a_cls));
}

// A keep rule also keeps the matching members a class inherits. Their
// declaring superclass is not part of their descriptors, so the rule does not
// keep `A`, although it keeps `B`.
TEST_F(ProguardMatcherTest,
       includedescriptorclasses_inherited_method_keeps_no_owner) {
  auto* ret_cls = create_class("LRet;");
  ClassCreator creator{DexType::make_type("LA;")};
  creator.set_super(type::java_lang_Object());
  auto* method = DexMethod::make_method("LA;.f:()LRet;")
                     ->make_concrete(ACC_PUBLIC, /* is_virtual */ true);
  creator.add_method(method);
  auto* a_cls = creator.create();
  auto* b_cls = create_class("LB;", "LA;");

  auto pg_config = process_and_get_proguard_config({{a_cls, b_cls, ret_cls}},
                                                   R"(
    -keep,includedescriptorclasses class B { Ret f(); }
  )");
  ASSERT_TRUE(pg_config->ok);

  EXPECT_TRUE(root(b_cls));
  EXPECT_TRUE(root(method));
  EXPECT_TRUE(root(ret_cls));
  EXPECT_TRUE(can_delete(a_cls));
  EXPECT_TRUE(can_rename(a_cls));
}
