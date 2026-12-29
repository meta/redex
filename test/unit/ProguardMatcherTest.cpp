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
#include "DexAnnotation.h"
#include "DexClass.h"
#include "ProguardConditional.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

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

namespace {
using conditional::Captures;
using conditional::ClassIndex;
using conditional::CompiledCondition;

class CompiledConditionalTest : public ProguardMatcherTest {
 public:
  static ClassSpecification condition(const std::string& text) {
    std::istringstream input(text + " -keep class Target");
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    auto stats = proguard_parser::parse(input, &config);
    EXPECT_EQ(0, stats.parse_errors);
    EXPECT_EQ(1, config.conditional_rules.size());
    return config.conditional_rules.at(0).if_spec;
  }

  static DexField* field(DexClass* cls,
                         const std::string& name,
                         DexAccessFlags access = ACC_PUBLIC | ACC_STATIC) {
    auto* result = DexField::make_field(name)->make_concrete(access);
    result->set_deobfuscated_name(name);
    cls->add_field(result);
    return result;
  }
  static DexMethod* method(DexClass* cls, const std::string& name) {
    auto* result =
        DexMethod::make_method(name)->make_concrete(ACC_PUBLIC, false);
    result->set_deobfuscated_name(name);
    cls->add_method(result);
    return result;
  }
  // Stands in for production's ProGuard-map and class-hierarchy lookups.
  static ClassIndex index_of(const std::vector<DexClass*>& classes) {
    return {classes,
            [classes](const std::string& descriptor) -> const DexType* {
              if (auto* type = DexType::get_type(descriptor)) {
                return type;
              }
              for (auto* cls : classes) {
                if (cls->get_deobfuscated_name_or_empty() == descriptor) {
                  return cls->get_type();
                }
              }
              return nullptr;
            },
            [classes](const DexType* parent) {
              std::vector<DexClass*> result;
              for (auto* cls : classes) {
                if (cls->get_type() != parent &&
                    type::check_cast(cls->get_type(), parent)) {
                  result.push_back(cls);
                }
              }
              return result;
            }};
  }
  static std::vector<Captures> captures(const CompiledCondition& compiled,
                                        const ClassIndex& index) {
    std::vector<Captures> result;
    for (const auto& binding : compiled.match(index).bindings) {
      result.push_back(binding.captures);
    }
    return result;
  }
};
} // namespace

TEST_F(CompiledConditionalTest, LazyClassCaptures) {
  auto* cls = create_class("Lp/A$B$C;");
  CompiledCondition compiled(condition("-if class p.A**$*"));
  EXPECT_EQ((std::vector<Captures>{{"", "B$C"}}),
            captures(compiled, index_of({cls})));
}

TEST_F(CompiledConditionalTest, MultipleFieldWitnessesAndTypeBeforeName) {
  auto* cls = create_class("Lp/M2;");
  field(cls, "Lp/M2;.na:Lp/X2a;");
  field(cls, "Lp/M2;.nb:Lp/X2b;");
  CompiledCondition compiled(condition("-if class p.M2 { static p.X2* *; }"));
  EXPECT_EQ((std::vector<Captures>{{"a", "na"}, {"b", "nb"}}),
            captures(compiled, index_of({cls})));
}

TEST_F(CompiledConditionalTest, ReturnNameArgumentsAndMemberSourceOrder) {
  auto* cls = create_class("Lp/M4;");
  method(cls, "Lp/M4;.getThing:([Ljava/lang/String;I)I");
  field(cls, "Lp/M4;.nmSuffix:Ljava/lang/String;");
  CompiledCondition compiled(
      condition("-if class p.M4 { % get*(***,%); java.lang.String nm*; }"));
  EXPECT_EQ((std::vector<Captures>{
                {"int", "Thing", "java.lang.String[]", "int", "Suffix"}}),
            captures(compiled, index_of({cls})));
  CompiledCondition ellipsis(
      condition("-if class p.M4 { % getThing(...); java.lang.String nm*; }"));
  EXPECT_EQ(2, ellipsis.capture_count());
  EXPECT_EQ((std::vector<Captures>{{"int", "Suffix"}}),
            captures(ellipsis, index_of({cls})));
}

TEST_F(CompiledConditionalTest, CandidateSelectionAndFullCondition) {
  auto* root = create_class("Lp/Root;");
  auto* child = create_class("Lp/Child;", "Lp/Root;");
  auto* grandchild = create_class("Lp/Grandchild;", "Lp/Child;");
  auto* unrelated = create_class("Lp/Unrelated;");
  auto index = index_of({root, child, grandchild, unrelated});
  auto exact = condition("-if class p.Child");
  EXPECT_FALSE(CompiledCondition(exact).class_capture());
  EXPECT_EQ((std::vector<DexClass*>{child}), index.candidates(exact));
  auto derived = condition("-if class * extends p.Root");
  EXPECT_EQ(2, index.candidates(derived).size());
  EXPECT_EQ(2, CompiledCondition(derived).match(index).bindings.size());
  auto guarded = condition("-if public class p.Child");
  EXPECT_TRUE(CompiledCondition(guarded).match(index).bindings.empty());
}

TEST_F(CompiledConditionalTest, AnyMemberMeansFieldOrMethodAndDeduplicates) {
  auto* only_method = create_class("Lp/OnlyMethod;");
  method(only_method, "Lp/OnlyMethod;.run:()V");
  auto* only_field = create_class("Lp/OnlyField;");
  field(only_field, "Lp/OnlyField;.a:I");
  field(only_field, "Lp/OnlyField;.b:I");
  auto* empty = create_class("Lp/Empty;");
  CompiledCondition compiled(condition("-if class * { *; }"));
  EXPECT_EQ(std::optional<size_t>{0}, compiled.class_capture());
  EXPECT_EQ(2, compiled.match(index_of({only_method, only_field, empty}))
                   .bindings.size());
  CompiledCondition static_member(condition("-if class * { static *; }"));
  EXPECT_TRUE(static_member.match(index_of({only_method})).bindings.empty());
  EXPECT_EQ(1, static_member.match(index_of({only_field})).bindings.size());
}

TEST_F(CompiledConditionalTest, DeobfuscatedNamesAndFailedWitnessIsolation) {
  auto* cls = create_class("La;");
  cls->set_deobfuscated_name("Lp/Original;");
  auto* a = field(cls, "La;.a:I");
  a->set_deobfuscated_name("Lp/Original;.wrong:Lp/XBad;");
  auto* b = field(cls, "La;.b:I");
  b->set_deobfuscated_name("Lp/Original;.goodName:Lp/XGood;");
  CompiledCondition compiled(condition("-if class p.Original { p.X* good*; }"));
  EXPECT_EQ((std::vector<Captures>{{"Good", "Name"}}),
            captures(compiled, index_of({cls})));
}

TEST_F(CompiledConditionalTest, BindingLimitHasDiagnostic) {
  auto* cls = create_class("Lp/Large;");
  for (size_t i = 0; i < 1024; ++i) {
    field(cls, "Lp/Large;.f" + std::to_string(i) + ":I");
  }
  CompiledCondition compiled(condition("-if class p.Large { int *; }"));
  auto result = compiled.match(index_of({cls}));
  EXPECT_EQ(1024, result.bindings.size());
  EXPECT_FALSE(result.exceeded);
  field(cls, "Lp/Large;.f1024:I");
  result = compiled.match(index_of({cls}));
  EXPECT_TRUE(result.bindings.empty());
  EXPECT_TRUE(result.exceeded);
  result = compiled.match(index_of({cls}), true);
  EXPECT_EQ(1, result.bindings.size());
  EXPECT_FALSE(result.exceeded);
  std::vector<bool> unused(compiled.capture_count(), false);
  result = compiled.match(index_of({cls}), false, &unused);
  EXPECT_EQ(1, result.bindings.size());
  EXPECT_FALSE(result.exceeded);
}

TEST_F(CompiledConditionalTest, AnnotationGuardsAndExternalHierarchy) {
  auto* root = create_class("Lp/External;");
  create_class("Lp/Bridge;", "Lp/External;");
  auto* child = create_class("Lp/Child;", "Lp/Bridge;");
  auto annotate = [](DexClass* cls, const std::string& name) {
    auto set = std::make_unique<DexAnnotationSet>();
    set->add_annotation(
        std::make_unique<DexAnnotation>(DexType::make_type(name), DAV_RUNTIME));
    EXPECT_TRUE(cls->attach_annotation_set(std::move(set)));
  };
  annotate(root, "Lp/ParentTag;");
  annotate(child, "Lp/ChildTag;");
  field(child, "Lp/Child;.value:I");
  auto index = index_of({child});
  auto spec =
      condition("-if @p.Child* class * extends @p.Parent* p.External { *; }");
  EXPECT_EQ((std::vector<DexClass*>{child}), index.candidates(spec));
  EXPECT_EQ((std::vector<Captures>{{"Tag", "p.Child", "Tag"}}),
            captures(CompiledCondition(spec), index));
  CompiledCondition missing(condition("-if @p.Missing class p.Child"));
  EXPECT_TRUE(missing.match(index).bindings.empty());
}

TEST_F(CompiledConditionalTest, AnyMemberSharesAnnotationCaptureIndex) {
  auto* cls = create_class("Lp/Members;");
  auto* member =
      dynamic_cast<DexMethod*>(DexMethod::make_method("Lp/Members;.run:()V"));
  ASSERT_NE(nullptr, member);
  auto set = std::make_unique<DexAnnotationSet>();
  set->add_annotation(std::make_unique<DexAnnotation>(
      DexType::make_type("Lp/TagOne;"), DAV_RUNTIME));
  ASSERT_TRUE(member->attach_annotation_set(std::move(set)));
  cls->add_method(member->make_concrete(ACC_PUBLIC, false));
  CompiledCondition compiled(condition("-if class p.Members { @p.Tag* *; }"));
  EXPECT_EQ(1, compiled.capture_count());
  EXPECT_EQ((std::vector<Captures>{{"One"}}),
            captures(compiled, index_of({cls})));
}

TEST_F(CompiledConditionalTest, DeobfuscatedAncestorName) {
  auto* ancestor = create_class("Lx;");
  ancestor->set_deobfuscated_name("Lp/OriginalAncestor;");
  auto* cls = create_class("Lp/Child;", "Lx;");
  CompiledCondition compiled(
      condition("-if class * extends p.OriginalAncestor"));
  auto result = compiled.match(index_of({cls, ancestor}));
  ASSERT_EQ(1, result.bindings.size());
  EXPECT_EQ(cls, result.bindings.front().cls);
}

TEST_F(CompiledConditionalTest, ParallelBindingLimitAndFirstWitness) {
  std::vector<DexClass*> classes(8194);
  for (size_t i = 0; i < classes.size(); ++i) {
    classes[i] = create_class("Lp/Parallel" + std::to_string(i) + ";");
  }
  field(classes.at(4097), "Lp/Parallel4097;.a:I");
  field(classes.at(4097), "Lp/Parallel4097;.b:I");
  for (size_t i = 0; i < 1025; ++i) {
    field(classes.at(8193), "Lp/Parallel8193;.f" + std::to_string(i) + ":I");
  }
  auto index = index_of(classes);
  CompiledCondition compiled(condition("-if class * { int *; }"));
  auto result = compiled.match(index);
  EXPECT_TRUE(result.bindings.empty());
  EXPECT_TRUE(result.exceeded);
  result = compiled.match(index, true);
  ASSERT_EQ(1, result.bindings.size());
  EXPECT_EQ(classes.at(4097), result.bindings.front().cls);
  EXPECT_FALSE(result.exceeded);
  std::vector<bool> unused(compiled.capture_count(), false);
  result = compiled.match(index, false, &unused);
  EXPECT_EQ(2, result.bindings.size());
  EXPECT_FALSE(result.exceeded);
}

TEST_F(CompiledConditionalTest, EmptyArgumentsOnlyMatchZeroArgumentMethods) {
  auto* zero = create_class("Lp/ZeroArgs;");
  method(zero, "Lp/ZeroArgs;.f:()V");
  auto* one = create_class("Lp/OneArg;");
  method(one, "Lp/OneArg;.f:(I)V");
  auto index = index_of({zero, one});
  CompiledCondition exact(condition("-if class p.* { void f(); }"));
  auto matches = exact.match(index);
  ASSERT_EQ(1, matches.bindings.size());
  EXPECT_EQ(zero, matches.bindings.front().cls);
  EXPECT_EQ((std::vector<Captures>{{"ZeroArgs"}}), captures(exact, index));
  CompiledCondition any(condition("-if class p.* { void f(...); }"));
  EXPECT_EQ(2, any.match(index).bindings.size());
  CompiledCondition member(condition("-if class p.* { <methods>; }"));
  EXPECT_EQ(2, member.match(index).bindings.size());
}

TEST_F(CompiledConditionalTest, UpstreamFixturesResolveEveryExpectedClass) {
  auto* nested = create_class("Lp/A$B$C;");
  auto* fields = create_class("Lp/M2;");
  field(fields, "Lp/M2;.a:Lp/X2a;");
  field(fields, "Lp/M2;.b:Lp/X2b;");
  auto* members = create_class("Lp/M4;");
  method(members, "Lp/M4;.get4:(I)I");
  field(members, "Lp/M4;.nmSuffix:Ljava/lang/String;");
  auto index = index_of({nested, fields, members});
  struct Case {
    std::string rules;
    std::vector<std::string> expected;
  };
  for (const auto& test : std::vector<Case>{
           {"-if class p.A**$* -keep class p.K<2>", {"p.KB$C"}},
           {"-if class p.M2 { static p.X2* *; } -keep class p.K2<1>",
            {"p.K2a", "p.K2b"}},
           {"-if class p.M2 { static p.X2* *; } -keep class p.K2<2>",
            {"p.K2a", "p.K2b"}},
           {"-if class p.M4 { % get4(...); } -keep class p.K4<1>", {"p.K4int"}},
           {"-if class p.M4 { % get4(...); java.lang.String nm*; } "
            "-keep class p.K4C<2>",
            {"p.K4CSuffix"}}}) {
    SCOPED_TRACE(test.rules);
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input(test.rules);
    auto stats = proguard_parser::parse(input, &config);
    ASSERT_EQ(0, stats.parse_errors);
    ASSERT_EQ(1, config.conditional_rules.size());
    const auto& rule = config.conditional_rules.front();
    std::vector<std::string> actual;
    for (const auto& binding : rule.condition().match(index).bindings) {
      auto effect = rule.keep_template().resolve(binding.captures);
      actual.push_back(effect->class_spec.classNames.front().name);
    }
    EXPECT_EQ(test.expected, actual);
  }
}

TEST_F(CompiledConditionalTest,
       TypedSubstitutionKeepsPrimitiveAndArrayMethods) {
  auto* source = create_class("Lp/Source;");
  field(source, "Lp/Source;.number:I");
  field(source, "Lp/Source;.strings:[Ljava/lang/String;");
  auto* target = create_class("Lp/Target;");
  auto* set = method(target, "Lp/Target;.set:(I)V");
  auto* set_array = method(target, "Lp/Target;.set:([Ljava/lang/String;)V");
  auto* put = method(target, "Lp/Target;.put:([Ljava/lang/String;)V");
  auto* wrong = method(target, "Lp/Target;.set:(Ljava/lang/String;)V");
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class p.Source { *** *; } "
      "-keepclassmembers class p.Target { void set(<1>); } "
      "-if class p.Source { *** strings; } "
      "-keepclassmembers class p.Target { void put(<1>); }");
  auto stats = proguard_parser::parse(input, &config);
  ASSERT_EQ(0, stats.parse_errors);
  ASSERT_EQ(2, config.conditional_rules.size());
  auto index = index_of({source, target});
  std::vector<std::string> descriptors;
  for (const auto& rule : config.conditional_rules) {
    for (const auto& binding : rule.condition().match(index).bindings) {
      auto effect = rule.keep_template().resolve(binding.captures);
      descriptors.push_back(
          effect->class_spec.methodSpecifications.front().descriptor);
      config.keep_rules.emplace(std::move(effect));
    }
  }
  EXPECT_EQ((std::vector<std::string>{"(I)V", "([Ljava/lang/String;)V",
                                      "([Ljava/lang/String;)V"}),
            descriptors);
  process_proguard_rules(ProguardMap(), {source, target}, {}, config, false);
  EXPECT_TRUE(impl::KeepState::has_keep(set));
  EXPECT_TRUE(impl::KeepState::has_keep(set_array));
  EXPECT_TRUE(impl::KeepState::has_keep(put));
  EXPECT_FALSE(impl::KeepState::has_keep(wrong));
  EXPECT_FALSE(impl::KeepState::has_keep(target));
}

TEST_F(CompiledConditionalTest,
       CompiledTemplatesPreserveFlavorAndRenderAllParts) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class p.Source* "
      "-keepclasseswithmembernames,allowoptimization,includedescriptorclasses "
      "@p.<1> class p.Target<1>,!p.Excluded<1> extends @p.<1> p.Base<1> "
      "{ @p.<1> <1>[] field<1>; <1> method<1>(<1>[],<1>); void <init>(); "
      "*** get<1>(%[],...); }");
  auto stats = proguard_parser::parse(input, &config, "template.pro");
  ASSERT_EQ(0, stats.parse_errors);
  ASSERT_EQ(1, config.conditional_rules.size());
  auto effect =
      config.conditional_rules.front().keep_template().resolve({"int"});
  const auto& spec = effect->class_spec;
  EXPECT_EQ("Lp/int;", spec.annotationType);
  EXPECT_EQ((std::vector<NameSpec>{NameSpec("p.Targetint", false),
                                   NameSpec("p.Excludedint", true)}),
            spec.classNames);
  EXPECT_EQ("Lp/int;", spec.extendsAnnotationType);
  EXPECT_EQ("p.Baseint", spec.extendsClassName);
  ASSERT_EQ(1, spec.fieldSpecifications.size());
  EXPECT_EQ("[I", spec.fieldSpecifications.front().descriptor);
  EXPECT_EQ("fieldint", spec.fieldSpecifications.front().name);
  EXPECT_EQ("Lp/int;", spec.fieldSpecifications.front().annotationType);
  ASSERT_EQ(3, spec.methodSpecifications.size());
  EXPECT_EQ("([%...)***", spec.methodSpecifications[1].descriptor);
  EXPECT_EQ("<init>", spec.methodSpecifications.front().name);
  EXPECT_EQ("()V", spec.methodSpecifications.front().descriptor);
  EXPECT_EQ("([II)I", spec.methodSpecifications.back().descriptor);
  EXPECT_EQ("methodint", spec.methodSpecifications.back().name);
  EXPECT_TRUE(effect->mark_conditionally);
  EXPECT_TRUE(effect->allowshrinking);
  EXPECT_TRUE(effect->allowoptimization);
  EXPECT_TRUE(effect->includedescriptorclasses);
  EXPECT_EQ("template.pro", effect->source_filename);
  auto second = config.conditional_rules.front().keep_template().resolve(
      {"java.lang.String[]"});
  EXPECT_EQ("[[Ljava/lang/String;",
            second->class_spec.fieldSpecifications.front().descriptor);
}

TEST_F(CompiledConditionalTest, TemplatesValidateMultiDigitReferencesOnce) {
  KeepSpec spec;
  spec.source_line = 1;
  spec.class_spec.classNames.emplace_back("p.K<12>$<1>$<12>", false);
  conditional::CompiledKeepTemplate compiled(spec, 12);
  Captures values(12, "unused");
  values[0] = "first";
  values[11] = "last";
  EXPECT_EQ("p.Klast$first$last",
            compiled.resolve(values)->class_spec.classNames.front().name);
  std::vector<bool> used(12, false);
  used[0] = used[11] = true;
  EXPECT_EQ(used, compiled.used_captures());
  spec.class_spec.classNames.front().name = "p.Modified";
  EXPECT_EQ("p.Klast$first$last",
            compiled.resolve(values)->class_spec.classNames.front().name);
}

TEST_F(CompiledConditionalTest,
       InvalidReferencesAreParseErrorsAndParsingContinues) {
  for (const auto& consequent :
       {"-keep class p.K<2>", "-keep class p.K<0>",
        "-keep class p.K<9999999999999999999999999999999999999>",
        "-keep class p.Target { <2> field; }",
        "-keep class p.Target { void method(<2>); }",
        "-keep class p.Target { @p.Tag<2> int field; }"}) {
    SCOPED_TRACE(consequent);
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input(std::string("-if class p.Source* ") + consequent +
                             " -keep class p.Unconditional");
    auto stats = proguard_parser::parse(input, &config);
    EXPECT_EQ(1, stats.parse_errors);
    EXPECT_EQ(1, stats.skipped_if_rules);
    EXPECT_FALSE(config.ok);
    EXPECT_TRUE(config.conditional_rules.empty());
    ASSERT_EQ(1, config.keep_rules.size());
    EXPECT_EQ("p.Unconditional",
              config.keep_rules.elements()
                  .front()
                  ->class_spec.classNames.front()
                  .name);
  }
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class p.M4 { % get4(...); java.lang.String nm*; } "
      "-keep class p.K4D<3>");
  EXPECT_EQ(1, proguard_parser::parse(input, &config).parse_errors);
  EXPECT_FALSE(config.ok);
  EXPECT_TRUE(config.conditional_rules.empty());
}

TEST_F(CompiledConditionalTest, ConservativeTemplatePreservesLiteralNames) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class big.* { static int f*; } "
      "-keep class big.Kf<2> { int value<2>; void get<2>(); }");
  ASSERT_EQ(0, proguard_parser::parse(input, &config).parse_errors);
  ASSERT_EQ(1, config.conditional_rules.size());
  auto widened =
      config.conditional_rules.front().keep_template().conservative();
  ASSERT_EQ(1, widened->class_spec.classNames.size());
  EXPECT_EQ("big.Kf**", widened->class_spec.classNames[0].name);
  EXPECT_EQ("value*", widened->class_spec.fieldSpecifications[0].name);
  EXPECT_EQ("get*", widened->class_spec.methodSpecifications[0].name);
}

TEST_F(CompiledConditionalTest, ConservativeGuardsAndNegativeNames) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class p.Source* "
      "-keep @p.<1> class p.K<1>Tail,!p.Excluded<1>,!p.Fixed "
      "extends @p.Fixed p.Base<1> "
      "{ @p.<1> <1> value<1>Tail; @p.Fixed void method<1>(); }");
  ASSERT_EQ(0, proguard_parser::parse(input, &config).parse_errors);
  const auto& compiled = config.conditional_rules.front().keep_template();
  auto wide = compiled.conservative();
  const auto& spec = wide->class_spec;
  EXPECT_EQ((std::vector<NameSpec>{{"p.K**Tail", false}, {"p.Fixed", true}}),
            spec.classNames);
  EXPECT_TRUE(spec.annotationType.empty());
  EXPECT_TRUE(spec.extendsAnnotationType.empty());
  EXPECT_TRUE(spec.extendsClassName.empty());
  EXPECT_TRUE(spec.fieldSpecifications.front().annotationType.empty());
  EXPECT_EQ("value*Tail", spec.fieldSpecifications.front().name);
  EXPECT_EQ("***", spec.fieldSpecifications.front().descriptor);
  EXPECT_EQ("Lp/Fixed;", spec.methodSpecifications.front().annotationType);
  EXPECT_EQ("method*", spec.methodSpecifications.front().name);
  EXPECT_EQ("()V", spec.methodSpecifications.front().descriptor);
  KeepSpec negative;
  negative.source_line = 1;
  negative.class_spec.classNames.emplace_back("p.Excluded<1>", true);
  negative.class_spec.extendsAnnotationType = "Lp/<1>;";
  negative.class_spec.extendsClassName = "p.Base";
  auto widened = conditional::CompiledKeepTemplate(negative, 1).conservative();
  EXPECT_EQ((std::vector<NameSpec>{{"**", false}}),
            widened->class_spec.classNames);
  EXPECT_TRUE(widened->class_spec.extendsAnnotationType.empty());
  EXPECT_EQ("p.Base", widened->class_spec.extendsClassName);
}

TEST_F(CompiledConditionalTest, ConstantAndIdentityTemplatePredicates) {
  for (const auto& [keep, identity] : std::vector<std::pair<std::string, bool>>{
           {"class <1>", true},
           {"class !<1>", false},
           {"class <1>,p.Other", false},
           {"@p.<1> class <1>", false},
           {"class <1> extends @p.<1> p.Fixed", false},
           {"class <1> extends p.<1>", false},
           {"class <1> { @p.<1> int field; }", false},
           {"class <1> { int field<1>; }", false},
           {"class <1> { <1> field; }", false},
           {"class <1> { <1> method(); }", false}}) {
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input("-if class * -keep " + keep);
    ASSERT_EQ(0, proguard_parser::parse(input, &config).parse_errors);
    const auto& compiled = config.conditional_rules.front().keep_template();
    EXPECT_FALSE(compiled.constant());
    EXPECT_EQ(identity, compiled.targets_matched_classes(0)) << keep;
    EXPECT_FALSE(compiled.targets_matched_classes(1));
  }
  KeepSpec constant;
  constant.source_line = 1;
  constant.class_spec.classNames.emplace_back("p.Fixed", false);
  conditional::CompiledKeepTemplate compiled(constant, 2);
  EXPECT_TRUE(compiled.constant());
  EXPECT_FALSE(compiled.targets_matched_classes(0));
}

TEST_F(CompiledConditionalTest, TemplatesPreserveEmptyMethodArguments) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(
      "-if class p.Trigger { % source(); } "
      "-keepclassmembers class p.Target** { <1> f(); }");
  ASSERT_EQ(0, proguard_parser::parse(input, &config).parse_errors);
  ASSERT_EQ(1, config.conditional_rules.size());
  auto effect =
      config.conditional_rules.front().keep_template().resolve({"int"});
  ASSERT_EQ(1, effect->class_spec.methodSpecifications.size());
  EXPECT_EQ("()I", effect->class_spec.methodSpecifications.front().descriptor);
}
