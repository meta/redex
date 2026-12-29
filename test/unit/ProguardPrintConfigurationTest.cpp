/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardPrintConfiguration.h"

#include <gtest/gtest.h>
#include <sstream>

#include "ProguardConfiguration.h"
#include "ProguardParser.h"

namespace {

// Parses one rule and prints it back out.
std::string round_trip(const std::string& rule) {
  std::istringstream input(rule);
  keep_rules::ProguardConfiguration config;
  keep_rules::proguard_parser::parse(input, &config);
  EXPECT_EQ(config.keep_rules.size(), 1) << rule;
  if (config.keep_rules.empty()) {
    return "";
  }
  return keep_rules::show_keep(**config.keep_rules.begin(),
                               /* show_source */ false);
}

} // namespace

// Every class specification names a kind of class. A rule that names one has
// it printed by `show_access_flags`; a plain class rule names none, and had
// nothing printed at all, so it round-tripped to "-keep Foo" - not a rule
// ProGuard accepts back.
TEST(ProguardPrintConfigurationTest, a_plain_class_rule_says_class) {
  EXPECT_EQ(round_trip("-keep class Foo"), "-keep class Foo ");
}

// The kinds that carry an access flag are printed from the flag. `interface`
// and `@interface` are different kinds of rule and have to stay apart: an '@'
// prefixed onto the interface flag turned the first into the second.
TEST(ProguardPrintConfigurationTest, class_kinds_round_trip) {
  EXPECT_EQ(round_trip("-keep enum Foo"), "-keep enum Foo ");
  EXPECT_EQ(round_trip("-keep interface Foo"), "-keep interface Foo ");
  EXPECT_EQ(round_trip("-keep @interface Foo"), "-keep @interface Foo ");
  EXPECT_EQ(round_trip("-keep !interface Foo"), "-keep !interface class Foo ");
}

TEST(ProguardPrintConfigurationTest, conditional_class_kinds) {
  for (const auto* kind : {"class", "interface", "@interface", "enum"}) {
    SCOPED_TRACE(kind);
    std::string rule =
        std::string("-if ") + kind + " Trigger\n-keep class Target";
    std::istringstream input(rule);
    keep_rules::ProguardConfiguration config;
    config.evaluate_if_rules = true;
    keep_rules::proguard_parser::parse(input, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.conditional_rules.size(), 1);
    auto text =
        keep_rules::show_conditional(config.conditional_rules[0], false);
    EXPECT_EQ(text,
              std::string("-if ") + kind + " Trigger \n-keep class Target ");
  }
}

TEST(ProguardPrintConfigurationTest, member_source_order) {
  std::istringstream input(
      "-keep class Trigger { int z; void middle(); int a; }");
  keep_rules::ProguardConfiguration config;
  keep_rules::proguard_parser::parse(input, &config);
  ASSERT_TRUE(config.ok);
  ASSERT_EQ(config.keep_rules.size(), 1);
  keep_rules::KeepSpec rule;
  rule.class_spec = (*config.keep_rules.begin())->class_spec;
  auto& fields = rule.class_spec.fieldSpecifications;
  auto& methods = rule.class_spec.methodSpecifications;
  ASSERT_EQ(fields.size(), 2);
  ASSERT_EQ(methods.size(), 1);
  EXPECT_EQ(fields[0].name, "a");
  EXPECT_FALSE(fields[0].order.has_value());
  EXPECT_FALSE(fields[1].order.has_value());
  EXPECT_FALSE(methods[0].order.has_value());
  fields[0].order = 2;
  fields[1].order = 0;
  methods[0].order = 1;
  EXPECT_EQ(rule, **config.keep_rules.begin());
  EXPECT_EQ(hash_value(rule), hash_value(**config.keep_rules.begin()));
  auto text = keep_rules::show_keep(rule, false);
  EXPECT_LT(text.find("z;"), text.find("middle()"));
  EXPECT_LT(text.find("middle()"), text.find("a;"));
}

TEST(ProguardPrintConfigurationTest, conditional_member_order) {
  std::istringstream input(R"(
    -if class Trigger { int z; void middle(); int a; }
    -keep class Target
  )");
  keep_rules::ProguardConfiguration config;
  config.evaluate_if_rules = true;
  keep_rules::proguard_parser::parse(input, &config, "ordered.pro");
  ASSERT_TRUE(config.ok);
  ASSERT_EQ(config.conditional_rules.size(), 1);
  const auto& rule = config.conditional_rules[0];
  const auto& fields = rule.if_spec.fieldSpecifications;
  const auto& methods = rule.if_spec.methodSpecifications;
  ASSERT_EQ(fields.size(), 2);
  ASSERT_EQ(methods.size(), 1);
  EXPECT_EQ(fields[0].name, "a");
  EXPECT_EQ(fields[0].order, 2);
  EXPECT_EQ(fields[1].order, 0);
  EXPECT_EQ(methods[0].order, 1);
  auto text = keep_rules::show_conditional(rule, false);
  EXPECT_EQ(
      text,
      "-if class Trigger { I z; ()V middle(); I a; }\n-keep class Target ");
  EXPECT_EQ(keep_rules::show_conditional(rule),
            "'" + text + "' from ordered.pro:3");
  std::ostringstream output;
  keep_rules::show_configuration(output, {}, config);
  EXPECT_NE(output.str().find("-if class Trigger"), std::string::npos);
}

TEST(ProguardPrintConfigurationTest, ordinary_member_order_is_unchanged) {
  EXPECT_EQ(round_trip("-keep class Foo { int z; void middle(); int a; }"),
            "-keep class Foo { I a; I z; ()V middle(); }");
}
