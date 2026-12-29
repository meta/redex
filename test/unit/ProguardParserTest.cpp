/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <filesystem>
#include <type_traits>
#include <vector>

#include "ProguardConfiguration.h"
#include "ProguardParser.h"
#include "ProguardPrintConfiguration.h"

using namespace keep_rules;

static_assert(!std::is_default_constructible_v<ConditionalKeepSpec>);

// Identical rules are separate entries, and erasing calls the predicate once
// per entry.
TEST(ProguardParserTest, identical_keep_rules_are_separate_entries) {
  ProguardConfiguration config;
  std::istringstream ss(R"(
    -keep class Foo { *; }
    -keep class Foo { *; }
)");
  proguard_parser::parse(ss, &config);
  ASSERT_TRUE(config.ok);
  ASSERT_EQ(config.keep_rules.size(), 2);
  EXPECT_NE(config.keep_rules.elements()[0], config.keep_rules.elements()[1]);

  size_t calls = 0;
  config.keep_rules.erase_if([&](const KeepSpec&) {
    ++calls;
    return true;
  });
  EXPECT_EQ(calls, 2);
  EXPECT_TRUE(config.keep_rules.empty());
}

// Make sure we can parse an empty string
TEST(ProguardParserTest, empty1) {
  ProguardConfiguration config;
  std::istringstream ss1("");
  proguard_parser::parse(ss1, &config);
  ASSERT_TRUE(config.ok);
  std::istringstream ss2(" ");
  proguard_parser::parse(ss2, &config);
  ASSERT_TRUE(config.ok);
  std::istringstream ss3("  ");
  proguard_parser::parse(ss3, &config);
  ASSERT_TRUE(config.ok);
  std::istringstream ss4("\n");
  proguard_parser::parse(ss4, &config);
  ASSERT_TRUE(config.ok);
  std::istringstream ss5(" \n");
  proguard_parser::parse(ss5, &config);
  ASSERT_TRUE(config.ok);
}

TEST(ProguardParserTest, skipped_if_rules) {
  ProguardConfiguration config;
  std::istringstream conditional(R"(
    -if class Missing { public int field; }
    -keep,allowobfuscation class Foo { *; }
    -if class Missing { public int field; }
    -keepclassmembers class Bar { public void method(); }
    -dontnote **
    -dump unused.txt
)");
  auto stats = proguard_parser::parse(conditional, &config);
  ASSERT_TRUE(config.ok);
  EXPECT_EQ(stats.skipped_if_rules, 2);
  EXPECT_EQ(stats.unimplemented, 3);
  EXPECT_EQ(stats.parse_errors, 0);

  ProguardConfiguration expected;
  std::istringstream unconditional(R"(
    -keep,allowobfuscation class Foo { *; }
    -keepclassmembers class Bar { public void method(); }
)");
  auto baseline_stats = proguard_parser::parse(unconditional, &expected);
  ASSERT_TRUE(expected.ok);
  EXPECT_EQ(baseline_stats.skipped_if_rules, 0);
  ASSERT_EQ(config.keep_rules.size(), expected.keep_rules.size());
  auto it = expected.keep_rules.begin();
  for (const auto* rule : config.keep_rules) {
    EXPECT_EQ(show_keep(*rule, false), show_keep(**it++, false));
  }
}

TEST(ProguardParserTest, skipped_if_rules_accumulate) {
  ProguardConfiguration config;
  proguard_parser::Stats total;
  for (size_t count : {1, 2}) {
    std::stringstream input;
    for (size_t i = 0; i < count; ++i) {
      input << "-if class Missing\n-keep class Foo\n";
    }
    auto stats = proguard_parser::parse(input, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(stats.skipped_if_rules, count);
    total += stats;
  }
  EXPECT_EQ(total.skipped_if_rules, 3);
  EXPECT_EQ(config.keep_rules.size(), 3);
}

// Make sure we can recognize a parsing failure.
TEST(ProguardParserTest, bad2) {
  ProguardConfiguration config;
  std::istringstream ss("~~*%^");
  proguard_parser::parse(ss, &config);
  ASSERT_FALSE(config.ok);
}

// Input/Output Options

// Parse include
TEST(ProguardParserTest, include) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-include /alpha.txt \n"
      "-include /alpha/beta.txt \n"
      "-include \"gamma.txt\" \n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.includes.size(), 3);
  ASSERT_EQ(config.includes[0], "/alpha.txt");
  ASSERT_EQ(config.includes[1], "/alpha/beta.txt");
  ASSERT_EQ(config.includes[2], "gamma.txt");
}

// Parse basedirectory
TEST(ProguardParserTest, basedirectory) {
  ProguardConfiguration config;
  std::istringstream ss("-basedirectory /alpha/beta");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.basedirectory, "/alpha/beta");
}

// Parse keepdirectories
TEST(ProguardParserTest, keepdirectories) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-keepdirectories alpha \n"
      "-keepdirectories /alpha/beta \n"
      "-keepdirectories \"gamma\" \n"
      "-keepdirectories /alpha/beta2:\"gamma/ delta\":/iota/a/b/c/deer\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.keepdirectories.size(), 6);
  ASSERT_EQ(config.keepdirectories[0], "alpha");
  ASSERT_EQ(config.keepdirectories[1], "/alpha/beta");
  ASSERT_EQ(config.keepdirectories[2], "gamma");
  ASSERT_EQ(config.keepdirectories[3], "/alpha/beta2");
  ASSERT_EQ(config.keepdirectories[4], "gamma/ delta");
  ASSERT_EQ(config.keepdirectories[5], "/iota/a/b/c/deer");
}

// Target
TEST(ProguardParserTest, target) {
  ProguardConfiguration config;
  std::istringstream ss("-target 1.8");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.target_version, "1.8");
}

// Misc config options.
TEST(ProguardParserTest, options1) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-dontshrink\n"
      "-allowaccessmodification -verbose\n"
      "-dontusemixedcaseclassnames\n"
      "-dontpreverify\n");
  proguard_parser::parse(ss, &config);
  ASSERT_FALSE(config.shrink);
  ASSERT_TRUE(config.allowaccessmodification);
  ASSERT_TRUE(config.dontusemixedcaseclassnames);
  ASSERT_TRUE(config.dontpreverify);
  ASSERT_TRUE(config.verbose);
}

// Parse injars
TEST(ProguardParserTest, injars) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-injars alpha.txt \n"
      "-injars alpha/beta.txt \n"
      "-injars \"gamma.txt\" \n"
      "-injars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.injars.size(), 6);
  ASSERT_EQ(config.injars[0], "alpha.txt");
  ASSERT_EQ(config.injars[1], "alpha/beta.txt");
  ASSERT_EQ(config.injars[2], "gamma.txt");
  ASSERT_EQ(config.injars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.injars[4], "gamma/delta.txt");
  ASSERT_EQ(config.injars[5], "/iota/a/b/c/deer.txt");
}

TEST(ProguardParserTest, injars_basedir) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-basedirectory x/y \n"
      "-injars alpha.txt \n"
      "-injars alpha/beta.txt \n"
      "-injars \"gamma.txt\" \n"
      "-injars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.injars.size(), 6);
  ASSERT_EQ(config.injars[0], "x/y/alpha.txt");
  ASSERT_EQ(config.injars[1], "x/y/alpha/beta.txt");
  ASSERT_EQ(config.injars[2], "x/y/gamma.txt");
  ASSERT_EQ(config.injars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.injars[4], "x/y/gamma/delta.txt");
  ASSERT_EQ(config.injars[5], "/iota/a/b/c/deer.txt");
}

// Parse outjars
TEST(ProguardParserTest, outjars) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-outjars alpha.txt \n"
      "-outjars alpha/beta.txt \n"
      "-outjars \"gamma.txt\" \n"
      "-outjars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.outjars.size(), 6);
  ASSERT_EQ(config.outjars[0], "alpha.txt");
  ASSERT_EQ(config.outjars[1], "alpha/beta.txt");
  ASSERT_EQ(config.outjars[2], "gamma.txt");
  ASSERT_EQ(config.outjars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.outjars[4], "gamma/delta.txt");
  ASSERT_EQ(config.outjars[5], "/iota/a/b/c/deer.txt");
}

TEST(ProguardParserTest, outjars_basedir) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-basedirectory x/y \n"
      "-outjars alpha.txt \n"
      "-outjars alpha/beta.txt \n"
      "-outjars \"gamma.txt\" \n"
      "-outjars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.outjars.size(), 6);
  ASSERT_EQ(config.outjars[0], "x/y/alpha.txt");
  ASSERT_EQ(config.outjars[1], "x/y/alpha/beta.txt");
  ASSERT_EQ(config.outjars[2], "x/y/gamma.txt");
  ASSERT_EQ(config.outjars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.outjars[4], "x/y/gamma/delta.txt");
  ASSERT_EQ(config.outjars[5], "/iota/a/b/c/deer.txt");
}

// Parse libraryjars
TEST(ProguardParserTest, libraryjars) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-libraryjars alpha.txt \n"
      "-libraryjars alpha/beta.txt \n"
      "-libraryjars \"gamma.txt\" \n"
      "-libraryjars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.libraryjars.size(), 6);
  ASSERT_EQ(config.libraryjars[0], "alpha.txt");
  ASSERT_EQ(config.libraryjars[1], "alpha/beta.txt");
  ASSERT_EQ(config.libraryjars[2], "gamma.txt");
  ASSERT_EQ(config.libraryjars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.libraryjars[4], "gamma/delta.txt");
  ASSERT_EQ(config.libraryjars[5], "/iota/a/b/c/deer.txt");
}

TEST(ProguardParserTest, libraryjars_basedir) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-basedirectory x/y \n"
      "-libraryjars alpha.txt \n"
      "-libraryjars alpha/beta.txt \n"
      "-libraryjars \"gamma.txt\" \n"
      "-libraryjars /alpha/beta2.txt:gamma/delta.txt:/iota/a/b/c/deer.txt\n");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.libraryjars.size(), 6);
  ASSERT_EQ(config.libraryjars[0], "x/y/alpha.txt");
  ASSERT_EQ(config.libraryjars[1], "x/y/alpha/beta.txt");
  ASSERT_EQ(config.libraryjars[2], "x/y/gamma.txt");
  ASSERT_EQ(config.libraryjars[3], "/alpha/beta2.txt");
  ASSERT_EQ(config.libraryjars[4], "x/y/gamma/delta.txt");
  ASSERT_EQ(config.libraryjars[5], "/iota/a/b/c/deer.txt");
}

// Keep Options

// keep
TEST(ProguardParserTest, keep) {
  ProguardConfiguration config1;
  std::istringstream ss1("-keep class Alpha");
  proguard_parser::parse(ss1, &config1);
  ASSERT_EQ(config1.keep_rules.size(), 1);
  const auto* k = *config1.keep_rules.begin();
  ClassSpecification cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha", false)));
  ASSERT_EQ(cs.setAccessFlags, 0);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config2;
  std::istringstream ss2("-keep class Alpha.Beta");
  proguard_parser::parse(ss2, &config2);
  ASSERT_EQ(config2.keep_rules.size(), 1);
  k = *config2.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, 0);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config3;
  std::istringstream ss3(
      "-keep @com.facebook.crypto.proguard.annotations.DoNotStrip class "
      "Alpha.Beta");
  proguard_parser::parse(ss3, &config3);
  ASSERT_EQ(config3.keep_rules.size(), 1);
  k = *config3.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, 0);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType,
            "Lcom/facebook/crypto/proguard/annotations/DoNotStrip;");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config4;
  std::istringstream ss4("-keep enum Alpha.Beta");
  proguard_parser::parse(ss4, &config4);
  ASSERT_EQ(config4.keep_rules.size(), 1);
  k = *config4.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, ACC_ENUM);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config5;
  std::istringstream ss5("-keep interface Alpha.Beta");
  proguard_parser::parse(ss5, &config5);
  ASSERT_EQ(config5.keep_rules.size(), 1);
  k = *config5.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, ACC_INTERFACE);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config6;
  std::istringstream ss6("-keep public class Alpha.Beta");
  proguard_parser::parse(ss6, &config6);
  ASSERT_EQ(config6.keep_rules.size(), 1);
  k = *config6.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, ACC_PUBLIC);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config7;
  std::istringstream ss7("-keep !public class Alpha.Beta");
  proguard_parser::parse(ss7, &config7);
  ASSERT_EQ(config7.keep_rules.size(), 1);
  k = *config7.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, 0);
  ASSERT_EQ(cs.unsetAccessFlags, ACC_PUBLIC);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config8;
  std::istringstream ss8("-keep !public final class Alpha.Beta");
  proguard_parser::parse(ss8, &config8);
  ASSERT_EQ(config8.keep_rules.size(), 1);
  k = *config8.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, ACC_FINAL);
  ASSERT_EQ(cs.unsetAccessFlags, ACC_PUBLIC);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);

  ProguardConfiguration config9;
  std::istringstream ss9("-keep abstract class Alpha.Beta");
  proguard_parser::parse(ss9, &config9);
  ASSERT_EQ(config9.keep_rules.size(), 1);
  k = *config9.keep_rules.begin();
  cs = k->class_spec;
  EXPECT_THAT(cs.classNames,
              ::testing::ElementsAre(
                  ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
  ASSERT_EQ(cs.setAccessFlags, ACC_ABSTRACT);
  ASSERT_EQ(cs.unsetAccessFlags, 0);
  ASSERT_EQ(cs.extendsAnnotationType, "");
  ASSERT_EQ(cs.extendsClassName, "");
  ASSERT_EQ(cs.annotationType, "");
  ASSERT_EQ(cs.fieldSpecifications.size(), 0);
  ASSERT_EQ(cs.methodSpecifications.size(), 0);
}

// keep negation
TEST(ProguardParserTest, negated_keep) {
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !enum Alpha.Beta");
    proguard_parser::parse(ss, &config);
    ASSERT_EQ(config.keep_rules.size(), 1);
    auto cs = (*config.keep_rules.begin())->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, ACC_ENUM);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !public !enum Alpha.Beta");
    proguard_parser::parse(ss, &config);
    ASSERT_EQ(config.keep_rules.size(), 1);
    auto cs = (*config.keep_rules.begin())->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, ACC_ENUM | ACC_PUBLIC);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !interface Alpha.Beta");
    proguard_parser::parse(ss, &config);
    ASSERT_EQ(config.keep_rules.size(), 1);
    auto cs = (*config.keep_rules.begin())->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, ACC_INTERFACE);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !@interface Alpha.Beta");
    proguard_parser::parse(ss, &config);
    ASSERT_EQ(config.keep_rules.size(), 1);
    auto cs = (*config.keep_rules.begin())->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, ACC_ANNOTATION);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }

  // Not sure we should allow this, just documenting that we do
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !class Alpha.Beta");
    proguard_parser::parse(ss, &config);
    ASSERT_EQ(config.keep_rules.size(), 1);
    auto cs = (*config.keep_rules.begin())->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, 0);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }
}

TEST(ProguardParserTest, bad_keep) {
  // wrong order
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep interface public Alpha.Beta");
    proguard_parser::parse(ss, &config);
    EXPECT_FALSE(config.ok);
  }

  // wrong order
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep !interface public Alpha.Beta");
    proguard_parser::parse(ss, &config);
    EXPECT_FALSE(config.ok);
  }

  // missing class identifier
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep public Alpha.Beta");
    proguard_parser::parse(ss, &config);
    EXPECT_FALSE(config.ok);
  }
}

// Shrinking Options

// dontshrink
TEST(ProguardParserTest, dontshrink) {
  ProguardConfiguration config;
  std::istringstream ss("-dontshrink");
  proguard_parser::parse(ss, &config);
  ASSERT_FALSE(config.shrink);
}

// printusage
TEST(ProguardParserTest, printusage) {
  ProguardConfiguration config;
  std::istringstream ss("-printusage /alpha/beta.txt");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.printusage.size(), 1);
  ASSERT_EQ(config.printusage[0], "/alpha/beta.txt");
}

// whyareyoukeeping
TEST(ProguardParserTest, whyareyoukeeping) {
  ProguardConfiguration config;
  std::istringstream ss("-whyareyoukeeping class Alpha.Beta");
  proguard_parser::parse(ss, &config);
  ASSERT_TRUE(config.ok);
}

// Optimization Options

// dontoptimize
TEST(ProguardParserTest, dontoptimize) {
  ProguardConfiguration config;
  ASSERT_TRUE(config.optimize);
  std::istringstream ss("-dontoptimize");
  proguard_parser::parse(ss, &config);
  ASSERT_FALSE(config.optimize);
}

// optimizations
TEST(ProguardParserTest, optimizations) {
  ProguardConfiguration config;
  std::istringstream ss(
      "-optimizations "
      "!code/simplification/arithmetic,!code/simplification/cast,!field/"
      "*,!class/merging/*,!field/propagation/value, !method/propagation/"
      "parameter,!method/propagation/returnvalue,!code/simplification/"
      "arithmetic");
  proguard_parser::parse(ss, &config);
  ASSERT_EQ(config.optimization_filters.size(), 8);
  ASSERT_EQ(config.optimization_filters[0], "!code/simplification/arithmetic");
  ASSERT_EQ(config.optimization_filters[1], "!code/simplification/cast");
  ASSERT_EQ(config.optimization_filters[2], "!field/*");
  ASSERT_EQ(config.optimization_filters[3], "!class/merging/*");
  ASSERT_EQ(config.optimization_filters[4], "!field/propagation/value");
  ASSERT_EQ(config.optimization_filters[5], "!method/propagation/parameter");
  ASSERT_EQ(config.optimization_filters[6], "!method/propagation/returnvalue");
  ASSERT_EQ(config.optimization_filters[7], "!code/simplification/arithmetic");
}

// Handling of @interface
TEST(ProguardParserTest, annotationclass) {
  ProguardConfiguration config;
  ASSERT_TRUE(config.optimize);
  std::istringstream ss("-keep @interface *");
  proguard_parser::parse(ss, &config);
  ASSERT_TRUE(config.ok);
  ASSERT_EQ(config.keep_rules.size(), 1);
  const auto& k = *config.keep_rules.begin();
  EXPECT_THAT(
      k->class_spec.classNames,
      ::testing::ElementsAre(ClassSpecification::ClassNameSpec("*", false)));
  ASSERT_EQ(k->class_spec.setAccessFlags, ACC_ANNOTATION);
}

// Member specifications
TEST(ProguardParserTest, member_specification) {
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep class Alpha { *; }");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 1);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep class Alpha,Beta,Gamma { *; }");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    EXPECT_THAT(k->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha", false),
                    ClassSpecification::ClassNameSpec("Beta", false),
                    ClassSpecification::ClassNameSpec("Gamma", false)));
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep class Alpha { <methods>; }");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss("-keep class Alpha { <fields>; }");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 1);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 0);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keepclasseswithmembers,allowshrinking class * {"
        "  native <methods>;"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
  }
}

// Method member specifications
TEST(ProguardParserTest, method_member_specification) {
  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public int omega(int, boolean, java.lang.String, char);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(IZLjava/lang/String;C)I", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega();"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("()V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(int);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(I)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(java.lang.String);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(Ljava/lang/String;)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(%);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(%)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(java.lang.Str?ng);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(Ljava/lang/Str?ng;)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(java.*.String);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(Ljava/*/String;)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(java.**.String);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(Ljava/**/String;)V", keep.descriptor);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(***);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(***)V", keep.descriptor);
    ASSERT_FALSE(k->allowshrinking);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keep class * {"
        "  public void omega(...);"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_EQ(k->class_spec.fieldSpecifications.size(), 0);
    ASSERT_EQ(k->class_spec.methodSpecifications.size(), 1);
    auto keep = k->class_spec.methodSpecifications[0];
    ASSERT_EQ("(...)V", keep.descriptor);
  }
}

TEST(ProguardParserTest, keepnames) {
  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keepnames class * {"
        "  int wombat();"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_TRUE(k->allowshrinking);
  }
}

TEST(ProguardParserTest, keepclassmembernames) {
  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keepclassmembernames class * {"
        "  int wombat();"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_TRUE(k->allowshrinking);
  }
}

TEST(ProguardParserTest, keepclasseswithmembernames) {
  {
    ProguardConfiguration config;
    std::istringstream ss(
        "-keepclasseswithmembernames class * {"
        "  int wombat();"
        "}");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_TRUE(k->allowshrinking);
  }
}

TEST(ProguardParserTest, keep_annotation_classes) {
  {
    ProguardConfiguration config;
    std::istringstream ss("-keep @interface *");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.keep_rules.size(), 1);
    const auto& k = *config.keep_rules.begin();
    ASSERT_FALSE(k->allowshrinking);
    ASSERT_EQ(k->class_spec.setAccessFlags, ACC_ANNOTATION);
  }
}

TEST(ProguardParserTest, remove_blocklisted_rules) {
  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -keep class Foo {}
    -keepclassmembers class **.R$* {
      public static <fields>;
    }
    -keep class Bar {}
    -keepnames class *
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(config.keep_rules.size(), 4);
    proguard_parser::remove_default_blocklisted_rules(&config);
    EXPECT_EQ(config.keep_rules.size(), 2);
    // Check that we preserve the contents / order of the remaining rules.
    auto it = config.keep_rules.begin();
    const auto& k1 = *it++;
    EXPECT_FALSE(k1->allowshrinking);
    EXPECT_THAT(k1->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));
    const auto& k2 = *it++;
    EXPECT_FALSE(k2->allowshrinking);
    EXPECT_THAT(k2->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Bar", false)));
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -keep class Foo {}
    -keep class Bar {}
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(config.keep_rules.size(), 2);
    proguard_parser::remove_default_blocklisted_rules(&config);
    EXPECT_EQ(config.keep_rules.size(), 2);
  }

  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -keep class Foo {}
    -keep class Bar {}
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(config.keep_rules.size(), 2);
    const char* remove = R"(
    -keep class Foo {}
)";
    proguard_parser::remove_blocklisted_rules(remove, &config);
    EXPECT_EQ(config.keep_rules.size(), 1);
  }
}

TEST(ProguardParserTest, assumenosideeffects_with_value) {
  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -assumenosideeffects class Foo { void foo();}
    -assumenosideeffects class Foo {
      void foo1() return true;
      void foo2() return false;
      void foo3() return;
      void foo4();
    }
    -assumenosideeffects class Foo { void foo() return false;}
    -assumenosideeffects class Foo { void foo() return;}
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(config.assumenosideeffects_rules.size(), 4);
    auto it = config.assumenosideeffects_rules.elements().begin();

    const auto& k1 = *it++;
    EXPECT_EQ(k1->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_THAT(k1->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));

    const auto& k2 = *it++;
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].return_value.value.v, 1);
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].name, "foo1");

    EXPECT_EQ(k2->class_spec.methodSpecifications[1].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.methodSpecifications[1].return_value.value.v, 0);
    EXPECT_EQ(k2->class_spec.methodSpecifications[1].name, "foo2");

    EXPECT_EQ(k2->class_spec.methodSpecifications[2].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_EQ(k2->class_spec.methodSpecifications[2].name, "foo3");

    EXPECT_EQ(k2->class_spec.methodSpecifications[3].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_EQ(k2->class_spec.methodSpecifications[3].name, "foo4");

    EXPECT_THAT(k2->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));

    const auto& k3 = *it++;
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].return_value.value.v, 0);
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].name, "foo");
    EXPECT_THAT(k3->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));
    const auto& k4 = *it++;
    EXPECT_EQ(k4->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_THAT(k4->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));
  }
}

TEST(ProguardParserTest, assume_rules_with_null_value) {
  ProguardConfiguration config;
  std::istringstream ss(R"(
    -assumenosideeffects class * {
      static androidx.compose.animation.LookaheadAnimationVisualDebugConfig *(...) return null;
    }
    -assumevalues class Foo { static java.lang.Object bar return null; }
)");
  auto stats = proguard_parser::parse(ss, &config);
  ASSERT_TRUE(config.ok);
  EXPECT_EQ(stats.parse_errors, 0u);

  ASSERT_EQ(config.assumenosideeffects_rules.size(), 1);
  const auto& methods = (*config.assumenosideeffects_rules.elements().begin())
                            ->class_spec.methodSpecifications;
  ASSERT_EQ(methods.size(), 1);
  EXPECT_EQ(methods[0].return_value.value_type,
            keep_rules::AssumeReturnValue::ValueNull);

  ASSERT_EQ(config.assumevalues_rules.size(), 1);
  const auto& fields = (*config.assumevalues_rules.elements().begin())
                           ->class_spec.fieldSpecifications;
  ASSERT_EQ(fields.size(), 1);
  EXPECT_EQ(fields[0].name, "bar");
  EXPECT_EQ(fields[0].return_value.value_type,
            keep_rules::AssumeReturnValue::ValueNull);
}

TEST(ProguardParserTest, assumenosideeffects_with_field_value) {
  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -assumenosideeffects class Foo {
      boolean foo1 return true;
    }
    -assumenosideeffects class Foo {
      boolean foo1 return true;
      boolean foo2 return false;
      boolean foo3;
    }
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(config.assumenosideeffects_rules.size(), 2);
    auto it = config.assumenosideeffects_rules.elements().begin();
    const auto& k1 = *it++;
    EXPECT_EQ(k1->class_spec.fieldSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k1->class_spec.fieldSpecifications[0].return_value.value.v, 1);
    const auto& k2 = *it++;
    EXPECT_EQ(k2->class_spec.fieldSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[0].return_value.value.v, 1);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[1].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[1].return_value.value.v, 0);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[2].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
  }
}

TEST(ProguardParserTest, class_spec_negated) {
  {
    ProguardConfiguration config1;
    std::istringstream ss1("-keep class !Alpha, Beta");
    proguard_parser::parse(ss1, &config1);
    ASSERT_EQ(config1.keep_rules.size(), 1);
    const auto* k = *config1.keep_rules.begin();
    ClassSpecification cs = k->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha", true),
                    ClassSpecification::ClassNameSpec("Beta", false)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, 0);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }

  {
    ProguardConfiguration config1;
    std::istringstream ss1("-keep class Alpha.*, !Alpha.Beta");
    proguard_parser::parse(ss1, &config1);
    ASSERT_EQ(config1.keep_rules.size(), 1);
    const auto* k = *config1.keep_rules.begin();
    ClassSpecification cs = k->class_spec;
    EXPECT_THAT(cs.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Alpha.*", false),
                    ClassSpecification::ClassNameSpec("Alpha.Beta", true)));
    EXPECT_EQ(cs.setAccessFlags, 0);
    EXPECT_EQ(cs.unsetAccessFlags, 0);
    EXPECT_EQ(cs.extendsAnnotationType, "");
    EXPECT_EQ(cs.extendsClassName, "");
    EXPECT_EQ(cs.annotationType, "");
    EXPECT_EQ(cs.fieldSpecifications.size(), 0);
    EXPECT_EQ(cs.methodSpecifications.size(), 0);
  }
}

TEST(ProguardParserTest, assumevalues_methods) {
  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -assumevalues class Foo { void foo();}
    -assumevalues class Foo {
      void foo1() return true;
      void foo2() return false;
      void foo3() return;
      void foo4();
    }
    -assumevalues class Foo { void foo() return false;}
    -assumevalues class Foo { void foo() return;}
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.assumevalues_rules.size(), 4);
    auto it = config.assumevalues_rules.elements().begin();

    const auto& k1 = *it++;
    EXPECT_EQ(k1->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_THAT(k1->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));

    const auto& k2 = *it++;
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].return_value.value.v, 1);
    EXPECT_EQ(k2->class_spec.methodSpecifications[0].name, "foo1");

    EXPECT_EQ(k2->class_spec.methodSpecifications[1].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.methodSpecifications[1].return_value.value.v, 0);
    EXPECT_EQ(k2->class_spec.methodSpecifications[1].name, "foo2");

    EXPECT_EQ(k2->class_spec.methodSpecifications[2].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_EQ(k2->class_spec.methodSpecifications[2].name, "foo3");

    EXPECT_EQ(k2->class_spec.methodSpecifications[3].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_EQ(k2->class_spec.methodSpecifications[3].name, "foo4");

    EXPECT_THAT(k2->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));

    const auto& k3 = *it++;
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].return_value.value.v, 0);
    EXPECT_EQ(k3->class_spec.methodSpecifications[0].name, "foo");
    EXPECT_THAT(k3->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));
    const auto& k4 = *it++;
    EXPECT_EQ(k4->class_spec.methodSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
    EXPECT_THAT(k4->class_spec.classNames,
                ::testing::ElementsAre(
                    ClassSpecification::ClassNameSpec("Foo", false)));
  }
}

TEST(ProguardParserTest, assumevalues_fields) {
  {
    ProguardConfiguration config;
    std::istringstream ss(R"(
    -assumevalues class Foo {
      boolean foo1 return true;
    }
    -assumevalues class Foo {
      boolean foo1 return true;
      boolean foo2 return false;
      boolean foo3;
    }
)");
    proguard_parser::parse(ss, &config);
    ASSERT_TRUE(config.ok);
    ASSERT_EQ(config.assumevalues_rules.size(), 2);
    auto it = config.assumevalues_rules.elements().begin();
    const auto& k1 = *it++;
    EXPECT_EQ(k1->class_spec.fieldSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k1->class_spec.fieldSpecifications[0].return_value.value.v, 1);
    const auto& k2 = *it++;
    EXPECT_EQ(k2->class_spec.fieldSpecifications[0].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[0].return_value.value.v, 1);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[1].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueBool);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[1].return_value.value.v, 0);
    EXPECT_EQ(k2->class_spec.fieldSpecifications[2].return_value.value_type,
              keep_rules::AssumeReturnValue::ValueNone);
  }
}

// Make sure we can parse an empty string
TEST(ProguardParserTest, user_dir) {
  ProguardConfiguration config;
  std::istringstream ss1("-basedirectory <user.dir>");
  proguard_parser::parse(ss1, &config);
  ASSERT_TRUE(config.ok);
  auto cwd = std::filesystem::current_path();
  EXPECT_EQ(cwd.string(), config.basedirectory);
}

TEST(ProguardParserTest, conditional_keep_flavors) {
  struct Case {
    const char* command;
    bool mark_classes;
    bool mark_conditionally;
    bool allowshrinking;
  };
  const std::vector<Case> cases = {
      {"-keep", true, false, false},
      {"-keepclassmembers", false, false, false},
      {"-keepclasseswithmembers", false, true, false},
      {"-keepnames", true, false, true},
      {"-keepclassmembernames", false, false, true},
      {"-keepclasseswithmembernames", false, true, true},
  };
  for (const auto& c : cases) {
    SCOPED_TRACE(c.command);
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input(
        std::string("-if class **\n# consequent\n") + c.command +
        ",allowoptimization,allowobfuscation,includedescriptorclasses "
        "class <1> { public void method(); }");
    auto stats = proguard_parser::parse(input, &config, "conditional.pro");
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(stats.skipped_if_rules, 0);
    EXPECT_TRUE(config.keep_rules.empty());
    ASSERT_EQ(config.conditional_rules.size(), 1);
    const auto& rule = config.conditional_rules.front();
    ASSERT_NE(rule.keep_spec, nullptr);
    EXPECT_EQ(rule.keep_spec->mark_classes, c.mark_classes);
    EXPECT_EQ(rule.keep_spec->mark_conditionally, c.mark_conditionally);
    EXPECT_EQ(rule.keep_spec->allowshrinking, c.allowshrinking);
    EXPECT_TRUE(rule.keep_spec->allowoptimization);
    EXPECT_TRUE(rule.keep_spec->allowobfuscation);
    EXPECT_TRUE(rule.keep_spec->includedescriptorclasses);
    EXPECT_EQ(rule.keep_spec->class_spec.classNames[0].name, "<1>");
    EXPECT_EQ(rule.keep_spec->source_filename, "conditional.pro");
    EXPECT_EQ(rule.keep_spec->source_line, 3);
  }
}

TEST(ProguardParserTest, conditional_patterns) {
  struct Case {
    const char* input;
    const char* annotation;
    const char* condition;
    const char* consequent;
    size_t fields;
    size_t methods;
  };
  const std::vector<Case> cases = {
      {"-if class Trigger -keep class Target { *; }", "", "Trigger", "Target",
       0, 0},
      {"-if @kotlinx.serialization.Serializable class ** { static **$* *; } "
       "-keepclassmembers class <2>$<3> { "
       "kotlinx.serialization.KSerializer serializer(...); }",
       "Lkotlinx/serialization/Serializable;", "**", "<2>$<3>", 1, 0},
      {"-if @kotlinx.serialization.internal.NamedCompanion class * "
       "-keepclassmembers class * { static <1> *; }",
       "Lkotlinx/serialization/internal/NamedCompanion;", "*", "*", 0, 0},
      {"-if public class ** implements java.io.Serializable "
       "-keepclassmembers class <1> { public void method(); }",
       "", "**", "<1>", 0, 0},
      {"-if class ** { public % field; public *** method(...); } "
       "-keep class <1>",
       "", "**", "<1>", 1, 1},
  };
  for (const auto& c : cases) {
    SCOPED_TRACE(c.input);
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input(c.input);
    auto stats = proguard_parser::parse(input, &config);
    ASSERT_TRUE(config.ok);
    EXPECT_EQ(stats.parse_errors, 0);
    EXPECT_EQ(stats.skipped_if_rules, 0);
    EXPECT_EQ(stats.unimplemented, 0);
    EXPECT_EQ(stats.if_rules, 1);
    ASSERT_EQ(config.conditional_rules.size(), 1);
    const auto& rule = config.conditional_rules.front();
    EXPECT_EQ(rule.if_spec.annotationType, c.annotation);
    EXPECT_EQ(rule.if_spec.classNames[0].name, c.condition);
    EXPECT_EQ(rule.keep_spec->class_spec.classNames[0].name, c.consequent);
    EXPECT_EQ(rule.if_spec.fieldSpecifications.size(), c.fields);
    EXPECT_EQ(rule.if_spec.methodSpecifications.size(), c.methods);
  }
}

TEST(ProguardParserTest, malformed_conditionals_are_counted) {
  const std::vector<const char*> cases = {
      "-if",
      "-if class Trigger",
      "-if class Trigger -dontwarn **",
      "-if nonsense Trigger -keep class Target",
      "-if class Trigger -keep,invalid class Target",
      "-if class Trigger -keep nonsense Target",
      "-if class Trigger { boolean f return true; } -keep class Target",
      "-if class Trigger -keep class Target { boolean f return false; }",
  };
  for (const auto* c : cases) {
    SCOPED_TRACE(c);
    ProguardConfiguration config;
    config.evaluate_if_rules = true;
    std::istringstream input(c);
    auto stats = proguard_parser::parse(input, &config);
    EXPECT_FALSE(config.ok);
    EXPECT_GE(stats.parse_errors, 1);
    EXPECT_EQ(stats.skipped_if_rules, 1);
    EXPECT_TRUE(config.conditional_rules.empty());
  }
}

TEST(ProguardParserTest, default_blocklist_preserves_ordinary_equality) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(R"(
    -keep class **.R$* { public static <fields>; }
    -keep class Foo
  )");
  proguard_parser::parse(input, &config);
  ASSERT_TRUE(config.ok);
  EXPECT_EQ(proguard_parser::remove_default_blocklisted_rules(&config), 1);
  ASSERT_EQ(config.keep_rules.size(), 1);
  EXPECT_EQ((*config.keep_rules.begin())->class_spec.classNames[0].name, "Foo");
}

TEST(ProguardParserTest, conditional_identity_and_resolved_effects) {
  ProguardConfiguration config;
  config.evaluate_if_rules = true;
  std::istringstream input(R"(
    -if class Trigger { int a; void b(); }
    -keep class Target { int a; void b(); }
    -if class Trigger { void b(); int a; }
    -keep class Target { int a; void b(); }
    -if class Trigger { int a; void b(); }
    -keepclassmembers class Target { int a; void b(); }
    -if class Trigger { int a; void b(); }
    -keep class Target { int a; void b(); }
    -if class Trigger { int a; void b(); }
    -keep class Target { void b(); int a; }
  )");
  proguard_parser::parse(input, &config);
  ASSERT_TRUE(config.ok);
  ASSERT_EQ(config.conditional_rules.size(), 5);
  const auto& a = config.conditional_rules[0];
  const auto& b = config.conditional_rules[1];
  const auto& c = config.conditional_rules[2];
  const auto& d = config.conditional_rules[3];
  const auto& e = config.conditional_rules[4];
  EXPECT_EQ(a.if_spec, b.if_spec);
  EXPECT_EQ(hash_value(a.if_spec), hash_value(b.if_spec));
  EXPECT_EQ(*a.keep_spec, *c.keep_spec);
  EXPECT_EQ(hash_value(*a.keep_spec), hash_value(*c.keep_spec));
  EXPECT_FALSE(conditional_rule_identity_equal(a, b));
  EXPECT_FALSE(conditional_rule_identity_equal(a, c));
  EXPECT_TRUE(conditional_rule_identity_equal(a, d));
  EXPECT_FALSE(conditional_rule_identity_equal(a, e));
  EXPECT_TRUE(resolved_keep_effect_equal(*a.keep_spec, *e.keep_spec));
  EXPECT_TRUE(resolved_keep_effect_equal(*a.keep_spec, *b.keep_spec));
  EXPECT_EQ(hash_resolved_keep_effect(*a.keep_spec),
            hash_resolved_keep_effect(*b.keep_spec));
  EXPECT_FALSE(resolved_keep_effect_equal(*a.keep_spec, *c.keep_spec));
  auto removed = proguard_parser::remove_blocklisted_rules(R"(
    -if class Trigger { int a; void b(); }
    -keep class Target { int a; void b(); }
  )",
                                                           &config);
  EXPECT_EQ(removed, 2);
  EXPECT_EQ(config.conditional_rules.size(), 3);
}

TEST(ProguardParserTest, skipped_if_preserves_legacy_diagnostics) {
  ProguardConfiguration config;
  proguard_parser::Diagnostics diagnostics;
  std::istringstream input("-if class Missing\n-keep class Target\n");
  ::testing::internal::CaptureStderr();
  auto stats =
      proguard_parser::parse(input, &config, "legacy.pro", &diagnostics);
  auto message = ::testing::internal::GetCapturedStderr();
  EXPECT_EQ(1, stats.skipped_if_rules);
  EXPECT_EQ(1, stats.if_rules);
  EXPECT_EQ(1, stats.unimplemented);
  EXPECT_EQ(0, stats.parse_errors);
  ASSERT_EQ(1, diagnostics.skipped_commands.size());
  EXPECT_EQ("-if", diagnostics.skipped_commands[0].command);
  EXPECT_EQ("legacy.pro", diagnostics.skipped_commands[0].filename);
  EXPECT_EQ(1, diagnostics.skipped_commands[0].line);
  EXPECT_NE(std::string::npos,
            message.find("Unimplemented command (skipping): -if at line 1"));
  ASSERT_EQ(1, config.keep_rules.size());
  EXPECT_EQ("Target",
            (*config.keep_rules.begin())->class_spec.classNames[0].name);
}
