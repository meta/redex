/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <cstdlib>
#include <gtest/gtest.h>
#include <sstream>

#include "DexClass.h"
#include "DexLoader.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"

using namespace keep_rules;

namespace {
// Activation is input presence, including dead triggers. The fixtures follow
// R8 capture order and external type values; ... does not consume an index.
class IfRuleTest : public RedexTest {
 protected:
  void SetUp() override {
    const char* dexfile = std::getenv("pg_config_e2e_dexfile");
    ASSERT_NE(nullptr, dexfile);
    scope = load_classes_from_dex(DexLocation::make_location("", dexfile));
    apply_deobfuscated_names({scope}, ProguardMap());
  }
  void run(const std::string& rules) {
    config.evaluate_if_rules = true;
    std::istringstream input(rules);
    auto stats = proguard_parser::parse(input, &config);
    ASSERT_EQ(0, stats.parse_errors);
    EXPECT_EQ(0, stats.skipped_if_rules);
    ASSERT_TRUE(config.ok);
    process_proguard_rules(ProguardMap(), scope, {}, config, false);
  }
  void kept(const std::string& name, bool expected = true) {
    auto* c = type_class(DexType::get_type("Lp/" + name + ";"));
    ASSERT_NE(nullptr, c) << name;
    EXPECT_EQ(expected, root(c)) << name;
  }
  void method_kept(const std::string& name, bool expected = true) {
    auto* member = DexMethod::get_method("Lp/" + name);
    ASSERT_NE(nullptr, member) << name;
    ASSERT_NE(nullptr, member->as_def()) << name;
    EXPECT_EQ(expected, root(member->as_def())) << name;
  }
  void field_kept(const std::string& name, bool expected = true) {
    auto* member = DexField::get_field("Lp/" + name);
    ASSERT_NE(nullptr, member) << name;
    ASSERT_NE(nullptr, member->as_def()) << name;
    EXPECT_EQ(expected, root(member->as_def())) << name;
  }
  Scope scope;
  ProguardConfiguration config;
};
} // namespace

TEST_F(IfRuleTest, LazyClassCapture) {
  run("-if class p.A**$* -keep class p.K<2>");
  kept("KB$C");
  kept("KC", false);
}
TEST_F(IfRuleTest, LazyMemberCapture) {
  run("-if class p.E1b { void *_*(); } -keep class p.KE1b<1>");
  kept("KE1ba");
  kept("KE1ba_b", false);
}
TEST_F(IfRuleTest, MultipleTypeWitnesses) {
  run("-if class p.M2 { static p.X2* *; } -keep class p.K2<1>");
  kept("K2a");
  kept("K2b");
}
TEST_F(IfRuleTest, MultipleNameWitnesses) {
  run("-if class p.M2 { static p.X2* *; } -keep class p.K2<2>");
  kept("K2na");
  kept("K2nb");
}
TEST_F(IfRuleTest, AnyMemberPresence) {
  run("-if class p.M3 { *; } -keep class p.K3 "
      "-if class p.M3b { *; } -keep class p.K3b");
  kept("K3");
  kept("K3b");
}
TEST_F(IfRuleTest, PrimitiveReturnUsesExternalName) {
  run("-if class p.M4 { % get4(...); } -keep class p.K4<1>");
  kept("K4int");
  kept("K4I", false);
}
TEST_F(IfRuleTest, EllipsisDoesNotConsumeCaptureIndex) {
  run("-if class p.M4 { % get4(...); java.lang.String nm*; } "
      "-keep class p.K4C<2>");
  kept("K4CQ");
  kept("K4DQ", false);
}
TEST_F(IfRuleTest, PrimitiveParameterSubstitution) {
  run("-if class p.M5 { *** value5(); } "
      "-keepclassmembers class p.T5 { void set(<1>); }");
  method_kept("T5;.set:(I)V");
  method_kept("T5;.set:(Ljava/lang/String;)V", false);
  kept("T5", false);
}
TEST_F(IfRuleTest, ArrayParameterSubstitution) {
  run("-if class p.M6 { *** arr6(); } "
      "-keepclassmembers class p.T6 { void put(<1>); }");
  method_kept("T6;.put:([Ljava/lang/String;)V");
  method_kept("T6;.put:(Ljava/lang/String;)V", false);
}
TEST_F(IfRuleTest, AnnotatedClassCaptureIncludesPackage) {
  run("-if @p.Ann7 class * -keep class <1>K7");
  kept("C7K7");
  kept("C7", false);
}
TEST_F(IfRuleTest, AnnotatedReturnCaptureOrder) {
  run("-if @p.Ann8 class * { *** *(...); } -keep class p.K8<2>");
  kept("K8int");
  kept("K8void");
  kept("K8I", false);
  kept("K8beta", false);
}
TEST_F(IfRuleTest, AnnotatedMemberNameCaptureOrder) {
  run("-if @p.Ann8 class * { *** *(...); } -keep class p.K8<3>");
  kept("K8beta");
  kept("K8int", false);
}
TEST_F(IfRuleTest, ClassCaptureSubstitutesMemberType) {
  run("-if @p.Ann9 class * -keepclassmembers class * { <1> *; }");
  field_kept("U9;.handle:Lp/H9;");
  field_kept("U9;.other:Ljava/lang/Object;", false);
}
TEST_F(IfRuleTest, SerializerConsequentUsesBoundClassOnly) {
  run("-if @p.Ser class ** -keep class <1>$$serializer { *** INSTANCE; }");
  kept("Foo$$serializer");
  field_kept("Foo$$serializer;.INSTANCE:Lp/Foo$$serializer;");
  kept("Bar$$serializer", false);
}
