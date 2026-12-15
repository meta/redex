/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <optional>
#include <string>
#include <utility>

#include "RedexTest.h"
#include "StableClassKey.h"

using namespace stable_class_key;

namespace {

// A name with a different value in each field.
StableName sample_name() {
  StableName name;
  name.prefix = "com/x/Feed";
  name.body = 0x0123456789abcdefULL;
  name.kind = Kind::ANONYMOUS;
  name.site = 0x89abcdefU;
  name.host = 0xfedcba9876543210ULL;
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    name.sketch[j] = static_cast<uint8_t>(j * 37);
  }
  return name;
}

class StableClassKeyTest : public RedexTest {};

} // namespace

TEST_F(StableClassKeyTest, ordinal_prefix) {
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$1;"), "com/x/Feed");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$1Local;"), "com/x/Feed");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$bind$1;"), "com/x/Feed$bind");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$bind$1$1;"), "com/x/Feed$bind");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$$ExternalSyntheticLambda3;"),
            "com/x/Feed$");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$run$1$WhenMappings;"),
            "com/x/Feed$run");
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$$InternalSyntheticOutline0;"),
            "com/x/Feed$");
  // Names a developer chose, even when they end in a digit.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Http2;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$Mp4;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$ExternalSyntheticThing;"),
            std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x2/Feed;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("com/x/Feed$1"), std::nullopt);
  // The simple name's first segment, even when it starts with `$`.
  EXPECT_EQ(ordinal_prefix("L$1;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/$1;"), std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/$Feed$1;"), "com/x/$Feed");
  // The rule goes by spelling: a name a developer spells like D8's counts.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$MyExternalSynthetic2;"), "com/x/Feed");
  // A stable name's suffix is not part of the class name.
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed$ExternalSyntheticBar#abc2;"),
            std::nullopt);
  EXPECT_EQ(ordinal_prefix("Lcom/x/Feed#abc2;"), std::nullopt);
}

TEST_F(StableClassKeyTest, normalize_member_name) {
  EXPECT_EQ(normalize_member_name("lambda$bind$3"), "lambda$bind$#");
  // D8's suffix names the member's own class, `/` spelled `-`.
  EXPECT_EQ(normalize_member_name("lambda$bind$3$Feed", "Feed"),
            "lambda$bind$#");
  EXPECT_EQ(normalize_member_name("lambda$bind$0$com-x-Outer$Inner",
                                  "com/x/Outer$Inner"),
            "lambda$bind$#");
  EXPECT_EQ(
      normalize_member_name("lambda$bind$0$com-x-Outer$1", "com/x/Outer$1"),
      "lambda$bind$#");
  EXPECT_EQ(normalize_member_name("lambda$bind$3$Feed", "Other"),
            "lambda$bind$3$Feed");
  EXPECT_EQ(normalize_member_name("bind$lambda$2"), "bind$lambda$#");
  EXPECT_EQ(normalize_member_name("bind$lambda-2"), "bind$lambda-#");
  EXPECT_EQ(normalize_member_name("access$100"), "access$#");
  EXPECT_EQ(normalize_member_name("$r8$lambda$aB9_x"), "$r8$lambda$#");
  // A suffix that would leave no numbered name stays: in `Feed$1`,
  // `lambda$Feed$1` is the first lambda of `Feed`.
  EXPECT_EQ(normalize_member_name("lambda$Feed$1", "Feed$1"), "lambda$Feed$#");
  // kotlinc's lambda of a multifile class part names the part's simple name.
  EXPECT_EQ(normalize_member_name("NavDisplay$lambda$22$NavDisplayKt__Nav",
                                  "NavDisplayKt__Nav"),
            "NavDisplay$lambda$#");
  EXPECT_EQ(
      normalize_member_name("NavDisplay$lambda$22$NavDisplayKt__Nav", "Other"),
      "NavDisplay$lambda$22$NavDisplayKt__Nav");
  // A Kotlin module suffix names the build module, which differs between
  // builds of unchanged code; Redex replaces it on instance methods only.
  auto instance = [](std::string_view) { return MethodKind::INSTANCE; };
  auto of_static = [](std::string_view) { return MethodKind::STATIC; };
  EXPECT_EQ(normalize_member_name("getItems$ui_graphics", {}, instance),
            "getItems$MOD");
  EXPECT_EQ(normalize_member_name("getItems$example_androidx_compose_ui", {},
                                  instance),
            "getItems$MOD");
  // A lifted local function is static: its two names stay apart.
  EXPECT_EQ(normalize_member_name("fling_Q1$toOffset", {}, of_static),
            "fling_Q1$toOffset");
  EXPECT_NE(normalize_member_name("fling_Q1$toOffset", {}, of_static),
            normalize_member_name("fling_Q1$toVelocity", {}, of_static));
  // If the method kind is unknown, keep the possible module suffix.
  EXPECT_EQ(normalize_member_name("getItems$ui_graphics"),
            "getItems$ui_graphics");
  EXPECT_EQ(normalize_member_name(
                "getItems$ui_graphics", {},
                [](std::string_view) { return MethodKind::UNKNOWN; }),
            "getItems$ui_graphics");
  // A static helper follows its member's kind: here `draw$ui_graphics` is an
  // instance method.
  auto member_is_instance = [](std::string_view n) {
    return n == "draw$ui_graphics" || n == "draw$other_module" ||
                   n == "getBar$ui_graphics" || n == "getBar$other_module"
               ? MethodKind::INSTANCE
               : MethodKind::STATIC;
  };
  EXPECT_EQ(normalize_member_name("foo$default", {}, member_is_instance),
            "foo$default");
  EXPECT_EQ(
      normalize_member_name("draw$ui_graphics$default", {}, member_is_instance),
      "draw$MOD$default");
  EXPECT_EQ(normalize_member_name("draw$other_module$default", {},
                                  member_is_instance),
            "draw$MOD$default");
  EXPECT_NE(normalize_member_name("draw$default", {}, member_is_instance),
            normalize_member_name("draw$ui_graphics$default", {},
                                  member_is_instance));
  EXPECT_EQ(normalize_member_name("getBar$ui_graphics$annotations", {},
                                  member_is_instance),
            "getBar$MOD$annotations");
  EXPECT_EQ(normalize_member_name("getBar$other_module$annotations", {},
                                  member_is_instance),
            "getBar$MOD$annotations");
  EXPECT_EQ(normalize_member_name("getBar$annotations", {}, member_is_instance),
            "getBar$annotations");
  // A lifted local function's default-argument wrapper: its member is static.
  EXPECT_EQ(normalize_member_name("fling_Q1$toOffset$default", {},
                                  member_is_instance),
            "fling_Q1$toOffset$default");
  // kotlinc's static `$suspendImpl` of an open suspend member.
  EXPECT_EQ(normalize_member_name("collect$suspendImpl", {}, of_static),
            "collect$suspendImpl");
  EXPECT_EQ(normalize_member_name("foo$1", {}, instance), "foo$1");
  // A synthetic member's head is not a module suffix.
  EXPECT_EQ(normalize_member_name("access$release", {}, instance),
            "access$release");
  EXPECT_EQ(normalize_member_name("lambda$bind", {}, instance), "lambda$bind");
  EXPECT_EQ(normalize_member_name("run"), "run");
}

TEST_F(StableClassKeyTest, parse_rejects_an_empty_prefix_and_other_kinds) {
  auto text = sample_name().descriptor();
  ASSERT_TRUE(StableName::parse_descriptor(text));
  auto suffix = text.substr(text.find('#'));
  EXPECT_FALSE(StableName::parse_descriptor("L" + suffix));
  // Prefixes no class name can start with, such as an alternation of
  // descriptors in a regular-expression row.
  for (const auto* prefix :
       {"com/x/Named;|Lcom/x/Outer", "com//x/Feed", "/com/x/Feed", "com/x/",
        "com.x.Feed", "com/x/(Feed|Other)", "com/x/Feed:Other",
        "com/x/Feed Other"}) {
    EXPECT_FALSE(
        StableName::parse_descriptor(std::string("L") + prefix + suffix))
        << prefix;
  }
  EXPECT_TRUE(StableName::parse_descriptor("Lcom/x-y/Feed_1$bind$" + suffix));
  auto other_kind = text;
  other_kind[text.find('#') + 1 + 13] = 'z';
  EXPECT_FALSE(StableName::parse_descriptor(other_kind));
}

// Prefixes keep their bytes: one from a ProGuard map can hold `!` (a Kotlin
// class named `Feed!` with backticks), and one from a dex holds U+10400 as two
// 3-byte surrogates. Each round-trips.
TEST_F(StableClassKeyTest, prefixes_the_writer_takes_round_trip) {
  const std::string supplementary = "\xed\xa0\x81\xed\xb0\x80";
  EXPECT_EQ(ordinal_prefix("Lp/Feed!$bind$1;"), "p/Feed!$bind");
  auto numbered = "L" + supplementary + "$1;";
  EXPECT_EQ(ordinal_prefix(numbered), supplementary);
  for (const auto& prefix : {std::string("p/Feed!$bind"), supplementary,
                             "p/" + supplementary + "$bind"}) {
    auto n = sample_name();
    n.prefix = prefix;
    EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n) << prefix;
  }
}

TEST_F(StableClassKeyTest, form_and_round_trip) {
  auto n = sample_name();
  auto s = n.str();
  EXPECT_EQ(s.rfind("com/x/Feed#", 0), 0u) << s;
  EXPECT_EQ(s.size(), std::string("com/x/Feed#").size() + SUFFIX_WIDTH);
  EXPECT_EQ(SUFFIX_WIDTH, 86u);
  for (char c : s.substr(s.find('#') + 1)) {
    EXPECT_TRUE((c >= 'a' && c <= 'z') || (c >= '2' && c <= '7')) << s;
  }
  EXPECT_EQ(n.descriptor(), "L" + s + ";");
  EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n);
  EXPECT_EQ(StableName::parse_descriptor(s), std::nullopt);
  auto upper = n.descriptor();
  upper[upper.size() - 2] = 'A';
  EXPECT_EQ(StableName::parse_descriptor(upper), std::nullopt);
  EXPECT_EQ(StableName::parse_descriptor("Lcom/x/Feed#abc;"), std::nullopt);
}

// Each field in place, most significant bit first, and each kind's letter.
TEST_F(StableClassKeyTest, form_is_fixed) {
  EXPECT_EQ(sample_name().str(),
            "com/x/Feed#aci2fm6e2xtpp"
            "a"
            "ce2xtpp"
            "p5xf2tb3fimqq"
            "aabfjjxzjoo6amue24uxxtqqmk2qownl7zajfzjxrhoc44gdcvt3");
  for (auto [kind, letter] :
       {std::pair{Kind::D8_LAMBDA, 'd'}, std::pair{Kind::KOTLIN, 'k'},
        std::pair{Kind::ANONYMOUS, 'a'}, std::pair{Kind::OTHER, 'o'}}) {
    auto n = sample_name();
    n.kind = kind;
    auto s = n.str();
    EXPECT_EQ(s[s.find('#') + 1 + BODY_WIDTH], letter);
    EXPECT_EQ(StableName::parse_descriptor(n.descriptor()), n);
  }
}

TEST_F(StableClassKeyTest, similarity_is_the_fraction_of_equal_slots) {
  auto n = sample_name();
  EXPECT_EQ(n.similarity(n), 1.0);
  auto one_slot = n;
  one_slot.sketch[5] ^= 1;
  EXPECT_EQ(n.similarity(one_slot), 31.0 / 32);
  auto half = n;
  for (size_t j = 0; j < SKETCH_SLOTS; j += 2) {
    half.sketch[j] ^= 1;
  }
  EXPECT_EQ(n.similarity(half), 0.5);
  auto none = n;
  for (auto& slot : none.sketch) {
    slot ^= 1;
  }
  EXPECT_EQ(n.similarity(none), 0.0);
}
