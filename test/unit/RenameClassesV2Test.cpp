/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <limits>
#include <map>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "JsonWrapper.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RenameClassesV2.h"
#include <locator.h>

namespace {

struct StoreSpec {
  std::string name;
  std::vector<std::vector<DexClass*>> dexes;
};

class RenameClassesV2Test : public RedexTest {
 protected:
  // Creates `count` empty classes named `<prefix><i>`. Renamable classes are
  // force-renamed; the others must be kept by the pass configuration.
  static std::vector<DexClass*> make_classes(const std::string& prefix,
                                             uint32_t count,
                                             bool renamable = true) {
    std::vector<DexClass*> classes;
    classes.reserve(count);
    for (uint32_t i = 0; i < count; ++i) {
      ClassCreator cc(
          DexType::make_type("L" + prefix + std::to_string(i) + ";"));
      cc.set_super(type::java_lang_Object());
      auto* cls = cc.create();
      if (renamable) {
        cls->rstate.set_force_rename();
      }
      classes.push_back(cls);
    }
    return classes;
  }

  void run(const std::vector<StoreSpec>& specs, const Json::Value& pass_json) {
    Json::Value json(Json::objectValue);
    json["RenameClassesPassV2"] = pass_json;
    ConfigFiles config(json);
    config.parse_global_config();
    RenameClassesPassV2 pass;
    PassManager manager({&pass}, config);
    std::vector<DexStore> stores;
    for (const auto& spec : specs) {
      DexStore store(spec.name);
      for (const auto& dex : spec.dexes) {
        store.add_classes(dex);
      }
      stores.emplace_back(std::move(store));
    }
    manager.run_passes(stores, config);

    for (const auto& info : manager.get_pass_info()) {
      if (info.name.find("RenameClassesPassV2") != std::string::npos) {
        for (const auto& [k, v] : UnorderedIterable(info.metrics)) {
          metrics[k] = v;
        }
      }
    }
  }

  // Renames `count` classes in one root-store dex and returns their new names
  // in dex order.
  std::vector<std::string> rename(uint32_t count, bool avoid_collisions) {
    auto classes = make_classes("Foo", count);
    Json::Value pass_json(Json::objectValue);
    pass_json["avoid_type_lookup_table_collisions"] = avoid_collisions;
    run({{"classes", {classes}}}, pass_json);
    return names_of(classes);
  }

  static std::vector<std::string> names_of(
      const std::vector<DexClass*>& classes) {
    std::vector<std::string> names;
    names.reserve(classes.size());
    for (auto* cls : classes) {
      names.push_back(cls->get_name()->str_copy());
    }
    return names;
  }

  std::map<std::string, int64_t> metrics;
};

// A small scope keeps the width its size needs: 100 classes fit in two
// digits.
TEST_F(RenameClassesV2Test, smallScopeUsesFewDigits) {
  auto names = rename(100, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/00;");
  EXPECT_EQ(names.back(), "LX/1b;");
  EXPECT_EQ(metrics.at("num_digits"), 2);
}

// The package prefix is not counted as digits.
TEST_F(RenameClassesV2Test, packagePrefixIsNotCountedAsDigits) {
  auto classes = make_classes("Foo", 100);
  Json::Value pass_json(Json::objectValue);
  pass_json["package_prefix"] = "p/";
  run({{"classes", {classes}}}, pass_json);
  auto names = names_of(classes);
  EXPECT_EQ(names.front(), "Lp/X/00;");
  EXPECT_EQ(names.back(), "Lp/X/1b;");
  EXPECT_EQ(metrics.at("num_digits"), 2);
}

// Without collision avoidance every index fits the width the scope needs, so
// names keep that width.
TEST_F(RenameClassesV2Test, keepsScopeWidthWithoutOverflow) {
  auto names = rename(62 * 62 + 2, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/000;");
  EXPECT_EQ(names.back(), "LX/101;");
  EXPECT_EQ(metrics.at("num_digits"), 3);
}

// An empty scope reports one digit and renames nothing.
TEST_F(RenameClassesV2Test, emptyScopeReportsOneDigit) {
  auto names = rename(0, /* avoid_collisions */ false);
  EXPECT_TRUE(names.empty());
  EXPECT_EQ(metrics.at("num_digits"), 1);
}

// A single class gets a one-digit name.
TEST_F(RenameClassesV2Test, singleClassGetsOneDigit) {
  auto names = rename(1, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/0;");
  EXPECT_EQ(metrics.at("num_digits"), 1);
}

// Scopes at the edges of a digit count get the same counts as before: 62 and
// 3,844 (62^2) classes still fit one and two digits, and one more class needs
// one more digit. Each test renames once, because the names of a second run in
// the same test would collide with the first.
TEST_F(RenameClassesV2Test, sixtyTwoClassesFitOneDigit) {
  rename(62, /* avoid_collisions */ false);
  EXPECT_EQ(metrics.at("num_digits"), 1);
}

TEST_F(RenameClassesV2Test, sixtyThreeClassesNeedTwoDigits) {
  rename(63, /* avoid_collisions */ false);
  EXPECT_EQ(metrics.at("num_digits"), 2);
}

TEST_F(RenameClassesV2Test, sixtyTwoSquaredClassesFitTwoDigits) {
  rename(62 * 62, /* avoid_collisions */ false);
  EXPECT_EQ(metrics.at("num_digits"), 2);
}

TEST_F(RenameClassesV2Test, oneMoreThanSixtyTwoSquaredNeedsThreeDigits) {
  rename(62 * 62 + 1, /* avoid_collisions */ false);
  EXPECT_EQ(metrics.at("num_digits"), 3);
}

// A scope of at most 62 classes gets one-digit names.
TEST_F(RenameClassesV2Test, tinyScopeUsesOneDigit) {
  auto names = rename(10, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/0;");
  EXPECT_EQ(names.back(), "LX/9;");
  EXPECT_EQ(metrics.at("num_digits"), 1);
}

// With collision avoidance, 60 classes in one dex run out of one-digit names
// that reach a free bucket of its 64-bucket type lookup table, so the pass
// names every class again with two digits.
TEST_F(RenameClassesV2Test, collisionAvoidanceRetriesWithOneMoreDigit) {
  auto names = rename(60, /* avoid_collisions */ true);
  for (const auto& name : names) {
    EXPECT_EQ(name.size(), 6u) << name;
  }
  EXPECT_EQ(metrics.at("num_digits"), 2);
}

// A module dex fits when its renamed classes fit. Its kept classes still take
// index slots, but they get no names. Here the root classes use up about
// 91,000 indices while avoiding collisions, so the module's 140,000 renamed
// classes end below 62^3, while its 10,000 kept classes at the end run past
// it.
TEST_F(RenameClassesV2Test, moduleKeptClassesPastItsLastNameDoNotWiden) {
  auto root = make_classes("Root", 20000);
  auto module = make_classes("Mod", 140000);
  auto kept = make_classes("kept/Kept", 10000, /* renamable */ false);
  module.insert(module.end(), kept.begin(), kept.end());
  Json::Value pass_json(Json::objectValue);
  pass_json["avoid_type_lookup_table_collisions"] = true;
  pass_json["dont_rename_packages"].append("kept/");
  run({{"classes", {root}}, {"module", {module}}}, pass_json);
  EXPECT_EQ(module[139999]->get_name()->str(), "LX/yCo;");
  EXPECT_EQ(kept.back()->get_name()->str(), "Lkept/Kept9999;");
  EXPECT_EQ(metrics.at("num_digits"), 3);
}

// Every layout with at most two minimum digits: names are ordered as strings
// and as decoded values, no name is a prefix of the next one (so, as they are
// sorted, of any later one), a name is wide exactly when its index is past
// the narrow ones, and the layout names exactly its capacity.
TEST_F(RenameClassesV2Test, everySmallLayoutIsOrderedAndPrefixFree) {
  RenameClassesPassV2 pass;
  for (size_t m = 1; m <= 2; ++m) {
    const uint64_t names_per_lead = m == 1 ? 1 : 62;
    for (size_t k = 0; k < 62; ++k) {
      const RenameClassesPassV2::NameLayout layout{m, k};
      const uint64_t narrow = (62 - k) * names_per_lead;
      std::string previous;
      uint32_t previous_value = 0;
      uint32_t index = 0;
      for (; auto name = pass.make_class_name(index, layout); ++index) {
        auto digits = name->substr(3, name->size() - 4);
        auto value = facebook::Locator::decodeGlobalClassIndex(name->c_str());
        ASSERT_EQ(digits.size(), index < narrow ? m : m + 1) << *name;
        if (index > 0) {
          ASSERT_LT(previous, digits) << *name;
          ASSERT_FALSE(digits.starts_with(previous)) << *name;
          ASSERT_LT(previous_value, value) << *name;
        }
        previous = digits;
        previous_value = value;
      }
      ASSERT_EQ(index, narrow + k * names_per_lead * 62) << m << "," << k;
      ASSERT_EQ(layout.narrow_capacity(), narrow) << m << "," << k;
      ASSERT_EQ(layout.capacity(), index) << m << "," << k;
    }
  }
}

// Two-digit names without markers are plain base 62. With a three-digit
// minimum and one marker, four-digit names start with 'z'; a second marker
// also takes 'y' from the three-digit names.
TEST_F(RenameClassesV2Test, markerBoundaries) {
  RenameClassesPassV2 pass;
  const RenameClassesPassV2::NameLayout plain{2, 0};
  EXPECT_EQ(pass.make_class_name(0, plain).value_or(""), "LX/00;");
  EXPECT_EQ(pass.make_class_name(61, plain).value_or(""), "LX/0z;");
  EXPECT_EQ(pass.make_class_name(62, plain).value_or(""), "LX/10;");
  EXPECT_EQ(pass.make_class_name(3843, plain).value_or(""), "LX/zz;");
  EXPECT_FALSE(pass.make_class_name(3844, plain).has_value());

  const RenameClassesPassV2::NameLayout one_marker{3, 1};
  EXPECT_EQ(pass.make_class_name(234483, one_marker).value_or(""), "LX/yzz;");
  EXPECT_EQ(pass.make_class_name(234484, one_marker).value_or(""), "LX/z000;");
  EXPECT_EQ(pass.make_class_name(472811, one_marker).value_or(""), "LX/zzzz;");
  EXPECT_FALSE(pass.make_class_name(472812, one_marker).has_value());

  // Renamed names have at most five digits, whatever the layout admits.
  const RenameClassesPassV2::NameLayout five{5, 0};
  EXPECT_EQ(pass.make_class_name(0, five).value_or(""), "LX/00000;");
  const RenameClassesPassV2::NameLayout four_one_marker{4, 1};
  EXPECT_EQ(pass.make_class_name(14538008, four_one_marker).value_or(""),
            "LX/z0000;");
  const RenameClassesPassV2::NameLayout six{6, 0};
  EXPECT_FALSE(pass.make_class_name(0, six).has_value());
  const RenameClassesPassV2::NameLayout five_one_marker{5, 1};
  EXPECT_FALSE(pass.make_class_name(901356496, five_one_marker).has_value());

  const RenameClassesPassV2::NameLayout two_markers{3, 2};
  EXPECT_EQ(pass.make_class_name(230639, two_markers).value_or(""), "LX/xzz;");
  EXPECT_EQ(pass.make_class_name(230640, two_markers).value_or(""), "LX/y000;");
  EXPECT_EQ(pass.make_class_name(707295, two_markers).value_or(""), "LX/zzzz;");
  EXPECT_FALSE(pass.make_class_name(707296, two_markers).has_value());
}

// The capacities of the layouts the retries go through: one wide marker adds
// 62^3 - 62^2 names to a three-digit layout, and so does the rollover from
// 61 markers to one more minimum digit.
TEST_F(RenameClassesV2Test, layoutCapacities) {
  using NameLayout = RenameClassesPassV2::NameLayout;
  EXPECT_EQ((NameLayout{2, 0}.narrow_capacity()), 3844u);
  EXPECT_EQ((NameLayout{2, 0}.capacity()), 3844u);
  EXPECT_EQ((NameLayout{2, 0}.max_digits()), 2u);
  EXPECT_EQ((NameLayout{3, 1}.narrow_capacity()), 234484u);
  EXPECT_EQ((NameLayout{3, 1}.capacity()), 472812u);
  EXPECT_EQ((NameLayout{3, 1}.max_digits()), 4u);
  EXPECT_EQ((NameLayout{3, 2}.narrow_capacity()), 230640u);
  EXPECT_EQ((NameLayout{3, 2}.capacity()), 707296u);
  EXPECT_EQ((NameLayout{3, 61}.capacity()), 14541852u);
  EXPECT_EQ((NameLayout{4, 0}.capacity()), 14776336u);
}

// Walking the layouts one marker at a time from one minimum digit, the
// capacity always grows and names are at most one digit wider than the
// minimum. After 61 markers the next layout has one more minimum digit and
// no markers. Every layout up to five-digit names decodes into a Java int;
// the next one would need six digits.
TEST_F(RenameClassesV2Test, layoutsGrowUntilJavaIntRunsOut) {
  RenameClassesPassV2::NameLayout layout{1, 0};
  size_t layouts = 1;
  while (layout.values_fit_java_int()) {
    auto next = layout.with_one_more_marker();
    if (layout.wide_markers == 61) {
      EXPECT_EQ(next.min_digits, layout.min_digits + 1);
      EXPECT_EQ(next.wide_markers, 0u);
    } else {
      EXPECT_EQ(next.min_digits, layout.min_digits);
      EXPECT_EQ(next.wide_markers, layout.wide_markers + 1);
    }
    EXPECT_LE(next.max_digits(), next.min_digits + 1);
    if (next.values_fit_java_int()) {
      EXPECT_GT(next.capacity(), layout.capacity());
    }
    layout = next;
    ++layouts;
  }
  EXPECT_EQ(layout.min_digits, 5u);
  EXPECT_EQ(layout.wide_markers, 1u);
  EXPECT_EQ(layout.max_digits(), 6u);
  // {1, 0} through {5, 0}: 62 layouts for each of four minimum widths, then
  // {5, 0}, then the rejected {5, 1}.
  EXPECT_EQ(layouts, 4u * 62 + 2);
}

// The widest name of the last layout with five-digit names is "zzzzz", whose
// value 62^5 - 1 a Java int holds.
TEST_F(RenameClassesV2Test, widestFiveDigitNameFitsAJavaInt) {
  RenameClassesPassV2 pass;
  const RenameClassesPassV2::NameLayout layout{4, 61};
  ASSERT_TRUE(layout.values_fit_java_int());
  const auto last = static_cast<uint32_t>(layout.capacity() - 1);
  auto name = pass.make_class_name(last, layout).value_or("");
  EXPECT_EQ(name, "LX/zzzzz;");
  EXPECT_LE(facebook::Locator::decodeGlobalClassIndex(name.c_str()),
            static_cast<uint32_t>(std::numeric_limits<int32_t>::max()));
  EXPECT_FALSE(pass.make_class_name(last + 1, layout).has_value());
}

// Returns a pass configured with `value` as its `package_letter` option.
// Every call reconfigures the same pass, because a pass registers itself in
// the global pass registry for the life of the process.
RenameClassesPassV2& pass_with_package_letter(const char* value) {
  static RenameClassesPassV2 pass;
  Json::Value json;
  json["package_letter"] = value;
  pass.parse_config(JsonWrapper(json));
  return pass;
}

TEST_F(RenameClassesV2Test, acceptsPackageLetters) {
  for (const char* value : {"X", "S", "Z", "from_major_version"}) {
    EXPECT_NO_THROW(pass_with_package_letter(value)) << value;
  }
}

TEST_F(RenameClassesV2Test, majorVersionLetterIsUnknownBeforeEvalPass) {
  auto& pass = pass_with_package_letter("from_major_version");
  const RenameClassesPassV2::NameLayout layout{1, 0};
  EXPECT_THROW(pass.make_class_name(0, layout), RedexException);
  EXPECT_THROW(pass.get_package_letter(), RedexException);
}

TEST_F(RenameClassesV2Test, pinnedPackageLetterIsKnownWhenConfigured) {
  EXPECT_EQ(pass_with_package_letter("X").get_package_letter(), 'X');
  EXPECT_EQ(pass_with_package_letter("W").get_package_letter(), 'W');
}

TEST_F(RenameClassesV2Test, rejectsOtherPackageLetters) {
  for (const char* value :
       {"", "P", "R", "J", "A", "x", "t", "XY", "X ", "from_major", "major"}) {
    EXPECT_THROW(pass_with_package_letter(value), RedexException) << value;
  }
}

TEST_F(RenameClassesV2Test, pinnedPackageLetterNamesClasses) {
  const RenameClassesPassV2::NameLayout layout{1, 0};
  EXPECT_EQ(pass_with_package_letter("Y").make_class_name(0, layout), "LY/0;");
  EXPECT_EQ(pass_with_package_letter("S").make_class_name(0, layout), "LS/0;");
}

} // namespace
