/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <array>
#include <gtest/gtest.h>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexEncoding.h"
#include "DexUtil.h"
#include "JsonWrapper.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RenameClassesV2.h"
#include <locator.h>

namespace {

// Without a wide marker, three-digit names cover 62^3 indices; with one, the
// three-digit names start with any digit but 'z'.
constexpr uint32_t kThreeDigitIndices = 62 * 62 * 62;
constexpr uint32_t kThreeDigitNames = 61 * 62 * 62;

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

  // Renames `count` classes in the root store, split into dexes of legal size,
  // and returns their new names in class order.
  std::vector<std::string> rename(uint32_t count, bool avoid_collisions) {
    auto classes = make_classes("Foo", count);
    Json::Value pass_json(Json::objectValue);
    pass_json["avoid_type_lookup_table_collisions"] = avoid_collisions;
    run({{"classes", split_into_dexes(classes)}}, pass_json);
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

  static size_t count_digits(const std::string& name) {
    EXPECT_TRUE(name.starts_with("LX/")) << name;
    return name.size() - 4;
  }

  static uint32_t decode(const std::string& name) {
    return facebook::Locator::decodeGlobalClassIndex(name.c_str());
  }

  static uint32_t bucket_hash(const std::string& name) {
    return static_cast<uint32_t>(java_hashcode_of_utf8_string(name.c_str()));
  }

  // Expects that sorting `names` as strings also sorts their decoded values.
  static void expect_values_grow_with_names(std::vector<std::string> names) {
    std::sort(names.begin(), names.end());
    for (size_t i = 1; i < names.size(); ++i) {
      EXPECT_LT(decode(names[i - 1]), decode(names[i]))
          << names[i - 1] << " " << names[i];
    }
  }

  // Splits `classes` into dexes small enough to be real ones: a dex holds at
  // most 65,535 type ids, and these classes also refer to java.lang.Object.
  static std::vector<std::vector<DexClass*>> split_into_dexes(
      const std::vector<DexClass*>& classes) {
    constexpr size_t kMaxClassesPerDex = 65534;
    std::vector<std::vector<DexClass*>> dexes;
    for (size_t i = 0; i < classes.size(); ++i) {
      if (i % kMaxClassesPerDex == 0) {
        dexes.emplace_back();
      }
      dexes.back().push_back(classes[i]);
    }
    return dexes;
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
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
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
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
}

// Without collision avoidance, a scope of at most 62^3 classes fits the width
// its size needs, so names keep that width.
TEST_F(RenameClassesV2Test, keepsScopeWidthWithoutOverflow) {
  auto names = rename(62 * 62 + 2, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/000;");
  EXPECT_EQ(names.back(), "LX/101;");
  EXPECT_EQ(metrics.at("num_digits"), 3);
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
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
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
}

// One-digit names share buckets in a 64-bucket type lookup table, so 60
// classes in one dex run out of one-digit names that reach a free bucket. The
// rest get longer names, every name still lands on a free bucket, and names
// sort in the order of their values.
TEST_F(RenameClassesV2Test, oneDigitScopeWidensOnlyWhatItMust) {
  auto names = rename(60, /* avoid_collisions */ true);
  ArtTypeLookupTable table(static_cast<uint32_t>(names.size()), {});
  size_t widened = 0;
  size_t widest = 0;
  for (const auto& name : names) {
    auto hash = bucket_hash(name);
    EXPECT_FALSE(table.has_bucket(hash)) << name;
    table.insert(hash);
    widened += count_digits(name) > 1 ? 1 : 0;
    widest = std::max(widest, count_digits(name));
  }
  EXPECT_EQ(names[50], "LX/o;");
  EXPECT_EQ(names[51], "LX/z0;");
  EXPECT_EQ(names.back(), "LX/zQ;");
  EXPECT_EQ(widened, 9u);
  EXPECT_EQ(widest, 2u);
  EXPECT_EQ(metrics.at("num_widened_names"), 9);
  EXPECT_EQ(metrics.at("num_digits"), 2);
  expect_values_grow_with_names(names);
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
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
}

// Exactly 62^3 classes fit three-digit names without a wide marker.
TEST_F(RenameClassesV2Test, sixtyTwoCubedClassesKeepThreeDigitsWithoutMarker) {
  auto names = rename(kThreeDigitIndices, /* avoid_collisions */ false);
  EXPECT_EQ(names.back(), "LX/zzz;");
  EXPECT_EQ(metrics.at("num_digits"), 3);
  EXPECT_EQ(metrics.at("num_widened_names"), 0);
}

// One class more than 62^3 keeps three digits for most classes, and only the
// classes past them get four-digit names, which start with the marker 'z' so
// that they sort after every three-digit name.
TEST_F(RenameClassesV2Test, onlyIndicesPastThreeDigitsWiden) {
  auto names = rename(kThreeDigitIndices + 1, /* avoid_collisions */ false);
  EXPECT_EQ(names.front(), "LX/000;");
  EXPECT_EQ(names[kThreeDigitNames - 1], "LX/yzz;");
  EXPECT_EQ(names[kThreeDigitNames], "LX/z000;");
  EXPECT_EQ(names.back(), "LX/z100;");
  EXPECT_EQ(metrics.at("num_digits"), 4);
  EXPECT_EQ(metrics.at("num_widened_names"),
            kThreeDigitIndices + 1 - kThreeDigitNames);
}

// A module whose consecutive indices cross from three into four digits keeps
// them consecutive, and the next module continues after it. The root ends two
// names before the last three-digit name of a layout with one marker, so the
// first module crosses it; the third module pushes the scope past 62^3
// classes, so the names need that marker.
TEST_F(RenameClassesV2Test, moduleCrossingThreeDigitsStaysConsecutive) {
  auto root = make_classes("Root", kThreeDigitNames - 2);
  auto module1 = make_classes("ModOne", 4);
  auto module2 = make_classes("ModTwo", 2);
  auto module3 = make_classes("ModThree", 4000);
  run({{"classes", split_into_dexes(root)},
       {"module1", {module1}},
       {"module2", {module2}},
       {"module3", {module3}}},
      Json::Value(Json::objectValue));
  EXPECT_EQ(
      names_of(module1),
      (std::vector<std::string>{"LX/yzy;", "LX/yzz;", "LX/z000;", "LX/z001;"}));
  EXPECT_EQ(names_of(module2),
            (std::vector<std::string>{"LX/z002;", "LX/z003;"}));
  EXPECT_EQ(names_of(module3).front(), "LX/z004;");
  EXPECT_EQ(metrics.at("num_digits"), 4);
  EXPECT_EQ(metrics.at("num_widened_names"), 2 + 2 + 4000);
}

// A root dex whose skipped indices ran past the three-digit names keeps
// three-digit names for most of its classes, and a module after it gets
// consecutive wider names that sort after every root name.
TEST_F(RenameClassesV2Test, moduleAfterOverflowStaysConsecutive) {
  auto root = make_classes("Root", 60000);
  auto module = make_classes("Mod", 4);
  Json::Value pass_json(Json::objectValue);
  pass_json["avoid_type_lookup_table_collisions"] = true;
  run({{"classes", {root}}, {"module", {module}}}, pass_json);
  uint32_t max_root_value = 0;
  std::string max_root_name;
  size_t root_widened = 0;
  for (const auto& name : names_of(root)) {
    max_root_name = std::max(max_root_name, name);
    max_root_value = std::max(max_root_value, decode(name));
    root_widened += count_digits(name) > 3 ? 1 : 0;
  }
  EXPECT_GT(root_widened, 0u);
  EXPECT_LT(root_widened, root.size());
  auto module_names = names_of(module);
  for (size_t i = 0; i < module_names.size(); ++i) {
    const auto& name = module_names[i];
    EXPECT_GT(count_digits(name), 3u) << name;
    EXPECT_GT(name, max_root_name);
    EXPECT_GT(decode(name), max_root_value) << name;
    if (i > 0) {
      EXPECT_EQ(decode(name), decode(module_names[i - 1]) + 1) << name;
    }
  }
}

// Three-digit names share few Java hash codes, so a nearly full type lookup
// table leaves some classes without a free bucket among them; only those get
// four-digit names. The second dex first reuses three-digit indices that the
// first dex skipped, below the highest one the first dex took, and then
// continues past them with four-digit names. Every renamed class lands on a
// bucket that neither a kept class (including its collision chain) nor
// another renamed class of its dex occupies, and values grow in class order
// within a dex.
TEST_F(RenameClassesV2Test, collisionAvoidanceWidensOnlyWhatItMust) {
  auto dex0 = make_classes("First", 30000);
  auto kept = make_classes("kept/Kept", 2000, /* renamable */ false);
  dex0.insert(dex0.end(), kept.begin(), kept.end());
  auto dex1 = make_classes("Second", 30000);
  Json::Value pass_json(Json::objectValue);
  pass_json["avoid_type_lookup_table_collisions"] = true;
  pass_json["dont_rename_packages"].append("kept/");
  run({{"classes", {dex0, dex1}}}, pass_json);

  std::vector<std::string> all_names;
  std::array<size_t, 2> four_digit_names = {0, 0};
  uint32_t max_narrow_value_in_dex0 = 0;
  bool dex1_reuses_skipped_index = false;
  for (size_t d = 0; d < 2; ++d) {
    const auto& dex = d == 0 ? dex0 : dex1;
    std::vector<uint32_t> kept_hashes;
    for (auto* cls : dex) {
      if (cls->get_name()->str().starts_with("Lkept/")) {
        kept_hashes.push_back(bucket_hash(cls->get_name()->str_copy()));
      }
    }
    EXPECT_EQ(kept_hashes.size(), d == 0 ? 2000u : 0u);
    ArtTypeLookupTable table(static_cast<uint32_t>(dex.size()), kept_hashes);
    uint32_t last_value = 0;
    bool first = true;
    for (auto* cls : dex) {
      auto name = cls->get_name()->str_copy();
      if (name.starts_with("Lkept/")) {
        continue;
      }
      auto digits = count_digits(name);
      ASSERT_TRUE(digits == 3 || digits == 4) << name;
      EXPECT_EQ(name[3] == 'z', digits == 4) << name;
      four_digit_names[d] += digits == 4 ? 1 : 0;
      auto hash = bucket_hash(name);
      EXPECT_FALSE(table.has_bucket(hash)) << name;
      table.insert(hash);
      auto value = decode(name);
      EXPECT_TRUE(first || value > last_value) << name;
      first = false;
      last_value = value;
      all_names.push_back(name);
      if (digits == 3 && d == 0) {
        max_narrow_value_in_dex0 = std::max(max_narrow_value_in_dex0, value);
      } else if (digits == 3) {
        dex1_reuses_skipped_index =
            dex1_reuses_skipped_index || value < max_narrow_value_in_dex0;
      }
    }
  }
  EXPECT_EQ(four_digit_names[0], 5131u);
  EXPECT_EQ(four_digit_names[1], 5178u);
  EXPECT_TRUE(dex1_reuses_skipped_index);
  expect_values_grow_with_names(all_names);
  EXPECT_EQ(metrics.at("num_digits"), 4);
  EXPECT_EQ(metrics.at("num_widened_names"), 5131 + 5178);
}

// The classes of a second dex reuse one-digit names that the first dex
// skipped, although the first dex already needed two-digit names.
TEST_F(RenameClassesV2Test, skippedIndicesAreReusedAfterNamesWiden) {
  auto dex0 = make_classes("First", 60);
  auto dex1 = make_classes("Second", 2);
  Json::Value pass_json(Json::objectValue);
  pass_json["avoid_type_lookup_table_collisions"] = true;
  run({{"classes", {dex0, dex1}}}, pass_json);
  EXPECT_EQ(names_of(dex0)[51], "LX/z0;");
  EXPECT_EQ(names_of(dex1), (std::vector<std::string>{"LX/p;", "LX/q;"}));
}

// 20,000 root classes skip about 71,000 indices while avoiding collisions, so
// the consecutive indices of a module of 150,000 classes, in three dexes, run
// past the three-digit names: the module continues from 'yzz' into 'z000', and
// the next module's range starts after its last name.
TEST_F(RenameClassesV2Test, moduleCrossingWidthsAfterCollisionAvoidance) {
  auto root = make_classes("Root", 20000);
  auto module1 = make_classes("ModOne", 150000);
  auto module2 = make_classes("ModTwo", 2);
  Json::Value pass_json(Json::objectValue);
  pass_json["avoid_type_lookup_table_collisions"] = true;
  run({{"classes", {root}},
       {"module1", split_into_dexes(module1)},
       {"module2", {module2}}},
      pass_json);
  auto names1 = names_of(module1);
  auto yzz = std::find(names1.begin(), names1.end(), "LX/yzz;");
  ASSERT_NE(yzz, names1.end());
  ASSERT_NE(yzz + 1, names1.end());
  EXPECT_EQ(*(yzz + 1), "LX/z000;");
  EXPECT_EQ(names1.front(), "LX/Nml;");
  EXPECT_EQ(names1.back(), "LX/z1o6;");
  EXPECT_EQ(names_of(module2),
            (std::vector<std::string>{"LX/z1o7;", "LX/z1o8;"}));
  EXPECT_EQ(metrics.at("num_widened_names"), 6953);
  uint32_t max_root = 0;
  for (const auto& name : names_of(root)) {
    max_root = std::max(max_root, decode(name));
  }
  EXPECT_LT(max_root, decode(names1.front()));
  EXPECT_LT(decode(names1.back()), decode(names_of(module2).front()));
}

// Wide names find free buckets only among the names their markers start. With
// 3,000 classes in one dex, the attempts with one marker ('z') and with two
// ('y' and 'z') run out of names that reach a free bucket, so the pass takes
// 'x' as a third marker. All wide names assigned here start with 'x', the
// lowest marker, the two-digit names with a lower digit, and no name gets
// more than three digits.
TEST_F(RenameClassesV2Test, moreWideMarkersWhenWideNamesRunOutToo) {
  auto names = rename(3000, /* avoid_collisions */ true);
  size_t two = 0;
  size_t three = 0;
  std::set<char> wide_leads;
  char highest_narrow_lead = '0';
  for (const auto& name : names) {
    auto digits = count_digits(name);
    ASSERT_TRUE(digits == 2 || digits == 3) << name;
    if (digits == 2) {
      ++two;
      highest_narrow_lead = std::max(highest_narrow_lead, name[3]);
    } else {
      ++three;
      wide_leads.insert(name[3]);
    }
  }
  EXPECT_EQ(wide_leads, std::set<char>{'x'});
  EXPECT_EQ(highest_narrow_lead, 'w');
  EXPECT_EQ(two, 1698u);
  EXPECT_EQ(three, 1302u);
  EXPECT_EQ(metrics.at("num_digits"), 3);
  EXPECT_EQ(metrics.at("num_widened_names"), 1302);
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
