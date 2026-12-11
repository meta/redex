/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <map>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RenameClassesV2.h"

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

} // namespace
