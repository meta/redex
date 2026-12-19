/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <json/reader.h>
#include <json/value.h>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "DexUtil.h"
#include "RedexTestUtils.h"
#include "verify/VerifyUtil.h"

namespace {

struct ClassEntry {
  std::string original_name;
  std::string name;
  // The indented lines that follow the class line, as written.
  std::vector<std::string> members;
  bool operator==(const ClassEntry&) const = default;
};

// Reads the classes of a ProGuard-format map in file order, to compare their
// names with the dex. Keeps each class's indented member lines as written, to
// compare them with ProGuard's map. Skips empty lines and lines that start
// with `#`.
std::vector<ClassEntry> read_classes(const std::filesystem::path& path) {
  std::vector<ClassEntry> result;
  std::ifstream in(path);
  EXPECT_TRUE(in.good()) << path;
  std::string line;
  constexpr std::string_view kArrow = " -> ";
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == '#') {
      continue;
    }
    if (line[0] == ' ') {
      if (!result.empty()) {
        result.back().members.push_back(line);
      }
      continue;
    }
    auto arrow = line.find(kArrow);
    auto start = arrow + kArrow.size();
    if (arrow == std::string::npos || line.back() != ':' ||
        start >= line.size()) {
      ADD_FAILURE() << "not a class line: " << line;
      continue;
    }
    result.push_back({line.substr(0, arrow),
                      line.substr(start, line.size() - 1 - start),
                      {}});
  }
  return result;
}

} // namespace

// A run with `preserve_input_dexes` keeps the input dex, although its config
// runs passes that change code.
TEST(PreserveInputDexes, KeepsTheInputDex) {
  const char* pre = std::getenv("dex_pre");
  const char* post = std::getenv("dex_post");
  ASSERT_NE(pre, nullptr);
  ASSERT_NE(post, nullptr);
  EXPECT_GT(std::filesystem::file_size(pre), 0);
  EXPECT_TRUE(redex::are_files_equal(pre, post));
}

// The app ships the input dex, although RenameClassesPassV2 renames classes
// in memory during the run. So the names right of `->` in the class rename
// map must be the input dex's class names; the writer also keeps them in dex
// order.
// For each class found in ProGuard's map, expect that map's original name
// and member lines unchanged. This fixture has no other source of original
// names, so a class missing from ProGuard's map has its shipped name on both
// sides.
TEST_F(PreVerify, ClassRenameMapIsTheInputProguardMapOfTheInputClasses) {
  const char* proguard_map = std::getenv("proguard_map");
  const char* class_rename_map = std::getenv("class_rename_map");
  const char* redex_stats = std::getenv("redex_stats");
  ASSERT_NE(proguard_map, nullptr);
  ASSERT_NE(class_rename_map, nullptr);
  ASSERT_NE(redex_stats, nullptr);

  Json::Value stats;
  std::ifstream(redex_stats) >> stats;
  EXPECT_GT(stats["output_stats"]["pass_stats"]["RenameClassesPassV2#1"]
                 ["**num_renamed**"]
                     .asInt(),
            0);

  UnorderedMap<std::string, ClassEntry> proguard_classes;
  // If two class lines give the same obfuscated name, the later entry wins, as
  // in the class rename map.
  for (auto& entry : read_classes(proguard_map)) {
    auto name = entry.name;
    proguard_classes[std::move(name)] = std::move(entry);
  }

  std::vector<std::string> input_names;
  input_names.reserve(classes.size());
  for (const auto* cls : classes) {
    input_names.push_back(
        java_names::internal_to_external(cls->get_name()->str()));
  }
  ASSERT_FALSE(input_names.empty());

  const auto map_classes = read_classes(class_rename_map);
  std::vector<std::string> map_names;
  map_names.reserve(map_classes.size());
  for (const auto& entry : map_classes) {
    map_names.push_back(entry.name);
    auto it = proguard_classes.find(entry.name);
    if (it != proguard_classes.end()) {
      EXPECT_EQ(entry, it->second);
    } else {
      EXPECT_EQ(entry.original_name, entry.name);
    }
  }
  EXPECT_EQ(map_names, input_names);

  // ProGuard renamed this class and named `answer` and both `greet` methods
  // `a`. A stack frame names method `a` without its parameter types, so only
  // the line number tells the three apart: each method line must keep its
  // line range.
  auto test_class = std::find_if(
      map_classes.begin(), map_classes.end(), [](const ClassEntry& entry) {
        return entry.original_name ==
               "com.facebook.redex.test.instr.PreserveInputDexesTest";
      });
  ASSERT_NE(test_class, map_classes.end());
  EXPECT_NE(test_class->name, test_class->original_name);
  EXPECT_THAT(
      test_class->members,
      ::testing::IsSupersetOf(
          {::testing::MatchesRegex(" +[0-9]+:[0-9]+:int answer\\(\\) -> a"),
           ::testing::MatchesRegex(" +[0-9]+:[0-9]+:int greet\\(int\\) -> a"),
           ::testing::MatchesRegex(" +[0-9]+:[0-9]+:java.lang.String "
                                   "greet\\(java.lang.String\\) -> a")}));
}
