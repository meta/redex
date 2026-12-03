/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <filesystem>
#include <gtest/gtest.h>
#include <optional>
#include <string>
#include <vector>

#include "DeterministicContainers.h"
#include "FrameworkApi.h"
#include "RedexTest.h"
#include "TypeUtil.h"

struct FrameworkApiTest : public RedexTest {
  static std::vector<std::string> description_files() {
    std::vector<std::string> files;
    for (const auto& entry : std::filesystem::recursive_directory_iterator(
             get_env("api_levels_dir"))) {
      auto name = entry.path().filename().string();
      if (name.starts_with("framework_classes_api_")) {
        files.push_back(entry.path().string());
      }
    }
    return files;
  }

  static std::optional<std::string> description_file(int api_level) {
    auto name = "framework_classes_api_" + std::to_string(api_level) + ".txt";
    for (const auto& file : description_files()) {
      if (std::filesystem::path(file).filename() == name) {
        return file;
      }
    }
    return std::nullopt;
  }
};

// Every embedded API level description loads, has `java.lang.Object`, and
// lists no `$-CC` companion class, which only D8 desugaring would add.
TEST_F(FrameworkApiTest, every_description_describes_the_platform) {
  auto files = description_files();
  ASSERT_FALSE(files.empty());
  for (const auto& file : files) {
    SCOPED_TRACE(file);
    std::optional<api::AndroidSDK> sdk;
    EXPECT_NO_THROW(sdk.emplace(file));
    if (!sdk) {
      continue;
    }
    EXPECT_TRUE(sdk->has_type(type::java_lang_Object()));
    EXPECT_TRUE(unordered_none_of(
        sdk->get_framework_classes(),
        [](const auto& p) { return p.first->str().ends_with("$-CC;"); }));
  }
}

// `MediaMetadataRetriever` implements `AutoCloseable` since API 29.
TEST_F(FrameworkApiTest, interfaces_are_those_of_the_level) {
  auto* retriever =
      DexType::make_type("Landroid/media/MediaMetadataRetriever;");
  auto* auto_closeable = DexType::make_type("Ljava/lang/AutoCloseable;");
  auto api_28 = description_file(28);
  auto api_29 = description_file(29);
  ASSERT_TRUE(api_28 && api_29);
  auto implements_in = [&](const std::string& file) {
    api::AndroidSDK sdk(file);
    const auto& interfaces =
        sdk.get_framework_classes().at(retriever).interfaces;
    return std::ranges::find(interfaces, auto_closeable) != interfaces.end();
  };
  EXPECT_FALSE(implements_in(*api_28));
  EXPECT_TRUE(implements_in(*api_29));
}
