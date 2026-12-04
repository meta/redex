/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <gtest/gtest.h>
#include <optional>
#include <string>
#include <vector>

#include "DeterministicContainers.h"
#include "FrameworkApi.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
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

  // The number of class records in a generated description: one unindented
  // header line per class, not counting the NUL trailer line.
  static size_t count_header_lines(const std::string& file) {
    std::ifstream in(file);
    size_t count = 0;
    std::string line;
    while (std::getline(in, line)) {
      if (!line.empty() && line != std::string(1, '\0') && line[0] != ' ') {
        ++count;
      }
    }
    return count;
  }

  // Loading `description` fails with an error that contains `location`.
  static void expect_rejected(const std::string& description,
                              const std::string& location) {
    SCOPED_TRACE(description);
    try {
      api::AndroidSDK::from_string(description);
      ADD_FAILURE() << "The description loaded";
    } catch (const RedexException& e) {
      EXPECT_NE(std::string(e.what()).find(location), std::string::npos)
          << e.what();
    }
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
    EXPECT_EQ(sdk->get_framework_classes().size(), count_header_lines(file));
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

// A record that does not parse fails the load and names its line, wherever it
// is; it never ends the description early.
TEST_F(FrameworkApiTest, malformed_records_are_rejected) {
  const std::string object = "Ljava/lang/Object; 1 Ljava/lang/Object; 0 0 0\n";
  // A header in the old format, without the interface count.
  expect_rejected(object +
                      "Ljava/util/Comparator; 1537 Ljava/lang/Object; 1 0\n"
                      "    M Ljava/util/Comparator;.compare:"
                      "(Ljava/lang/Object;Ljava/lang/Object;)I 1025\n",
                  "<string>:2");
  // A header with one field too many.
  expect_rejected(object + "LA; 1 Ljava/lang/Object; 0 0 0 0\n", "<string>:2");
  // A header whose access flags are not a number.
  expect_rejected(object + "LA; 1x Ljava/lang/Object; 0 0 0\n", "<string>:2");
  // A header whose count is negative.
  expect_rejected(object + "LA; 1 Ljava/lang/Object; 0 -1 0\n", "<string>:2");
  // A method whose access flags are not a number.
  expect_rejected(
      "LA; 1 Ljava/lang/Object; 0 1 0\n"
      "    M LA;.m:()V public\n" +
          object,
      "<string>:2");
  // A method without access flags.
  expect_rejected(
      "LA; 1 Ljava/lang/Object; 0 1 0\n"
      "    M LA;.m:()V\n" +
          object,
      "<string>:2");
  // A field where the header promises a method.
  expect_rejected(
      "LA; 1 Ljava/lang/Object; 0 1 0\n"
      "    F LA;.f:I 1\n",
      "<string>:2");
  // An interface line with access flags.
  expect_rejected(
      "LA; 1 Ljava/lang/Object; 1 0 0\n"
      "    I LB; 1\n",
      "<string>:2");
  // Fewer member lines than the header promises.
  expect_rejected(
      "LA; 1 Ljava/lang/Object; 0 2 0\n"
      "    M LA;.m:()V 1\n",
      "<string>:1");
  // Anything after the last record but the NUL trailer.
  expect_rejected(object + "garbage\n", "<string>:2");
  expect_rejected(object + std::string(1, '\0') + "\n" + object, "<string>:3");
}

// Blank lines, indentation and a final NUL trailer line (generated
// descriptions end with one) are allowed.
TEST_F(FrameworkApiTest, whitespace_and_nul_trailer_are_accepted) {
  auto sdk = api::AndroidSDK::from_string(
      "\n  LA; 1 Ljava/lang/Object; 1 1 1\n\n"
      "I LB;\n"
      "\tM LA;.m:()V 1\n"
      "        F LA;.f:I 1  \n"
      "Ljava/lang/Object; 1 Ljava/lang/Object; 0 0 0\n  \n" +
      std::string(1, '\0') + "\n");
  const auto& classes = sdk.get_framework_classes();
  ASSERT_EQ(classes.size(), 2);
  const auto& a = classes.at(DexType::make_type("LA;"));
  EXPECT_EQ(a.interfaces.size(), 1);
  EXPECT_EQ(a.mrefs_info.size(), 1);
  EXPECT_EQ(a.frefs_info.size(), 1);
}

// An error in a description file names the file.
TEST_F(FrameworkApiTest, errors_in_files_name_the_file) {
  auto tmp_dir = redex::make_tmp_dir("framework_api_test_%%%%%%%%");
  const auto file = tmp_dir.path + "/api.txt";
  {
    std::ofstream out(file);
    out << "Ljava/lang/Object; 1 Ljava/lang/Object; 0 0 0\n"
        << "garbage\n";
  }
  try {
    api::AndroidSDK sdk(file);
    ADD_FAILURE() << "The description loaded";
  } catch (const RedexException& e) {
    EXPECT_NE(std::string(e.what()).find(file + ":2"), std::string::npos)
        << e.what();
  }
  EXPECT_THROW(api::AndroidSDK(tmp_dir.path + "/missing.txt"), RedexException);
}
