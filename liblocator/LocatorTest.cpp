/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <string>

#include "locator.h"

using facebook::Locator;

namespace {

std::string encode(uint32_t index, size_t digits, char package_letter) {
  char buf[Locator::encoded_global_class_index_max];
  Locator::encodeGlobalClassIndex(index, digits, package_letter, buf);
  return buf;
}

std::string encode_x(uint32_t index, size_t digits) {
  char buf[Locator::encoded_global_class_index_max];
  Locator::encodeGlobalClassIndex(index, digits, buf);
  return buf;
}

} // namespace

TEST(LocatorTest, EncodeGlobalWritesZeroPaddedDigits) {
  EXPECT_EQ(encode_x(0, 1), "LX/0;");
  EXPECT_EQ(encode_x(657, 3), "LX/0Ab;");
  EXPECT_EQ(encode_x(61, 6), "LX/00000z;");
  EXPECT_EQ(encode_x(62 * 62 * 62 - 1, 3), "LX/zzz;");
}

TEST(LocatorTest, DecodeGlobalRoundTrips) {
  for (size_t digits = 1; digits <= Locator::global_class_index_digits_max;
       ++digits) {
    for (uint32_t index : {0u, 1u, 37u, 61u}) {
      auto descriptor = encode_x(index, digits);
      EXPECT_EQ(Locator::decodeGlobalClassIndex(descriptor.c_str()), index)
          << descriptor;
    }
  }
}

TEST(LocatorTest, DecodeGlobalStripsArrays) {
  EXPECT_EQ(Locator::decodeGlobalClassIndex("[[LX/0Ab;"), 657u);
}

TEST(LocatorTest, DecodeGlobalAcceptsAnyNumberOfDigits) {
  EXPECT_EQ(Locator::decodeGlobalClassIndex("LX/000000z;"), 61u);
}

TEST(LocatorTest, DecodeGlobalRejectsOtherShapes) {
  for (const char* descriptor :
       {"LJ/0Ab;",
        "Lx/0Ab;",
        "Lcom/X/0Ab;",
        "LX/0Ab;x",
        "LX/0Ab",
        "LX/;",
        "LX/0-b;",
        "LXX/0Ab;",
        "X/0Ab;",
        ""}) {
    EXPECT_EQ(
        Locator::decodeGlobalClassIndex(descriptor),
        Locator::invalid_global_class_index)
        << descriptor;
  }
}

TEST(LocatorTest, RenamedPackageLetters) {
  for (char c = 'A'; c <= 'Z'; ++c) {
    EXPECT_EQ(Locator::isRenamedPackageLetter(c), c >= 'S') << c;
  }
  EXPECT_FALSE(Locator::isRenamedPackageLetter('x'));
  EXPECT_FALSE(Locator::isRenamedPackageLetter('['));
}

TEST(LocatorTest, EncodeWritesTheLetter) {
  EXPECT_EQ(encode(657, 3, 'W'), "LW/0Ab;");
  EXPECT_EQ(encode(0, 1, 'S'), "LS/0;");
  EXPECT_EQ(encode(61, 2, 'Z'), "LZ/0z;");
  EXPECT_EQ(encode(62u * 62u * 62u * 62u * 62u - 1, 5, 'Z'), "LZ/zzzzz;");
}

TEST(LocatorTest, EncodeWithoutLetterWritesX) {
  for (uint32_t index : {0u, 1u, 61u, 62u, 657u, 62u * 62u * 62u - 1}) {
    EXPECT_EQ(encode_x(index, 3), encode(index, 3, 'X'));
  }
}

TEST(LocatorTest, DecodeRenamedRoundTripsEveryLetter) {
  for (char c = Locator::renamed_package_letter_first;
       c <= Locator::renamed_package_letter_last;
       ++c) {
    for (size_t digits = 1; digits <= Locator::renamed_class_index_digits_max;
         ++digits) {
      for (uint32_t index : {0u, 1u, 37u, 61u}) {
        auto descriptor = encode(index, digits, c);
        EXPECT_EQ(Locator::decodeRenamedClassIndex(descriptor.c_str()), index)
            << descriptor;
      }
    }
    auto descriptor = encode(62u * 62u * 62u * 62u * 62u - 1, 5, c);
    EXPECT_EQ(
        Locator::decodeRenamedClassIndex(descriptor.c_str()),
        62u * 62u * 62u * 62u * 62u - 1)
        << descriptor;
  }
}

TEST(LocatorTest, DecodeRenamedStripsArrays) {
  EXPECT_EQ(Locator::decodeRenamedClassIndex("[[LT/0Ab;"), 657u);
}

TEST(LocatorTest, DecodeRenamedRejectsOtherLetters) {
  for (const char* descriptor :
       {"LJ/0Ab;",
        "LA/0Ab;",
        "LP/0Ab;",
        "LR/0Ab;",
        "Lx/0Ab;",
        "Lt/0Ab;",
        "L[/0Ab;"}) {
    EXPECT_EQ(
        Locator::decodeRenamedClassIndex(descriptor),
        Locator::invalid_global_class_index)
        << descriptor;
  }
}

TEST(LocatorTest, DecodeRenamedRejectsOtherShapes) {
  for (const char* descriptor :
       {"Lcom/X/0Ab;",
        "LT/0Ab;x",
        "LT/0Ab",
        "LT/;",
        "LT/0-b;",
        "LTT/0Ab;",
        "T/0Ab;",
        ""}) {
    EXPECT_EQ(
        Locator::decodeRenamedClassIndex(descriptor),
        Locator::invalid_global_class_index)
        << descriptor;
  }
}

TEST(LocatorTest, DecodeRenamedRejectsMoreThanFiveDigits) {
  for (const char* descriptor :
       {"LW/000000;", "LW/4gfFC4;", "LT/0000001;", "LX/00000z;"}) {
    EXPECT_EQ(
        Locator::decodeRenamedClassIndex(descriptor),
        Locator::invalid_global_class_index)
        << descriptor;
  }
}

TEST(LocatorTest, DecodeGlobalAcceptsOnlyX) {
  EXPECT_EQ(
      Locator::decodeGlobalClassIndex("LT/0Ab;"),
      Locator::invalid_global_class_index);
  EXPECT_EQ(Locator::decodeGlobalClassIndex("LX/00000z;"), 61u);
}
