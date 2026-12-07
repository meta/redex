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
