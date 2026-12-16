/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "DexClass.h"
#include "DexEncoding.h"
#include "RedexTest.h"

class Mutf8CompareTest : public RedexTest {};

TEST_F(Mutf8CompareTest, empty) {
  const auto* s1 = DexString::make_string(";");
  const auto* s2 = DexString::make_string(";\300\200");
  EXPECT_TRUE(compare_dexstrings(s1, s2));
  EXPECT_FALSE(compare_dexstrings(s2, s1));
}

TEST_F(Mutf8CompareTest, mutf8_to_utf8) {
  EXPECT_EQ(mutf8_to_utf8("Lcom/x/Feed$1;"), "Lcom/x/Feed$1;");
  // U+00E9 and U+4E2D are spelled alike in both encodings.
  EXPECT_EQ(mutf8_to_utf8("\xc3\xa9\xe4\xb8\xad"), "\xc3\xa9\xe4\xb8\xad");
  // U+10400: a surrogate pair of 3-byte sequences becomes one 4-byte one.
  EXPECT_EQ(mutf8_to_utf8("L\xed\xa0\x81\xed\xb0\x80$1;"),
            "L\xf0\x90\x90\x80$1;");
  // U+0000 becomes a zero byte, and the text after it is kept.
  EXPECT_EQ(mutf8_to_utf8("a\xc0\x80"
                          "b"),
            std::string("a\0b", 3));
  EXPECT_THROW(mutf8_to_utf8("\xed\xa0\x81"), std::invalid_argument);
  EXPECT_THROW(mutf8_to_utf8("\xed\xa0\x81"
                             "a"),
               std::invalid_argument);
  EXPECT_THROW(mutf8_to_utf8("\xed\xb0\x80"), std::invalid_argument);
}

TEST_F(Mutf8CompareTest, mutf8_to_utf8ReplacesLoneSurrogates) {
  const auto replace = [](const std::string& mutf8) {
    return mutf8_to_utf8(mutf8, LoneSurrogate::Replace);
  };
  // A pair is still joined.
  EXPECT_EQ(replace("\xed\xa0\x81\xed\xb0\x80"), "\xf0\x90\x90\x80");
  // A lone high half at the end, and a lone low half, each become U+FFFD.
  EXPECT_EQ(replace("a\xed\xa0\x81"), "a\xef\xbf\xbd");
  EXPECT_EQ(replace("\xed\xb0\x80"
                    "b"),
            "\xef\xbf\xbd"
            "b");
  // A high half followed by a character that does not complete the pair: the
  // character is kept, after the U+FFFD.
  EXPECT_EQ(replace("\xed\xa0\x81"
                    "a"),
            "\xef\xbf\xbd"
            "a");
  // Two high halves: each is lone.
  EXPECT_EQ(replace("\xed\xa0\x81\xed\xa0\x81"), "\xef\xbf\xbd\xef\xbf\xbd");
}
