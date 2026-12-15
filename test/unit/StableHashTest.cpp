/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StableHash.h"

#include <array>
#include <cstdint>
#include <optional>
#include <string>

#include <gtest/gtest.h>

using namespace stable_hash;

namespace {

// The published FNV-1a test vectors
// (http://www.isthe.com/chongo/tech/comp/fnv/).
TEST(StableHashTest, Fnv1aPublishedVectors) {
  EXPECT_EQ(fnv1a64(""), 0xcbf29ce484222325ULL);
  EXPECT_EQ(fnv1a64("a"), 0xaf63dc4c8601ec8cULL);
  EXPECT_EQ(fnv1a64("foobar"), 0x85944171f73967e8ULL);
  EXPECT_EQ(fnv1a32(""), 0x811c9dc5U);
  EXPECT_EQ(fnv1a32("a"), 0xe40c292cU);
  EXPECT_EQ(fnv1a32("foobar"), 0xbf9cf968U);
  static_assert(fnv1a64("foobar") == 0x85944171f73967e8ULL);
  static_assert(fnv1a32("foobar") == 0xbf9cf968U);
}

TEST(StableHashTest, FedBytesConcatenate) {
  EXPECT_EQ(Fnv1a64().add("foo").add("bar").digest(), fnv1a64("foobar"));
  EXPECT_EQ(Fnv1a64().add_byte('f').add("oobar").digest(), fnv1a64("foobar"));
  const std::array<unsigned char, 6> bytes = {'f', 'o', 'o', 'b', 'a', 'r'};
  EXPECT_EQ(Fnv1a64().add(bytes).digest(), fnv1a64("foobar"));
}

// Non-ASCII chars are fed as unsigned bytes, never sign-extended.
TEST(StableHashTest, CharsAreUnsignedBytes) {
  EXPECT_EQ(fnv1a64("\xff"), Fnv1a64().add_byte(0xff).digest());
  EXPECT_EQ(fnv1a32("\x80"), Fnv1a32().add_byte(0x80).digest());
}

// An integer is its bytes, least significant first, on every host.
TEST(StableHashTest, IntegersAreLittleEndian) {
  EXPECT_EQ(Fnv1a64().add_le32(0x01020304).digest(),
            Fnv1a64().add("\x04\x03\x02\x01").digest());
  EXPECT_EQ(Fnv1a64().add_le16(0x6f66).digest(), Fnv1a64().add("fo").digest());
  EXPECT_EQ(Fnv1a64().add_le64(0x7261626f6f66).digest(),
            Fnv1a64().add(std::string("foobar\0\0", 8)).digest());
  EXPECT_EQ(Fnv1a64().add_le64(0x0102030405060708).digest(),
            Fnv1a64().add("\x08\x07\x06\x05\x04\x03\x02\x01").digest());
  // The width comes from the name, not the argument's type.
  EXPECT_EQ(Fnv1a64().add_le64(uint32_t{1}).digest(),
            Fnv1a64().add(std::string("\1\0\0\0\0\0\0\0", 8)).digest());
}

// The first output of SplitMix64 seeded with 0 (Vigna's reference code).
TEST(StableHashTest, SplitMix64Finalizer) {
  EXPECT_EQ(splitmix64_mix(0x9e3779b97f4a7c15ULL), 0xe220a8397b1dcdafULL);
  EXPECT_EQ(splitmix64_mix(0), 0);
}

// Keep the worked example in StableHash.h reproducible.
TEST(StableHashTest, ContractExample) {
  Fnv1a64 h;
  h.add("sup:Lambda").add_byte(0).add_le32(2);
  EXPECT_EQ(h.digest(), 0x30fcf0b8984188eaULL);
}

TEST(StableHashTest, Base32Widths) {
  static_assert(base32_width(32) == 7);
  static_assert(base32_width(64) == 13);
  static_assert(base32_width(256) == 52);
  static_assert(base32_width(512) == 103);
  EXPECT_EQ(to_base32<64>(0).size(), 13);
  EXPECT_EQ(to_base32<32>(0).size(), 7);
  EXPECT_EQ(to_base32<1>(1), "b");
  EXPECT_EQ(to_base32<5>(31), "7");
}

// RFC 4648 section 10 vectors, lowercased, for inputs of whole 5-byte groups,
// which need no padding: BASE32("fooba") = "MZXW6YTB".
TEST(StableHashTest, Base32Rfc4648Vectors) {
  EXPECT_EQ(to_base32<40>(0x666f6f6261ULL), "mzxw6ytb");
  std::string out;
  append_base32<80>(out, FixedBits<80>{0x666f, 0x6f6261666f6f6261ULL});
  EXPECT_EQ(out, "mzxw6ytbmzxw6ytb");
}

// Leading zero bits fill the first character; the number reads most
// significant bit first.
TEST(StableHashTest, Base32IsMostSignificantBitFirst) {
  EXPECT_EQ(to_base32<64>(0), "aaaaaaaaaaaaa");
  EXPECT_EQ(to_base32<64>(1), "aaaaaaaaaaaab");
  EXPECT_EQ(to_base32<64>(UINT64_MAX), "p777777777777");
  EXPECT_EQ(to_base32<64>(0xcbf29ce484222325ULL), "mx4u44scceizf");
  EXPECT_EQ(to_base32<32>(UINT32_MAX), "d777777");
  EXPECT_EQ(to_base32<32>(0xbf9cf968U), "c7zz6li");
  // Bits above kBits are not part of the number.
  EXPECT_EQ(to_base32<32>(0xffffffff00000000ULL), "aaaaaaa");
}

TEST(StableHashTest, Base32Appends) {
  std::string out = "key#";
  append_base32<64>(out, 0);
  append_base32<5>(out, 31);
  EXPECT_EQ(out, "key#aaaaaaaaaaaaa7");
}

// A 256-bit number whose bytes are 00 01 02 ... 1f, most significant first.
TEST(StableHashTest, Base32WideNumber) {
  const FixedBits<256> number = {0x0001020304050607ULL, 0x08090a0b0c0d0e0fULL,
                                 0x1011121314151617ULL, 0x18191a1b1c1d1e1fULL};
  std::string out;
  append_base32<256>(out, number);
  EXPECT_EQ(out, "aaabaibqibiga4eascqlbqgq4dyqcejbgfavcylrqgi2dmob2hq7");
  EXPECT_EQ(parse_base32<256>(out), number);
}

TEST(StableHashTest, Base32RoundTrip) {
  for (const uint64_t value :
       {uint64_t{0}, uint64_t{1}, uint64_t{0x8000000000000000ULL}, UINT64_MAX,
        fnv1a64("foobar")}) {
    const auto text = to_base32<64>(value);
    EXPECT_EQ(parse_base32<64>(text), FixedBits<64>{value}) << text;
  }
  for (const uint32_t value : {uint32_t{0}, UINT32_MAX, fnv1a32("foobar")}) {
    const auto text = to_base32<32>(value);
    EXPECT_EQ(parse_base32<32>(text), FixedBits<32>{value}) << text;
  }
  FixedBits<512> wide{};
  for (size_t i = 0; i < wide.size(); ++i) {
    wide[i] = Fnv1a64().add_le64(i).digest();
  }
  std::string out;
  append_base32<512>(out, wide);
  EXPECT_EQ(out.size(), 103);
  EXPECT_EQ(parse_base32<512>(out), wide);
}

// At one width, each number has exactly one text.
TEST(StableHashTest, Base32ParseRejectsOtherTexts) {
  EXPECT_EQ(parse_base32<32>("d77777"), std::nullopt);
  EXPECT_EQ(parse_base32<32>("d7777777"), std::nullopt);
  EXPECT_EQ(parse_base32<32>("D777777"), std::nullopt);
  EXPECT_EQ(parse_base32<32>("d77777="), std::nullopt);
  EXPECT_EQ(parse_base32<32>("d777771"), std::nullopt);
  EXPECT_EQ(parse_base32<32>("d777778"), std::nullopt);
  // The first character's three leading bits are zero for 32 bits.
  EXPECT_EQ(parse_base32<32>("e777777"), std::nullopt);
  EXPECT_EQ(parse_base32<64>("q777777777777"), std::nullopt);
  // For 256 bits, the first character's four leading bits are zero.
  EXPECT_EQ(parse_base32<256>("c" + std::string(51, 'a')), std::nullopt);
  EXPECT_EQ(parse_base32<256>("b" + std::string(51, 'a')),
            (FixedBits<256>{uint64_t{1} << 63, 0, 0, 0}));
  EXPECT_EQ(parse_base32<32>(""), std::nullopt);
  EXPECT_EQ(parse_base32<32>("\xff\xff\xff\xff\xff\xff\xff"), std::nullopt);
  EXPECT_EQ(parse_base32<32>("d777777"), FixedBits<32>{UINT32_MAX});
}

} // namespace
