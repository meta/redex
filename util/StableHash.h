/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>

/*
 * Stable hashes and their text form, for values that must come out the same
 * wherever and whenever they are computed: values one build writes to a file
 * and another build or tool reads, or a seed derived from a string a person
 * passes in.
 *
 * A stable hash depends only on the bytes fed to it, in order. It is the same
 * on every host (either byte order, 32 or 64 bits), compiler, standard library,
 * build mode and run. std::hash promises none of this, since its values are
 * implementation-defined: never use it, or a hash of a pointer or of an
 * object's memory, for such a value.
 *
 * Byte-feeding contract: the caller chooses the bytes that describe its value
 * and feeds them explicitly; a hasher never reads an object's in-memory
 * representation.
 *  - `add(std::string_view)` feeds each char as one unsigned byte: the string's
 *    own bytes, without a length or a terminator.
 *  - `add(std::span<const unsigned char>)` feeds the bytes as they are.
 *  - `add_byte(b)` feeds one byte, such as a separator between fields.
 *  - `add_le16(v)`, `add_le32(v)` and `add_le64(v)` feed an integer as 2, 4
 *    or 8 bytes, least significant first, whatever the host's byte order. The
 *    width is in the name, never taken from the argument's type, whose size
 *    can differ between hosts (`size_t`, `unsigned long`).
 * Fed bytes concatenate: "ab" then "c" hashes like "a" then "bc". Separate
 * variable-length fields with a byte that cannot occur in them, or feed each
 * field's length first.
 *
 * Example, the digest of the string "sup:Lambda", a 0 byte and the 32-bit
 * index 2:
 *
 *   stable_hash::Fnv1a64 h;
 *   h.add("sup:Lambda").add_byte(0).add_le32(2);
 *   uint64_t digest = h.digest();
 *
 * Text form: `append_base32<kBits>` writes an unsigned number most significant
 * bit first. It uses the lowercase RFC 4648 alphabet (`a-z`, then `2-7`) and no
 * `=`. The width is `base32_width(kBits)`: 13 characters for 64 bits, 7 for 32
 * bits and 52 for 256 bits. Zero bits fill the first character when `kBits` is
 * not a multiple of 5. RFC 4648 pads a byte string at its end instead, so its
 * output, lowercased, matches when `kBits` is a multiple of 40. Fixed widths
 * let fields follow each other without separators and be read back by position.
 * The alphabet has one case, so no case-insensitive comparison treats two
 * different texts as equal. `parse_base32<kBits>` accepts exactly the texts
 * `append_base32<kBits>` produces, so at one width each number has exactly one
 * text.
 */

namespace stable_hash {

namespace detail {

/*
 * FNV-1a (Fowler-Noll-Vo) over the bytes fed to it: `UInt{kOffsetBasis}` for
 * no bytes, then for each byte `state = (state ^ byte) * kPrime` modulo
 * 2^width. `Fnv1a32` and `Fnv1a64` below give it the published offset basis
 * and prime of their width.
 */
template <typename UInt, UInt kOffsetBasis, UInt kPrime>
  requires(std::same_as<UInt, uint32_t> || std::same_as<UInt, uint64_t>)
class Fnv1a {
 public:
  constexpr Fnv1a& add_byte(uint8_t byte) {
    m_state = static_cast<UInt>((m_state ^ byte) * kPrime);
    return *this;
  }

  constexpr Fnv1a& add(std::span<const unsigned char> bytes) {
    for (const unsigned char byte : bytes) {
      add_byte(byte);
    }
    return *this;
  }

  constexpr Fnv1a& add(std::string_view bytes) {
    for (const char c : bytes) {
      add_byte(static_cast<unsigned char>(c));
    }
    return *this;
  }

  constexpr Fnv1a& add_le16(uint16_t value) { return add_le<2>(value); }
  constexpr Fnv1a& add_le32(uint32_t value) { return add_le<4>(value); }
  constexpr Fnv1a& add_le64(uint64_t value) { return add_le<8>(value); }

  [[nodiscard]] constexpr UInt digest() const { return m_state; }

 private:
  template <size_t kBytes>
  constexpr Fnv1a& add_le(uint64_t value) {
    for (size_t i = 0; i < kBytes; ++i) {
      add_byte(static_cast<uint8_t>(value >> (8 * i)));
    }
    return *this;
  }

  UInt m_state{kOffsetBasis};
};

} // namespace detail

using Fnv1a32 = detail::Fnv1a<uint32_t, 0x811c9dc5U, 0x01000193U>;
using Fnv1a64 =
    detail::Fnv1a<uint64_t, 0xcbf29ce484222325ULL, 0x100000001b3ULL>;

[[nodiscard]] constexpr uint32_t fnv1a32(std::string_view bytes) {
  return Fnv1a32().add(bytes).digest();
}

[[nodiscard]] constexpr uint64_t fnv1a64(std::string_view bytes) {
  return Fnv1a64().add(bytes).digest();
}

// SplitMix64's finalizer (Steele, Lea and Flood, 2014): a bijection on 64-bit
// values that spreads every input bit over the result. The generator returns
// `splitmix64_mix(state += 0x9e3779b97f4a7c15)`.
[[nodiscard]] constexpr uint64_t splitmix64_mix(uint64_t z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

inline constexpr std::string_view kBase32Alphabet =
    "abcdefghijklmnopqrstuvwxyz234567";

[[nodiscard]] constexpr size_t base32_width(size_t bits) {
  return (bits + 4) / 5;
}

/*
 * An unsigned number of `kBits` bits as 64-bit words, most significant word
 * first. Only the low `kBits` bits of the words' concatenation belong to the
 * number; higher bits of the first word are ignored.
 */
template <size_t kBits>
using FixedBits = std::array<uint64_t, (kBits + 63) / 64>;

namespace detail {

// Bit `i` of `number`, bit 0 being its least significant bit.
template <size_t kBits>
constexpr unsigned bit_of(const FixedBits<kBits>& number, size_t i) {
  if (i >= kBits) {
    return 0;
  }
  return (number[number.size() - 1 - i / 64] >> (i % 64)) & 1;
}

constexpr std::optional<unsigned> base32_digit(char c) {
  if (c >= 'a' && c <= 'z') {
    return static_cast<unsigned>(c - 'a');
  }
  if (c >= '2' && c <= '7') {
    return static_cast<unsigned>(c - '2' + 26);
  }
  return std::nullopt;
}

} // namespace detail

template <size_t kBits>
void append_base32(std::string& out, const FixedBits<kBits>& number) {
  static_assert(kBits > 0);
  constexpr size_t kWidth = base32_width(kBits);
  // Character `c`, counted from the end, holds bits [5c, 5c + 5).
  for (size_t c = kWidth; c-- > 0;) {
    unsigned digit = 0;
    for (size_t b = 5; b-- > 0;) {
      digit = (digit << 1) | detail::bit_of<kBits>(number, 5 * c + b);
    }
    out.push_back(kBase32Alphabet[digit]);
  }
}

// The low `kBits` bits of `value`.
template <size_t kBits>
  requires(kBits <= 64)
void append_base32(std::string& out, uint64_t value) {
  append_base32<kBits>(out, FixedBits<kBits>{value});
}

template <size_t kBits>
  requires(kBits <= 64)
[[nodiscard]] std::string to_base32(uint64_t value) {
  std::string out;
  out.reserve(base32_width(kBits));
  append_base32<kBits>(out, value);
  return out;
}

/*
 * Reads back a text `append_base32<kBits>` writes. Returns nullopt for a length
 * other than `base32_width(kBits)`, a character outside the alphabet (uppercase
 * included), or a nonzero bit above `kBits` in the first character.
 */
template <size_t kBits>
[[nodiscard]] constexpr std::optional<FixedBits<kBits>> parse_base32(
    std::string_view text) {
  static_assert(kBits > 0);
  constexpr size_t kWidth = base32_width(kBits);
  if (text.size() != kWidth) {
    return std::nullopt;
  }
  FixedBits<kBits> number{};
  for (size_t pos = 0; pos < kWidth; ++pos) {
    const auto digit = detail::base32_digit(text[pos]);
    if (!digit) {
      return std::nullopt;
    }
    const size_t low_bit = 5 * (kWidth - 1 - pos);
    for (size_t b = 0; b < 5; ++b) {
      if (((*digit >> b) & 1) == 0) {
        continue;
      }
      const size_t i = low_bit + b;
      if (i >= kBits) {
        return std::nullopt;
      }
      number[number.size() - 1 - i / 64] |= uint64_t{1} << (i % 64);
    }
  }
  return number;
}

} // namespace stable_hash
