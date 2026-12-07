/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once
#include <stdint.h>

namespace facebook {

//
// About global class indices
//
// The functions below write and read the descriptor "L<c>/<digits>;", where
// <digits> is a base-62 encoding of a "global class index" and <c> is the
// renamed package letter of the build: one letter in 'S'..'Z', the same for
// every renamed class of that build. A renamer may put a package prefix in
// front of the package letter ("Lcom/sdk/X/0Ab;"); such a name is not this
// descriptor, and the decoders reject it.
//
// The one-letter package marks a class as renamed by Redex; the Android
// platform defines no class in such a package. A reader that does not
// know the build's letter has to accept the whole range 'S'..'Z', so a class
// that keeps its own name must not live in such a package. The codec only
// checks the shape of a descriptor; it cannot tell a renamed class from another
// class in such a package.
//
// Use encodeGlobalClassIndex with a package letter, which writes one to
// renamed_class_index_digits_max digits, and decodeRenamedClassIndex, which
// accepts exactly those. The legacy encodeGlobalClassIndex without a letter
// writes 'X' with up to global_class_index_digits_max digits, and the legacy
// decodeGlobalClassIndex accepts 'X' with any number of digits. These two must
// keep that behavior, writing and accepting only 'X', while any Redex flavor
// (unstable, staging, stable) still calls them; encodeGlobalClassIndex with a
// package letter and decodeRenamedClassIndex replace them.
//
class Locator {
 public:
  // Number of bits in the locator we reserve for store number
  constexpr static const uint32_t strnr_bits = 16;

  // Number of bits in the locator we reserve for dex number
  constexpr static const uint32_t dexnr_bits = 6;

  // The obsolete name-based locator string format contained a special magic
  // locator.
  constexpr static const uint32_t magic_strnr = 27277;
  constexpr static const uint32_t magic_dexnr = 0;
  constexpr static const uint32_t magic_clsnr = 77227;

 private:
  // Number of bits (lower bound) available for a class number
  constexpr static const uint32_t clsnr_bits = 20;

  // Size (in bits) of a locator
  constexpr static const uint64_t bits = strnr_bits + dexnr_bits + clsnr_bits;

  constexpr static const uint64_t dexmask = (1LL << dexnr_bits) - 1;
  constexpr static const uint64_t clsmask =
      ((1LL << (dexnr_bits + clsnr_bits)) - 1) & ~dexmask;
  constexpr static const uint64_t strmask =
      ((1LL << (strnr_bits + clsnr_bits + dexnr_bits)) - 1) &
      ~(dexmask | clsmask);

  constexpr static const unsigned base = 94;
  constexpr static const unsigned bias = '!'; // 33

  // Decodes "L<c>/<digits>;", after leading '['s, for first_letter <= c <=
  // last_letter and at most max_digits digits.
  static inline uint32_t decodeClassIndex(
      const char* descriptor,
      char first_letter,
      char last_letter,
      size_t max_digits) noexcept;

  static void encodeClassIndex(
      uint32_t globalClassIndex,
      size_t digits,
      char package_letter,
      char buf[]) noexcept;

 public:
  const uint32_t strnr;
  const uint32_t dexnr; // 0 == special
  const uint32_t clsnr;

  static Locator make(uint32_t str, uint32_t dex, uint32_t cls);

  // Maximum length (including NUL) of a locator string.
  // Estimating six bits per byte is conservative enough.
  constexpr static const uint32_t encoded_max = (bits + 5) / 6 + 1;

  uint32_t encode(char buf[encoded_max]) noexcept;

  static inline Locator decodeBackward(const char* endpos) noexcept;

  // We use a base-62 encoding for global class indices.
  constexpr static const uint32_t global_class_index_digits_base = 62;
  // The legacy 'X' encoder writes at most this many digits ("LX/000000;"),
  // and buffers are sized for it. A class loader that picks dexes by
  // recognizing renamed names must accept this many digits, so raising it
  // needs a matching loader change.
  constexpr static const uint32_t global_class_index_digits_max = 6;
  constexpr static const uint32_t encoded_global_class_index_max =
      3 + global_class_index_digits_max + 1 + 1;

  // Names that encodeGlobalClassIndex with a package letter writes, and that
  // decodeRenamedClassIndex accepts, have one to five digits, so every index
  // they encode fits in 32 bits and differs from invalid_global_class_index.
  constexpr static const uint32_t renamed_class_index_digits_max = 5;

  constexpr static const char renamed_package_letter_first = 'S';
  constexpr static const char renamed_package_letter_last = 'Z';
  constexpr static bool isRenamedPackageLetter(char c) noexcept {
    return c >= renamed_package_letter_first &&
        c <= renamed_package_letter_last;
  }

  // Writes "L<package_letter>/<digits>;", NUL-terminated, to `buf` with
  // exactly `digits` base-62 digits, most significant first, zero-padded: index
  // 657 with 3 digits and letter 'W' gives "LW/0Ab;". The caller must pass
  // isRenamedPackageLetter(package_letter), 0 < digits <=
  // renamed_class_index_digits_max, and an index that fits; the encoder does
  // not check these in release builds.
  static void encodeGlobalClassIndex(
      uint32_t globalClassIndex,
      size_t digits,
      char package_letter,
      char buf[encoded_global_class_index_max]) noexcept;
  // Same, with the package letter 'X' and up to global_class_index_digits_max
  // digits.
  static void encodeGlobalClassIndex(
      uint32_t globalClassIndex,
      size_t digits,
      char buf[encoded_global_class_index_max]) noexcept;

  constexpr static const uint32_t invalid_global_class_index = 0xFFFFFFFF;
  // Returns the global class index of "L<c>/<digits>;" for any c with
  // isRenamedPackageLetter(c) and one to renamed_class_index_digits_max
  // digits, after stripping leading '['s; invalid_global_class_index for any
  // other descriptor, including other letters ("LJ/N;"), more digits
  // ("LW/000000;"), a package prefix ("Lcom/X/0Ab;") and trailing characters.
  static inline uint32_t decodeRenamedClassIndex(
      const char* descriptor) noexcept;
  // Same, but accepts only the package letter 'X', with any number of digits.
  static inline uint32_t decodeGlobalClassIndex(
      const char* descriptor) noexcept;

  Locator(uint32_t str, uint32_t dex, uint32_t cls)
      : strnr(str), dexnr(dex), clsnr(cls) {}
};

Locator Locator::decodeBackward(const char* endpos) noexcept {
  // N.B. Because we _encode_ little-endian, when we _decode_
  // backward, we decode big-endian.

  uint64_t value = 0;
  const uint8_t* pos = (uint8_t*)(endpos - 1);
  while (*pos >= bias) {
    value = value * base + (*pos-- - bias);
  }

  uint32_t dex = (value & dexmask);
  uint32_t cls = (value & clsmask) >> dexnr_bits;
  uint32_t str = (value & strmask) >> (clsnr_bits + dexnr_bits);
  return Locator(str, dex, cls);
}

uint32_t Locator::decodeRenamedClassIndex(const char* descriptor) noexcept {
  return decodeClassIndex(
      descriptor,
      renamed_package_letter_first,
      renamed_package_letter_last,
      renamed_class_index_digits_max);
}

uint32_t Locator::decodeGlobalClassIndex(const char* descriptor) noexcept {
  return decodeClassIndex(descriptor, 'X', 'X', SIZE_MAX);
}

uint32_t Locator::decodeClassIndex(
    const char* descriptor,
    char first_letter,
    char last_letter,
    size_t max_digits) noexcept {
  // strip away array
  while (*descriptor == '[')
    ++descriptor;

  // remaining descriptor would have form "L<c>/nnnnnn;"
  if (descriptor[0] != 'L' || descriptor[1] < first_letter ||
      descriptor[1] > last_letter || descriptor[2] != '/') {
    return invalid_global_class_index;
  }
  descriptor += 3;

  uint64_t value = 0;
  size_t digits = 0;
  char c = *(descriptor++);
  while (true) {
    if (++digits > max_digits) {
      return invalid_global_class_index;
    }
    if (c >= '0' && c <= '9') {
      value += c - '0';
    } else if (c >= 'A' && c <= 'Z') {
      value += c - 'A' + 10;
    } else if (c >= 'a' && c <= 'z') {
      value += c - 'a' + 10 + 26;
    } else {
      return invalid_global_class_index;
    }

    c = *(descriptor++);
    if (c == ';') {
      return *descriptor == '\0' ? value : invalid_global_class_index;
    }
    value *= 62;
  }
}

} // namespace facebook
