/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexEncoding.h"

#include <sstream>
#include <stdexcept>

namespace dex_encoding {
namespace details {

void throw_invalid(const char* msg, uint32_t size) {
  std::ostringstream exception_message;
  exception_message << msg << size;
  throw std::invalid_argument(exception_message.str());
}

void throw_invalid(const char* msg) { throw std::invalid_argument(msg); }

} // namespace details
} // namespace dex_encoding

namespace {

void append_utf8(std::string& out, char32_t cp) {
  if (cp < 0x80) {
    out.push_back(static_cast<char>(cp));
  } else if (cp < 0x800) {
    out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
  } else if (cp < 0x10000) {
    out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
  } else {
    out.push_back(static_cast<char>(0xF0 | (cp >> 18)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
  }
}

bool is_high_surrogate(char32_t unit) {
  return unit >= 0xD800 && unit <= 0xDBFF;
}

bool is_low_surrogate(char32_t unit) {
  return unit >= 0xDC00 && unit <= 0xDFFF;
}

} // namespace

std::string mutf8_to_utf8(const std::string& mutf8, LoneSurrogate lone) {
  std::string out;
  out.reserve(mutf8.size());
  // `mutf8_next_code_point` returns UTF-16 code units; modified UTF-8 has no
  // zero byte, so the string's terminator ends it.
  const char* ptr = mutf8.c_str();
  while (*ptr != '\0') {
    char32_t unit = mutf8_next_code_point(ptr);
    if (is_high_surrogate(unit) && *ptr != '\0') {
      // Peek at the next code unit, and advance `ptr` only for a valid pair, so
      // with `Replace` a unit that does not complete the pair is converted on
      // the next iteration.
      const char* next = ptr;
      const char32_t low = mutf8_next_code_point(next);
      if (is_low_surrogate(low)) {
        unit = 0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00);
        ptr = next;
      }
    }
    if (is_high_surrogate(unit) || is_low_surrogate(unit)) {
      if (lone == LoneSurrogate::Throw) {
        dex_encoding::details::throw_invalid(is_high_surrogate(unit)
                                                 ? "Unpaired high surrogate"
                                                 : "Unpaired low surrogate");
      }
      unit = 0xFFFD;
    }
    append_utf8(out, unit);
  }
  return out;
}
