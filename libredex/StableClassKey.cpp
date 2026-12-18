/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StableClassKey.h"

#include <algorithm>

#include "StableHash.h"

namespace stable_class_key {

static_assert(BODY_WIDTH == stable_hash::base32_width(64));
static_assert(SITE_WIDTH == stable_hash::base32_width(32));
static_assert(HOST_WIDTH == stable_hash::base32_width(64));
static_assert(SKETCH_WIDTH ==
              stable_hash::base32_width(SKETCH_SLOTS * SKETCH_SLOT_BITS));

namespace {

bool is_digit(char c) { return c >= '0' && c <= '9'; }

bool is_ordinal_segment(std::string_view seg) {
  if (seg.empty()) {
    return false;
  }
  if (is_digit(seg.front())) {
    return true;
  }
  return is_digit(seg.back()) &&
         (seg.find("ExternalSynthetic") != std::string_view::npos ||
          seg.find("InternalSynthetic") != std::string_view::npos);
}

// `name` without its trailing digits, or nullopt when it has none.
std::optional<std::string_view> without_trailing_digits(std::string_view name) {
  size_t end = name.size();
  while (end > 0 && is_digit(name[end - 1])) {
    --end;
  }
  if (end == name.size()) {
    return std::nullopt;
  }
  return name.substr(0, end);
}

bool is_lambda_body_head(std::string_view head) {
  return head.size() >= 8 && head.starts_with("lambda$") && head.ends_with('$');
}

// `lambda$f$N`, `...$lambda$N`, `...$lambda-N` or `access$N`: the name up to
// the ordinal.
std::optional<std::string_view> numbered_member_head(std::string_view name) {
  auto head = without_trailing_digits(name);
  if (!head) {
    return std::nullopt;
  }
  if (is_lambda_body_head(*head) || head->ends_with("$lambda$") ||
      head->ends_with("$lambda-") || *head == "access$") {
    return head;
  }
  return std::nullopt;
}

// Strips a trailing `$<owner>` (with `/` spelled `-`) when what is left is
// still a numbered member. D8 appends the internal name of the member's class
// to a lambda body it makes accessible (`lambda$bind$0$com-x-Feed$Inner`);
// kotlinc appends a multifile part's simple name
// (`NavDisplay$lambda$22$NavDisplayKt__NavDisplayKt`). In the class `Feed$1`,
// `lambda$Feed$1` is the first lambda of the method `Feed`, so its `$Feed$1` is
// not stripped.
std::string_view without_owner_suffix(std::string_view name,
                                      std::string_view owner) {
  if (owner.empty() || name.size() <= owner.size() + 1) {
    return name;
  }
  auto suffix = name.substr(name.size() - owner.size());
  if (name[name.size() - owner.size() - 1] != '$') {
    return name;
  }
  for (size_t i = 0; i < owner.size(); ++i) {
    char expected = owner[i] == '/' ? '-' : owner[i];
    if (suffix[i] != expected) {
      return name;
    }
  }
  auto stripped = name.substr(0, name.size() - owner.size() - 1);
  return numbered_member_head(stripped) ? stripped : name;
}

constexpr std::string_view R8_LAMBDA = "$r8$lambda$";

// Single-`$` suffixes that kotlinc and javac write for other reasons than a
// module name.
constexpr std::array<std::string_view, 7> MODULE_NAME_EXCLUSIONS = {
    "default", "annotations", "delegate", "p", "cp", "impl", "jd"};

// kotlinc appends these suffixes to the member's JVM name. `$default` marks a
// default-argument wrapper; `$annotations` carries a property's annotations.
constexpr std::array<std::string_view, 2> KOTLIN_MEMBER_HELPERS = {
    "$default", "$annotations"};

} // namespace

std::optional<std::string_view> ordinal_prefix(std::string_view descriptor) {
  if (descriptor.size() < 3 || descriptor.front() != 'L' ||
      descriptor.back() != ';') {
    return std::nullopt;
  }
  auto name = descriptor.substr(1, descriptor.size() - 2);
  // A stable name's suffix is not part of the class name.
  name = name.substr(0, name.find(SEPARATOR));
  auto slash = name.rfind('/');
  size_t simple = slash == std::string_view::npos ? 0 : slash + 1;
  // The first segment of the simple name starts at `simple`, even when it
  // starts with `$`.
  auto pos = name.find('$', simple + 1);
  while (pos != std::string_view::npos) {
    auto next = name.find('$', pos + 1);
    auto seg = name.substr(pos + 1, next == std::string_view::npos
                                        ? std::string_view::npos
                                        : next - pos - 1);
    if (is_ordinal_segment(seg)) {
      return name.substr(0, pos);
    }
    pos = next;
  }
  return std::nullopt;
}

std::string normalize_member_name(std::string_view name,
                                  std::string_view owner,
                                  const MethodKindOf& kind_of) {
  if (auto head = numbered_member_head(without_owner_suffix(name, owner))) {
    return std::string(*head) + "#";
  }
  if (name.starts_with(R8_LAMBDA)) {
    return std::string(R8_LAMBDA) + "#";
  }
  // A helper of an `internal` member keeps the member's module suffix before
  // its own (`draw$ui_graphics$default`), so the member's kind, not the
  // helper's, decides whether that suffix is replaced.
  auto base = name;
  std::string_view tail;
  for (auto helper : KOTLIN_MEMBER_HELPERS) {
    if (name.size() > helper.size() && name.ends_with(helper)) {
      base = name.substr(0, name.size() - helper.size());
      tail = helper;
      break;
    }
  }
  auto dollar = base.find('$');
  if (dollar != std::string_view::npos && dollar > 0 &&
      std::count(base.begin(), base.end(), '$') == 1 &&
      !base.starts_with("access$") && !base.starts_with("lambda$") && kind_of &&
      kind_of(base) == MethodKind::INSTANCE) {
    auto module = base.substr(dollar + 1);
    if (!module.empty() &&
        !std::all_of(module.begin(), module.end(), is_digit) &&
        std::find(MODULE_NAME_EXCLUSIONS.begin(), MODULE_NAME_EXCLUSIONS.end(),
                  module) == MODULE_NAME_EXCLUSIONS.end()) {
      return std::string(base.substr(0, dollar)) + "$MOD" + std::string(tail);
    }
  }
  return std::string(name);
}

std::string StableName::str() const {
  std::string out;
  out.reserve(prefix.size() + 1 + SUFFIX_WIDTH);
  out.append(prefix);
  out.push_back(SEPARATOR);
  stable_hash::append_base32<64>(out, body);
  out.push_back(static_cast<char>(kind));
  stable_hash::append_base32<32>(out, site);
  stable_hash::append_base32<64>(out, host);
  stable_hash::FixedBits<SKETCH_SLOTS * SKETCH_SLOT_BITS> bits{};
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    // Slot 0 is the most significant byte.
    size_t word = j / 8;
    size_t shift = 8 * (7 - j % 8);
    bits[word] |= static_cast<uint64_t>(sketch[j]) << shift;
  }
  stable_hash::append_base32<SKETCH_SLOTS * SKETCH_SLOT_BITS>(out, bits);
  return out;
}

std::string StableName::descriptor() const { return "L" + str() + ";"; }

namespace {

// Whether `prefix` can start the internal name of a class Redex holds:
// non-empty `/`-separated segments, none containing a character the JVM forbids
// in a name (`.`, `;`, `[`) or one at which Redex's ProGuard map reader ends a
// name (`(`, `)`, `:`, `,`, space, newline, NUL). Any other character can
// occur: a ProGuard map can spell `!` in a Kotlin class named `Feed!` with
// backticks. Non-ASCII bytes are accepted as they are.
bool is_class_name_prefix(std::string_view prefix) {
  constexpr std::string_view FORBIDDEN{".;[():, \n\0", 10};
  bool segment_start = true;
  for (char c : prefix) {
    if (c == '/') {
      if (segment_start) {
        return false;
      }
      segment_start = true;
      continue;
    }
    if (FORBIDDEN.find(c) != std::string_view::npos) {
      return false;
    }
    segment_start = false;
  }
  return !segment_start;
}

} // namespace

std::optional<StableName> StableName::parse_descriptor(std::string_view text) {
  if (text.size() < 2 || text.front() != 'L' || text.back() != ';') {
    return std::nullopt;
  }
  text = text.substr(1, text.size() - 2);
  auto sep = text.find(SEPARATOR);
  if (sep == std::string_view::npos ||
      !is_class_name_prefix(text.substr(0, sep)) ||
      text.size() - sep - 1 != SUFFIX_WIDTH) {
    return std::nullopt;
  }
  StableName name;
  name.prefix = std::string(text.substr(0, sep));
  auto rest = text.substr(sep + 1);
  auto body = stable_hash::parse_base32<64>(rest.substr(0, BODY_WIDTH));
  rest.remove_prefix(BODY_WIDTH);
  char kind = rest.front();
  rest.remove_prefix(KIND_WIDTH);
  auto site = stable_hash::parse_base32<32>(rest.substr(0, SITE_WIDTH));
  rest.remove_prefix(SITE_WIDTH);
  auto host = stable_hash::parse_base32<64>(rest.substr(0, HOST_WIDTH));
  rest.remove_prefix(HOST_WIDTH);
  auto sketch =
      stable_hash::parse_base32<SKETCH_SLOTS * SKETCH_SLOT_BITS>(rest);
  if (!body || !site || !host || !sketch) {
    return std::nullopt;
  }
  switch (kind) {
  case 'd':
  case 'k':
  case 'a':
  case 'o':
    name.kind = static_cast<Kind>(kind);
    break;
  default:
    return std::nullopt;
  }
  name.body = (*body)[0];
  name.site = static_cast<uint32_t>((*site)[0]);
  name.host = (*host)[0];
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    name.sketch[j] =
        static_cast<uint8_t>((*sketch)[j / 8] >> (8 * (7 - j % 8)));
  }
  return name;
}

double StableName::similarity(const StableName& other) const {
  size_t equal = 0;
  for (size_t j = 0; j < SKETCH_SLOTS; ++j) {
    equal += sketch[j] == other.sketch[j] ? 1 : 0;
  }
  return static_cast<double>(equal) / SKETCH_SLOTS;
}

} // namespace stable_class_key
