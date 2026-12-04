/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "FrameworkApi.h"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <fstream>
#include <istream>
#include <sstream>
#include <string_view>
#include <vector>

#include "Debug.h"
#include "DeterministicContainers.h"

namespace api {

bool FrameworkAPI::has_method(const std::string& simple_deobfuscated_name,
                              DexProto* meth_proto,
                              DexAccessFlags meth_access_flags,
                              bool relax_access_flags_matching) const {
  for (const MRefInfo& mref_info : mrefs_info) {
    auto* mref = mref_info.mref;
    if (mref->get_proto() != meth_proto ||
        mref->get_name()->str() != simple_deobfuscated_name) {
      continue;
    }

    // We also need to check the access flags.
    // NOTE: We accept cases where the methods are not declared final.
    if (meth_access_flags == mref_info.access_flags ||
        (meth_access_flags & ~ACC_FINAL) == mref_info.access_flags) {
      return true;
    }
    // There are mismatches on the higher bits of the access flags on some
    // methods between the API file generated using dex.py and what we have in
    // Redex, even if they are the 'same' method.
    // In the method presence check, we relax the matching to only
    // the last 4 bits that includes PUBLIC, PRIVATE, PROTECTED and STATIC.
    if (relax_access_flags_matching) {
      auto masked_info_access = 0xF & mref_info.access_flags;
      auto masked_meth_access = 0xF & meth_access_flags;
      if (masked_info_access == masked_meth_access) {
        return true;
      }
    }
  }
  return false;
}

bool FrameworkAPI::has_field(const std::string& simple_deobfuscated_name,
                             DexAccessFlags field_access_flags,
                             bool relax_access_flags_matching) const {
  for (const FRefInfo& fref_info : frefs_info) {
    auto* fref = fref_info.fref;
    if (fref->get_name()->str() != simple_deobfuscated_name) {
      continue;
    }

    // We also need to check the access flags.
    // NOTE: We accept cases where the fields are not declared final.
    if (field_access_flags == fref_info.access_flags ||
        (field_access_flags & ~ACC_FINAL) == fref_info.access_flags) {
      return true;
    }
    // There are mismatches on the higher bits of the access flags on some
    // fields between the API file generated using dex.py and what we have in
    // Redex, even if they are the 'same' field.
    // In the field presence check, we relax the matching to only
    // the last 4 bits that includes PUBLIC, PRIVATE, PROTECTED and STATIC.
    if (relax_access_flags_matching) {
      auto masked_info_access = 0xF & fref_info.access_flags;
      auto masked_field_access = 0xF & field_access_flags;
      if (masked_info_access == masked_field_access) {
        return true;
      }
    }
  }
  return false;
}

/**
 * File format, one record per class:
 *  <cls> <access_flags> <super_cls> <num_interfaces> <num_methods> <num_fields>
 *      I <interface0>
 *      I <interface1>
 *      ...
 *      M <method0> <access_flags>
 *      M <method1> <access_flags>
 *      ...
 *      F <field0> <access_flags>
 *      F <field1> <access_flags>
 *      ...
 *
 * The header and each I, M or F entry are one line of whitespace-separated
 * tokens; indentation and blank lines carry no meaning. A header is followed
 * by exactly <num_interfaces> I lines, then <num_methods> M lines, then
 * <num_fields> F lines. Counts and access flags are unsigned decimal numbers.
 * The description may end with a line holding a single NUL character, which
 * tools/python/gen_framework_api_file.py appends so that source control treats
 * the generated files as binary. A description has at least one class.
 *
 * Anything else fails the load with an error naming the source and the line:
 * a description that loaded only in part would make every user of the min-SDK
 * API treat the classes it lost as unknown to the platform.
 */

namespace {

// The lines of a framework API description, split into tokens.
class DescriptionLines {
 public:
  DescriptionLines(std::istream& input, const std::string& source)
      : m_input(input), m_source(source) {}

  // Advances to the next line that is not blank. Returns false at the end of
  // the description: the end of the input, or a NUL trailer line, which must
  // be the last line.
  bool next() {
    while (std::getline(m_input, m_line)) {
      ++m_line_number;
      if (m_line == std::string_view("\0", 1)) {
        std::string rest;
        always_assert_log(!std::getline(m_input, rest),
                          "%s:%zu: content after the NUL trailer line",
                          m_source.c_str(), m_line_number + 1);
        return false;
      }
      split();
      if (!m_tokens.empty()) {
        return true;
      }
    }
    always_assert_log(!m_input.bad(), "%s:%zu: failed to read the next line",
                      m_source.c_str(), m_line_number + 1);
    return false;
  }

  // Requires the current line to have `count` tokens and, unless `tag` is
  // empty, to start with `tag`.
  void expect(size_t count, std::string_view tag, const char* shape) const {
    always_assert_log(m_tokens.size() == count &&
                          (tag.empty() || m_tokens[0] == tag),
                      "%s:%zu: expected %s, found `%s`", m_source.c_str(),
                      m_line_number, shape, m_line.c_str());
  }

  std::string_view token(size_t i) const { return m_tokens.at(i); }

  uint32_t number(size_t i) const {
    std::string_view token = m_tokens.at(i);
    uint32_t value{0};
    const char* first = token.data();
    const char* last = first + token.size();
    auto [ptr, ec] = std::from_chars(first, last, value);
    always_assert_log(ec == std::errc() && ptr == last,
                      "%s:%zu: `%s` is not an unsigned decimal number",
                      m_source.c_str(), m_line_number,
                      std::string(token).c_str());
    return value;
  }

  const std::string& source() const { return m_source; }
  size_t line_number() const { return m_line_number; }

 private:
  void split() {
    m_tokens.clear();
    std::string_view rest = m_line;
    auto is_space = [](char c) { return std::isspace((unsigned char)c) != 0; };
    while (true) {
      auto begin = std::ranges::find_if_not(rest, is_space);
      if (begin == rest.end()) {
        return;
      }
      const auto* end = std::find_if(begin, rest.end(), is_space);
      m_tokens.emplace_back(begin, end);
      rest = std::string_view(end, rest.end());
    }
  }

  std::istream& m_input;
  const std::string& m_source;
  std::string m_line;
  size_t m_line_number{0};
  std::vector<std::string_view> m_tokens;
};

void parse_framework_description(
    std::istream& input,
    const std::string& source,
    UnorderedMap<const DexType*, FrameworkAPI>* framework_classes) {
  DescriptionLines lines(input, source);
  while (lines.next()) {
    lines.expect(6, "",
                 "a class header `<cls> <access_flags> <super_cls> "
                 "<num_interfaces> <num_methods> <num_fields>`");
    const auto header_line = lines.line_number();
    const auto access_flags = lines.number(1);
    const auto num_interfaces = lines.number(3);
    const auto num_methods = lines.number(4);
    const auto num_fields = lines.number(5);

    FrameworkAPI framework_api;
    framework_api.cls = DexType::make_type(lines.token(0));
    always_assert_log(framework_classes->count(framework_api.cls) == 0,
                      "%s:%zu: duplicate class %s", source.c_str(), header_line,
                      framework_api.cls->c_str());
    framework_api.super_cls = DexType::make_type(lines.token(2));
    framework_api.access_flags = DexAccessFlags(access_flags);

    // Advances to the line of the header's next `what` entry; if the
    // description ends after only `index` of the `count` entries the header
    // declares, fails naming the header's line.
    auto next_member = [&](uint32_t index, uint32_t count, const char* what) {
      always_assert_log(lines.next(),
                        "%s:%zu: class %s declares %u %s, but the "
                        "description ends after %u",
                        source.c_str(), header_line, framework_api.cls->c_str(),
                        count, what, index);
    };
    for (uint32_t i = 0; i < num_interfaces; ++i) {
      next_member(i, num_interfaces, "interfaces");
      lines.expect(2, "I", "an interface `I <interface>`");
      framework_api.interfaces.push_back(DexType::make_type(lines.token(1)));
    }
    for (uint32_t i = 0; i < num_methods; ++i) {
      next_member(i, num_methods, "methods");
      lines.expect(3, "M", "a method `M <method> <access_flags>`");
      auto m_access_flags = lines.number(2);
      framework_api.mrefs_info.emplace_back(
          DexMethod::make_method(lines.token(1)),
          DexAccessFlags(m_access_flags));
    }
    for (uint32_t i = 0; i < num_fields; ++i) {
      next_member(i, num_fields, "fields");
      lines.expect(3, "F", "a field `F <field> <access_flags>`");
      auto f_access_flags = lines.number(2);
      framework_api.frefs_info.emplace_back(
          DexField::make_field(lines.token(1)), DexAccessFlags(f_access_flags));
    }

    auto& map_entry = (*framework_classes)[framework_api.cls];
    map_entry = std::move(framework_api);
  }
  always_assert_log(!framework_classes->empty(),
                    "%s: the framework api description has no class",
                    source.c_str());
}

} // namespace

AndroidSDK AndroidSDK::from_string(const std::string& input) {
  AndroidSDK sdk{};

  std::istringstream iss{input};
  parse_framework_description(iss, "<string>", &sdk.m_framework_classes);

  return sdk;
}

void AndroidSDK::load_framework_classes() {
  std::ifstream infile(m_sdk_api_file.c_str());
  always_assert_log(infile, "Failed to open framework api file: %s",
                    m_sdk_api_file.c_str());

  parse_framework_description(infile, m_sdk_api_file, &m_framework_classes);
}

} // namespace api
