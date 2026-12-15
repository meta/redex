/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace keep_rules {
namespace proguard_parser {

std::string form_member_regex(const std::string& proguard_regex);
std::string form_type_regex(const std::string& proguard_regex);
// Capture values use Java names, including primitive names and [] arrays.
std::string external_type_name(std::string_view descriptor);

class CapturingRegex {
 public:
  CapturingRegex(const std::string& pattern, bool type_pattern);
  ~CapturingRegex();
  CapturingRegex(CapturingRegex&&) noexcept;
  CapturingRegex& operator=(CapturingRegex&&) noexcept;
  size_t capture_count() const;
  std::optional<std::vector<std::string>> match(const std::string& value) const;

 private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

bool has_special_char(const std::string& proguard_regex);
std::string convert_wildcard_type(const std::string& typ);
std::string convert_wildcard_type(std::string_view typ);

} // namespace proguard_parser
} // namespace keep_rules
