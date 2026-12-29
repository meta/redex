/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardRegex.h"

#include <algorithm>
#include <boost/regex.hpp> // NOLINT(facebook-unused-include-check)

#include "DexUtil.h"
#include "ProguardMap.h"

namespace keep_rules {
namespace proguard_parser {

// Convert a ProGuard member regex to a boost::regex
// Example: "alpha*beta?gamma" -> "alpha.*beta.gamma"
std::string form_member_regex(const std::string& proguard_regex) {
  // An empty string matches against any member name.
  if (proguard_regex.empty()) {
    return ".*";
  }
  std::string r;
  r.reserve(proguard_regex.size());
  for (const char ch : proguard_regex) {
    // A * matches any part of a field or method name. Convert this
    // into the regex .*
    if (ch == '*') {
      r += ".";
    }
    // A ? matches any single character in a field or method name.
    // Convert this into the regex . and discard the ?
    if (ch == '?') {
      r += '.';
      continue;
    }
    r += ch;
  }
  return r;
}

// Convert a ProGuard type regex to a boost::regex
//
// See this link for more details
// www.guardsquare.com/en/products/proguard/manual/usage#classspecification
//
// Example: "%" -> "(?:B|S|I|J|Z|F|D|C|V)"
// Example: "Lalpha?beta;" -> "Lalpha[^\\/\\[]beta;"
// Example: "Lalpha/*/beta;" -> "Lalpha\\/(?:[^\\/\\[]*)\\/beta;"
// Example: "Lalpha/**/beta;" ->  "Lalpha\\/(?:[^\\[]*)\\/beta;"

namespace {
const std::string L_STAR_REGEX = "L**;";
// One class type: its name may cross package separators but stops at the `;`
// that ends the type.
constexpr std::string_view ANY_CLASS_TYPE = "L[^\\[;]*;";
} // namespace

std::string form_type_regex(const std::string& proguard_regex) {
  if (proguard_regex.empty()) {
    return ".*";
  }
  const std::string& regex =
      proguard_regex == "L*;" ? L_STAR_REGEX : proguard_regex;
  std::string r;
  r.reserve(2 * regex.size());
  for (size_t i = 0; i < regex.size(); i++) {
    const char ch = regex[i];
    // Convert % to a match against primitive types without
    // creating a capture group.
    if (ch == '%') {
      r += "(?:B|S|I|J|Z|F|D|C|V)";
      continue;
    }
    // Escape the $ character
    if (ch == '$') {
      r += "\\$";
      continue;
    }
    // Escape a path slash so it is not part of the regex syntax.
    if (ch == '/') {
      r += "\\/";
      continue;
    }
    // Preserve brackets.
    if (ch == '(') {
      r += "\\(";
      continue;
    }
    if (ch == ')') {
      r += "\\)";
      continue;
    }
    // Escape an array [ so it is not part of the regex syntax.
    if (ch == '[') {
      r += "\\[";
      continue;
    }
    // ?: match any character except the class separator or array prefix
    if (ch == '?') {
      r += "[^\\/\\[]";
      continue;
    }
    if (ch == '*') {
      if ((i != regex.size() - 1) && (regex[i + 1] == '*')) {
        if ((i != regex.size() - 2) && (regex[i + 2] == '*')) {
          // ***: Match any single type i.e. a primitive type or a class type.
          r += "\\[*(?:(?:B|S|I|J|Z|F|D|C|V)|L.*;)";
          i = i + 2;
          continue;
        }
        // **: Match any part of a class name including any number of separators
        // Note that this does not match an array type
        r += "(?:[^\\[]*)";
        i++;
        continue;
      }
      // *: Match any part of a class name not containing the package separator
      // Note that this does not match an array type
      r += "(?:[^\\/\\[]*)";
      continue;
    }
    if (ch == '.') {
      if ((i != regex.size() - 1) && (regex[i + 1] == '.')) {
        if ((i != regex.size() - 2) && (regex[i + 2] == '.')) {
          // ...: Match any sequence of argument types. Each repetition
          // consumes one complete non-void argument type.
          r += "(?:\\[*(?:(?:B|S|I|J|Z|F|D|C)|";
          r += ANY_CLASS_TYPE;
          r += "))*";
          i = i + 2;
          continue;
        }
      }
    }
    r += ch;
  }
  return r;
}

std::string external_type_name(std::string_view descriptor) {
  auto arrays = descriptor.find_first_not_of('[');
  auto component = descriptor.substr(arrays);
  auto result = component == "%" || component == "***" || component == "..."
                    ? std::string(component)
                    : java_names::internal_to_external(component);
  for (size_t i = 0; i < arrays; ++i) {
    result += "[]";
  }
  return result;
}

struct CapturingRegex::Impl {
  boost::regex regex;
  std::vector<bool> type_captures;
  bool type_pattern;
};

CapturingRegex::CapturingRegex(const std::string& pattern, bool type_pattern)
    : m_impl(std::make_unique<Impl>()) {
  m_impl->type_pattern = type_pattern;
  const auto& input = type_pattern && pattern == "L*;" ? L_STAR_REGEX : pattern;
  std::string regex = input.empty() ? ".*" : "";
  auto capture = [&](const std::string& body, bool type) {
    regex += '(' + body + ')';
    m_impl->type_captures.push_back(type);
  };
  for (size_t i = 0; i < input.size(); ++i) {
    char ch = input[i];
    if (type_pattern && input.compare(i, 3, "...") == 0) {
      regex += "(?:\\[*?(?:[BSIJZFDC]|L[^\\[;]*;))*?";
      i += 2;
    } else if (type_pattern && input.compare(i, 3, "***") == 0) {
      capture("\\[*?(?:[BSIJZFDCV]|L[^\\[;]*;)", true);
      i += 2;
    } else if (type_pattern && ch == '%') {
      capture("[BSIJZFDC]", true);
    } else if (ch == '*') {
      bool double_star = i + 1 < input.size() && input[i + 1] == '*';
      capture(type_pattern ? (double_star ? "[^;\\[]*?" : "[^/;\\[]*?") : ".*?",
              false);
      if (double_star) {
        ++i;
      }
    } else if (ch == '?') {
      capture(type_pattern ? "[^/;\\[]" : ".", false);
    } else {
      if (std::string_view(".[]{}()^$|+\\").find(ch) !=
          std::string_view::npos) {
        regex += '\\';
      }
      regex += ch;
    }
  }
  m_impl->regex.assign(regex);
}

CapturingRegex::~CapturingRegex() = default;
CapturingRegex::CapturingRegex(CapturingRegex&&) noexcept = default;
CapturingRegex& CapturingRegex::operator=(CapturingRegex&&) noexcept = default;

size_t CapturingRegex::capture_count() const {
  return m_impl->type_captures.size();
}

std::optional<std::vector<std::string>> CapturingRegex::match(
    const std::string& value) const {
  boost::smatch match;
  if (!boost::regex_match(value, match, m_impl->regex)) {
    return std::nullopt;
  }
  std::vector<std::string> captures;
  captures.reserve(m_impl->type_captures.size());
  for (size_t i = 0; i < m_impl->type_captures.size(); ++i) {
    auto capture = match[static_cast<int>(i + 1)].str();
    if (m_impl->type_captures[i]) {
      capture = external_type_name(capture);
    } else if (m_impl->type_pattern) {
      std::replace(capture.begin(), capture.end(), '/', '.');
    }
    captures.push_back(std::move(capture));
  }
  return captures;
}

// Return true if `proguard_regex` has any characters in it that would require
// the use of regex. Return false if simple string equality would work
bool has_special_char(const std::string& proguard_regex) {
  for (const char ch : proguard_regex) {
    switch (ch) {
    case '.':
    case '|':
    case '*':
    case '?':
    case '+':
    case '(':
    case ')':
    case '{':
    case '}':
    case '[':
    case ']':
    case '^':
    case '$':
    case '\\':
    case '%':
      return true;
    }
  }
  return false;
}

// Convert a ProGuard Java type which may use wildcards to
// an internal JVM type descriptor with the wildcards preserved.
std::string convert_wildcard_type(const std::string& typ) {
  return convert_wildcard_type(std::string_view(typ));
}

std::string convert_wildcard_type(std::string_view typ) {
  const std::string& desc = convert_type(typ);
  // Fix up the descriptor to move Ls that occur before wildcards.
  std::string wildcard_descriptor;
  wildcard_descriptor.reserve(desc.size());
  bool supress_semicolon = false;
  bool keep_dots = false;
  for (unsigned int i = 0; i < desc.size(); i++) {
    if (desc[i] == 'L' && i + 1 < desc.size()) {
      if (desc[i + 1] == '%') {
        supress_semicolon = true;
        continue;
      }
      if (desc[i + 1] == '*' && i + 3 < desc.size() && desc[i + 2] == '*' &&
          desc[i + 3] == '*') {
        supress_semicolon = true;
        continue;
      }
      if (desc[i + 1] == '/' && i + 3 < desc.size() && desc[i + 2] == '/' &&
          desc[i + 3] == '/') {
        supress_semicolon = true;
        keep_dots = true;
        continue;
      }
    }
    if (desc[i] == '/' && keep_dots) {
      wildcard_descriptor += ".";
      continue;
    }
    if (desc[i] == ';' && supress_semicolon) {
      supress_semicolon = false;
      keep_dots = false;
      continue;
    }
    wildcard_descriptor += desc[i];
  }
  return wildcard_descriptor;
}

} // namespace proguard_parser
} // namespace keep_rules
