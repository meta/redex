/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <memory>
#include <optional>
#include <string_view>
#include <vector>

#include "ProguardConfiguration.h"

class DexClass;
class DexType;

namespace keep_rules::conditional {

using Captures = std::vector<std::string>;

struct Binding {
  DexClass* cls;
  Captures captures;
};

struct MatchResult {
  std::vector<Binding> bindings;
  bool exceeded{false};
};

// Internal matching API, shared by execution and its unit tests.
struct ClassIndex {
  std::vector<DexClass*> classes;
  std::function<const DexType*(const std::string&)> find_type;
  std::function<std::vector<DexClass*>(const DexType*)> descendants;
  bool has_type(const std::string& descriptor) const;
  std::vector<DexClass*> candidates(const ClassSpecification& spec) const;
};

// Conditions compare deobfuscated class and member names. Captures are numbered
// in source order; within each member, the type precedes the name. Ellipsis
// (...) matches argument types without taking a capture number.
class CompiledCondition {
 public:
  explicit CompiledCondition(const ClassSpecification& spec);
  ~CompiledCondition();
  size_t capture_count() const;
  std::optional<size_t> class_capture() const;
  // A binding holds captured wildcard text, which may be partial while checking
  // a condition. With first_only=false, if any binding set
  // built while matching a class holds more than 1024 distinct bindings, match
  // returns exceeded=true and no bindings for any class. A class can hit this
  // limit even if it would fail a later check: exceeded means limit hit,
  // not "no match". With first_only=true the limit cannot be hit.
  // If supplied, used_captures must have capture_count() entries (asserted).
  // Unused captures return as empty strings; bindings agreeing on the used
  // captures merge before counting. With first_only, return at most one binding
  // from the lowest matching candidate index (position in the candidate class
  // list), even when scanning in parallel.
  MatchResult match(const ClassIndex& index,
                    bool first_only = false,
                    const std::vector<bool>* used_captures = nullptr) const;

 private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

struct BoundMemberTypes {
  size_t index;
  bool method;
  UnorderedSet<std::string> descriptors;
};

class CompiledKeepTemplate {
 public:
  CompiledKeepTemplate(const KeepSpec& spec, size_t capture_count);
  ~CompiledKeepTemplate();
  std::unique_ptr<KeepSpec> conservative() const;
  bool class_only_substitution() const;
  bool constant() const;
  bool targets_matched_classes(size_t capture) const;
  const std::string& error() const;
  const std::vector<bool>& used_captures() const;
  std::unique_ptr<KeepSpec> resolve(const Captures& captures) const;
  std::optional<BoundMemberTypes> bind_member_types(
      const std::vector<Binding>& bindings) const;
  std::vector<ClassSpecification::ClassNameSpec> class_names(
      const Captures& captures) const;

 private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

// A shared wildcard trie for all bound class filters. Match returns the indices
// of bound filters whose first matching name is positive.
class BoundClassNames {
 public:
  explicit BoundClassNames(
      const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names);
  ~BoundClassNames();
  std::vector<size_t> match(std::string_view descriptor) const;

 private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

} // namespace keep_rules::conditional
