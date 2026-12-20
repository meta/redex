/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConcurrentContainers.h"
#include "DexClass.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"

namespace keep_rules {

using Scope = std::vector<DexClass*>;

struct ProguardRuleRecorder {
 public:
  size_t conditional_binding_limit_rules{0};
  size_t conditional_effects{0};
  size_t conditional_class_scans{0};
  void record_accessed_rules(const std::string& used_rule_path,
                             const std::string& unused_rule_path);
  ConcurrentSet<const KeepSpec*> unused_keep_rules;
  ConcurrentSet<const KeepSpec*> used_keep_rules;
  ConcurrentSet<const KeepSpec*> unused_assumenosideeffect_rules;
  ConcurrentSet<const KeepSpec*> used_assumenosideeffect_rules;
  ConcurrentSet<const KeepSpec*> unused_assumevalues_rules;
  ConcurrentSet<const KeepSpec*> used_assumevalues_rules;
};

// With evaluate_if_rules enabled, conditions are tested against input program
// classes before the ordinary KEEP batch, including classes not reachable from
// roots. A matching condition applies its consequent with captured wildcard
// text. A binding-limit hit applies a widened keep rule and warns with its
// file/line; literal name prefixes/suffixes remain and exclusions with unknown
// captures are removed. Identical fired consequents with no capture references
// enter the ordinary KEEP batch once, while used-rule reports retain every
// source origin.
ProguardRuleRecorder process_proguard_rules(
    const ProguardMap& pg_map,
    const Scope& classes,
    const Scope& external_classes,
    const ProguardConfiguration& pg_config,
    bool keep_all_annotation_classes);

// Exposed for testing purposes.
namespace testing {

bool matches(const KeepSpec& ks, const DexClass* c);

} // namespace testing

namespace detail {

enum class KeepMatchSource {
  // Matched directly by the rule's class or member specification.
  Direct,
  // Matched as a descriptor class of a kept member under
  // `includedescriptorclasses`.
  Descriptor,
};

struct KeepMatch {
  const KeepSpec* spec{nullptr};
  bool is_blanket_native{false};
  KeepMatchSource source{KeepMatchSource::Direct};
  // Persistent KeepSpec pointer recorded in keep reasons when `spec` is a
  // temporary resolved conditional effect; defaults to `spec` when null.
  const KeepSpec* origin{nullptr};
};

struct AssumeValueMatch {
  // Monotonic configuration order (assumenosideeffects before assumevalues,
  // then rule order, then member-specification order within a rule).
  size_t order{0};
  AssumeReturnValue value;
};

struct ClassMatchSet {
  std::vector<KeepMatch> keeps;
  bool whyareyoukeeping{false};
  bool keep_annotation{false};
};

struct MemberMatchSet {
  std::vector<KeepMatch> keeps;
  bool whyareyoukeeping{false};
  bool assume_no_side_effects{false};
  std::vector<AssumeValueMatch> assume_values;
};

// Resolves all ProGuard matches collected for one class in a single pass over
// `matches`, mutating only `cls->rstate` and (when `cls` becomes a root solely
// due to blanket native rules) `g_redex->blanket_native_root_classes`.
//
// Contract:
// - `allowshrinking` holds iff pre-existing keep state allows shrinking and
//   every rule in `matches.keeps` allows shrinking.
// - `allowobfuscation` holds iff pre-existing keep state allows obfuscation
//   and every rule in `matches.keeps` allows obfuscation.
// - Entry order in `matches.keeps` does not affect the resulting modifier
//   flags (`can_delete`, `can_rename`, `includedescriptorclasses`).
// - `matches.keep_annotation` records `keep_reason::ANNO` and marks `cls` kept
//   without overriding modifiers already set by `matches.keeps` or prior state.
// - Safe to call concurrently for distinct `DexClass*` pointers without locks.
void resolve_class_matches(DexClass* cls, const ClassMatchSet& matches);

// Resolves all ProGuard matches collected for one field in a single pass,
// mutating only `field->rstate` and `g_redex` field return values.
//
// Contract:
// - Keep modifier flags follow the same order-independent rules as
//   `resolve_class_matches`.
// - `matches.assume_values` are resolved in ascending `order` (the first
//   `ValueBool`, or `ValueNull` on a reference type, wins until a later
//   `ValueNone` -- or `ValueNull` on a non-reference type -- clears it).
// - Safe to call concurrently for distinct `DexField*` pointers without locks.
void resolve_field_matches(DexField* field, const MemberMatchSet& matches);

// Resolves all ProGuard matches collected for one method in a single pass,
// mutating only `method->rstate`, `g_redex` return values, and (when `method`
// becomes a root solely due to blanket native rules)
// `g_redex->blanket_native_root_methods`.
//
// Contract:
// - Same as `resolve_field_matches`, except `<init>` methods never receive
//   `allowobfuscation`.
// - Safe to call concurrently for distinct `DexMethod*` pointers without locks.
void resolve_method_matches(DexMethod* method, const MemberMatchSet& matches);

} // namespace detail

} // namespace keep_rules
