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

} // namespace keep_rules
