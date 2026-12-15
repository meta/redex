/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardPrintConfiguration.h"

#include <ostream>
#include <sstream>

std::string keep_rules::show_keep_style(const keep_rules::KeepSpec& keep_rule) {
  if (keep_rule.mark_classes && keep_rule.mark_conditionally) {
    return "-invalidkeep";
  }
  if (keep_rule.mark_classes) {
    return keep_rule.allowshrinking ? "-keepnames" : "-keep";
  }
  if (keep_rule.mark_conditionally) {
    return keep_rule.allowshrinking ? "-keepclasseswithmembernames"
                                    : "-keepclasseswithmembers";
  }
  return keep_rule.allowshrinking ? "-keepclassmembernames"
                                  : "-keepclassmembers";
}

namespace {
std::string show_keep_modifiers(const keep_rules::KeepSpec& keep_rule) {
  std::string modifiers;
  if (keep_rule.allowoptimization) {
    modifiers += ",allowoptimization";
  }
  if (keep_rule.allowobfuscation) {
    modifiers += ",allowobfuscation";
  }
  if (keep_rule.includedescriptorclasses) {
    modifiers += ",includedescriptorclasses";
  }
  return modifiers;
}
std::string with_source(std::string text,
                        const keep_rules::KeepSpec& rule,
                        bool show_source) {
  if (!show_source) {
    return text;
  }
  std::ostringstream result;
  result << '\'' << text << "' from " << rule.source_filename << ":"
         << rule.source_line;
  return result.str();
}
} // namespace

std::string keep_rules::show_keep(const KeepSpec& keep_rule, bool show_source) {
  std::ostringstream text;
  text << keep_rules::show_keep_style(keep_rule)
       << show_keep_modifiers(keep_rule) << " " << keep_rule;
  return with_source(text.str(), keep_rule, show_source);
}

std::string keep_rules::show_simple_keep_rule(const KeepSpec& keep_rule,
                                              std::string_view command,
                                              bool show_source) {
  std::ostringstream text;
  text << command << " " << keep_rule;
  return with_source(text.str(), keep_rule, show_source);
}

std::string keep_rules::show_conditional(const ConditionalKeepSpec& cond_rule,
                                         bool show_source) {
  std::ostringstream text;
  text << "-if " << cond_rule.if_spec;
  text << "\n" << show_keep(*cond_rule.keep_spec, false);
  return with_source(text.str(), *cond_rule.keep_spec, show_source);
}

void keep_rules::show_configuration(
    std::ostream& output,
    const Scope& /*classes*/,
    const keep_rules::ProguardConfiguration& config) {
  for (const auto& keep : config.keep_rules) {
    output << keep_rules::show_keep(*keep) << '\n';
  }
  for (const auto& cond_rule : config.conditional_rules) {
    output << keep_rules::show_conditional(cond_rule) << '\n';
  }
}
