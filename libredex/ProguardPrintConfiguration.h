/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <iosfwd>
#include <string>
#include <string_view>

#include "DexUtil.h"
#include "ProguardConfiguration.h"

namespace keep_rules {

void show_configuration(std::ostream& output,
                        const Scope& classes,
                        const ProguardConfiguration& config);

std::string show_keep_style(const KeepSpec& keep_rule);
std::string show_keep(const KeepSpec& keep_rule, bool show_source = true);
std::string show_simple_keep_rule(const KeepSpec& keep_rule,
                                  std::string_view command,
                                  bool show_source = true);
std::string show_conditional(const ConditionalKeepSpec& cond_rule,
                             bool show_source = true);
} // namespace keep_rules

// namespace keep_rules
