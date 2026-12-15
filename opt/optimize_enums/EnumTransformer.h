/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <variant>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "EnumClinitAnalysis.h"
#include "EnumConfig.h"
#include "OptimizeEnumsUnsafeType.h"
#include "PassManager.h"

namespace optimize_enums {

struct Stats {
  size_t num_eliminated_enum_classes{0};
  size_t num_eliminated_kotlin_enum_classes{0};
  size_t num_erased_enum_objs{0};
  size_t num_int_objs{0};
  // New definitions only, not existing methods that became static or changed
  // signature. Method pointers remain valid after signature rewriting.
  UnorderedSet<DexMethod*> created_methods;
};

/**
 * What `transform_enums` needs to know about the candidate `enum_cls`, found by
 * analyzing its `<clinit>`, or why it could not box it: its `<clinit>` does not
 * show each constant's name and ordinal, it has more constants than
 * `config.max_enum_size` and is not in
 * `config.breaking_reference_equality_allowlist`, or the values of its instance
 * fields cannot be kept per constant. Checked before the usage analysis, so
 * that every candidate the analysis accepts is boxed; the caller records the
 * attributes in `Config::enum_attributes`. `reads` holds the summaries of what
 * the methods the analysis follows may read, shared across the candidates.
 */
std::variant<UnsafeType, EnumAttributes> check_transformable(
    const DexClass* enum_cls,
    const Config& config,
    ConstantReadSummaries* reads);

Stats transform_enums(PassManager& mgr,
                      const Config& config,
                      DexStoresVector* stores);

} // namespace optimize_enums
