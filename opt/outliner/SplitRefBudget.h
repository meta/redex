/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <cstdint>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStructure.h"

namespace init_classes {
class InitClassesWithSideEffects;
} // namespace init_classes

namespace method_splitting_impl {

// The method-refs and type-refs of one dex, and how many more it may take. A
// split method is admitted into the dex only while both stay within the dex
// format's limits, less what later passes reserve.
class DexState {
 public:
  DexState() = delete;
  DexState(const DexState&) = delete;
  DexState& operator=(const DexState&) = delete;
  DexState(int32_t min_sdk,
           const init_classes::InitClassesWithSideEffects&
               init_classes_with_side_effects,
           DexClasses& dex,
           size_t reserved_trefs,
           size_t reserved_mrefs);

  bool can_insert_type_refs(const UnorderedSet<const DexType*>& types);
  void insert_type_refs(const UnorderedSet<const DexType*>& types);

  bool can_insert_method_ref();
  void insert_method_ref();

 private:
  TypeRefRoom m_type_ref_room;
  MethodRefRoom m_method_ref_room;
};

// Charges `dex_state` for a new split method and returns true, or returns false
// and charges nothing when the dex cannot take it. The split adds one
// method-ref, its own, and the type-refs its prototype names: the argument
// types `arg_types` and the `extra_type_refs` its return needs.
bool account_for_added_split_method(
    const std::vector<const DexType*>& arg_types,
    const std::vector<const DexType*>& extra_type_refs,
    DexState* dex_state);

} // namespace method_splitting_impl
