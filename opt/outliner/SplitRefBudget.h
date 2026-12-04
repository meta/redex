/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <cstdint>
#include <utility>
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

  bool can_insert_type_refs(const UnorderedSet<const DexType*>& types) const;
  void insert_type_refs(const UnorderedSet<const DexType*>& types);

  // Whether a new split method plus the members of `extra` not yet in the dex
  // all fit.
  bool can_insert_method_refs(const UnorderedSet<DexMethodRef*>& extra) const;
  // Counts a new split method and the members of `extra` not yet in the dex.
  void insert_method_refs(const UnorderedSet<DexMethodRef*>& extra);

  // Whether the dex can take one more method-ref. Every split adds its own, so
  // once this is false every later split is refused. A split refused only for
  // the other refs it adds leaves room for one that adds fewer.
  bool can_insert_method_ref() const;

  // Records that a split was refused for this dex. Returns whether it is the
  // dex's first refusal across all iterations.
  bool record_refusal() { return !std::exchange(m_refused_split, true); }

 private:
  // How many of `extra` the dex does not reference yet.
  size_t count_new_method_refs(const UnorderedSet<DexMethodRef*>& extra) const;

  TypeRefRoom m_type_ref_room;
  // The dex's method-refs. A split's other new refs, such as the `valueOf`
  // and `xxxValue` of boxed array elements, are deduped against them.
  UnorderedSet<DexMethodRef*> m_method_refs;
  MethodRefRoom m_method_ref_room;
  bool m_refused_split{false};
};

// Charges `dex_state` for a new split method and returns true, or returns
// false and charges nothing when the dex cannot take it. The split adds one
// method-ref, its own, and the `extra_method_refs` it calls. It adds the
// type-refs its prototype names, the argument types `arg_types` and the
// `extra_type_refs` its return needs, and every type an added method-ref
// names: its class and the types of its prototype.
bool account_for_added_split_method(
    const std::vector<const DexType*>& arg_types,
    const std::vector<const DexType*>& extra_type_refs,
    const std::vector<DexMethodRef*>& extra_method_refs,
    DexState* dex_state);

} // namespace method_splitting_impl
