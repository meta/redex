/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "SplitRefBudget.h"

#include "Debug.h"
#include "DexUtil.h"
#include "InitClassesWithSideEffects.h"
#include "Trace.h"

namespace method_splitting_impl {

namespace {

UnorderedSet<DexMethodRef*> gather_method_refs(const DexClasses& dex) {
  UnorderedSet<DexMethodRef*> method_refs;
  for (const auto* cls : dex) {
    cls->gather_methods(method_refs);
  }
  return method_refs;
}

} // namespace

DexState::DexState(int32_t min_sdk,
                   const init_classes::InitClassesWithSideEffects&
                       init_classes_with_side_effects,
                   DexClasses& dex,
                   size_t reserved_trefs,
                   size_t reserved_mrefs)
    : m_type_ref_room(TypeRefRoom::for_dex(
          dex, init_classes_with_side_effects, min_sdk, reserved_trefs)),
      m_method_refs(gather_method_refs(dex)),
      m_method_ref_room(m_method_refs.size(), reserved_mrefs) {}

bool DexState::can_insert_type_refs(
    const UnorderedSet<const DexType*>& types) const {
  if (!m_type_ref_room.can_add(types)) {
    TRACE(MS, 2, "[invoke sequence outliner] hit kMaxTypeRefs");
    return false;
  }
  return true;
}

void DexState::insert_type_refs(const UnorderedSet<const DexType*>& types) {
  m_type_ref_room.add(types);
}

size_t DexState::count_new_method_refs(
    const UnorderedSet<DexMethodRef*>& extra) const {
  return static_cast<size_t>(unordered_count_if(
      extra, [this](auto* m) { return !m_method_refs.contains(m); }));
}

// Method refs may use the full 16-bit space: `MethodRefRoom` admits refs up to
// exactly kMaxMethodRefs. Type refs must instead stay strictly below their
// maximum (`can_insert_type_refs`).
bool DexState::can_insert_method_refs(
    const UnorderedSet<DexMethodRef*>& extra) const {
  if (!m_method_ref_room.can_add(1 + count_new_method_refs(extra))) {
    TRACE(MS, 2, "[invoke sequence outliner] hit kMaxMethodRefs");
    return false;
  }
  return true;
}

void DexState::insert_method_refs(const UnorderedSet<DexMethodRef*>& extra) {
  m_method_ref_room.add(1 + count_new_method_refs(extra));
  insert_unordered_iterable(m_method_refs, extra);
}

bool DexState::can_insert_method_ref() const {
  return can_insert_method_refs({});
}

bool account_for_added_split_method(
    const std::vector<const DexType*>& arg_types,
    const std::vector<const DexType*>& extra_type_refs,
    const std::vector<DexMethodRef*>& extra_method_refs,
    DexState* dex_state) {
  // Charges the dex's ref budget for the new split method: its own
  // method-ref and the `extra_method_refs` it calls, plus every type-ref its
  // proto introduces. Those are the argument types `arg_types` and the
  // `extra_type_refs` its return needs.
  //
  // `DexState` counts every type a proto names, primitives and `void`
  // included (`DexProto::gather_types`), so a region split's return type is
  // charged whatever it is: a dex need not reference `char`, say, anywhere
  // else. Leaving the return type uncharged would let a new type-ref cross
  // the ceiling that `DexState` promises to keep the dex below.
  //
  // A suffix split reuses the enclosing method's return type, which this dex
  // already references.
  //
  // An `Object[]` return also charges every class the call block casts an
  // element to. Boxing adds the `valueOf` and `xxxValue` method-refs in
  // `extra_method_refs`, deduped against the dex and each other in
  // `DexState`. Each method-ref also names its class and the types of its
  // prototype, and those are charged as type-refs: boxing a `char` names `C`
  // in `Character.valueOf:(C)`, and the dex need not reference `C` otherwise.
  UnorderedSet<DexMethodRef*> mrefs(extra_method_refs.begin(),
                                    extra_method_refs.end());
  if (!dex_state->can_insert_method_refs(mrefs)) {
    return false;
  }

  UnorderedSet<const DexType*> type_refs(arg_types.begin(), arg_types.end());
  type_refs.insert(extra_type_refs.begin(), extra_type_refs.end());
  for (const auto* m : extra_method_refs) {
    m->gather_types_shallow(type_refs);
  }
  if (!dex_state->can_insert_type_refs(type_refs)) {
    return false;
  }

  dex_state->insert_method_refs(mrefs);
  dex_state->insert_type_refs(type_refs);
  return true;
}

} // namespace method_splitting_impl
