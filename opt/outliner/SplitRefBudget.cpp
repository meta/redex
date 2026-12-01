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

DexState::DexState(int32_t min_sdk,
                   const init_classes::InitClassesWithSideEffects&
                       init_classes_with_side_effects,
                   DexClasses& dex,
                   size_t reserved_trefs,
                   size_t reserved_mrefs)
    : m_type_ref_room(TypeRefRoom::for_dex(
          dex, init_classes_with_side_effects, min_sdk, reserved_trefs)),
      m_method_ref_room(MethodRefRoom::for_dex(dex, reserved_mrefs)) {}

bool DexState::can_insert_type_refs(const UnorderedSet<const DexType*>& types) {
  if (!m_type_ref_room.can_add(types)) {
    TRACE(MS, 2, "[invoke sequence outliner] hit kMaxTypeRefs");
    return false;
  }
  return true;
}

void DexState::insert_type_refs(const UnorderedSet<const DexType*>& types) {
  m_type_ref_room.add(types);
}

bool DexState::can_insert_method_ref() {
  if (!m_method_ref_room.can_add()) {
    TRACE(MS, 2, "[invoke sequence outliner] hit kMaxMethodRefs");
    return false;
  }
  return true;
}

void DexState::insert_method_ref() { m_method_ref_room.add(); }

bool account_for_added_split_method(
    const std::vector<const DexType*>& arg_types,
    const std::vector<const DexType*>& extra_type_refs,
    DexState* dex_state) {
  // Charges the dex's ref budget for the new split method: exactly ONE
  // method-ref, plus every type-ref its proto introduces. Those are the
  // argument types `arg_types` and the `extra_type_refs` its return needs.
  //
  // `DexState` counts every type a proto names, primitives and `void` included
  // (`DexProto::gather_types`), so a region split's return type is charged
  // whatever it is: a dex need not reference `char`, say, anywhere else.
  // Leaving the return type uncharged would let a new type-ref cross the
  // ceiling that `DexState` promises to keep the dex below.
  //
  // A suffix split reuses the enclosing method's return type, which this dex
  // already references.
  //
  // An `Object[]` return also charges every class the call block casts an
  // element to. All are deduped with the arguments below.
  if (!dex_state->can_insert_method_ref()) {
    return false;
  }

  UnorderedSet<const DexType*> type_refs(arg_types.begin(), arg_types.end());
  type_refs.insert(extra_type_refs.begin(), extra_type_refs.end());
  if (!dex_state->can_insert_type_refs(type_refs)) {
    return false;
  }

  dex_state->insert_method_ref();
  dex_state->insert_type_refs(type_refs);
  return true;
}

} // namespace method_splitting_impl
