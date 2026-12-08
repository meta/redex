/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"

namespace constant_propagation {
namespace definitely_assigned_ifields {
// Computes the set of ifields which every constructor of their class writes
// before reading them or letting `this` escape, so that no read ordered after
// construction sees their default value. A read that races with construction
// still could; Redex assumes it does not ("Fields that every constructor sets"
// in website/docs/fb/faq/specbreaker.md). So could a read of an object created
// without a constructor (`Unsafe.allocateInstance`, JNI `AllocObject`); Redex
// assumes every object of an app class ran one ("Objects created without a
// constructor" there), except for fields that a keep rule stops Redex from
// deleting or renaming, which are never in the set. This method assumes that
// cfgs have been built, and exit-blocks calculated.
UnorderedSet<const DexField*> get_definitely_assigned_ifields(
    const Scope& scope);
} // namespace definitely_assigned_ifields
} // namespace constant_propagation
