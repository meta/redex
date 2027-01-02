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
// construction sees their initial default value. A read that races with
// construction could still see that value. For a non-`volatile` field in the
// set, L17 (specbreaker.md) lets a caller exclude the initial default write as
// a source for a racy read. If the field is a `long` or `double`, neither
// 32-bit half need be attributed to that write (JLS 17.7). A
// read of an object created without a constructor (`Unsafe.allocateInstance`,
// JNI `AllocObject`) can still see it too: a caller that relies on L18 must
// leave out the fields that L18 exempts, such as `transient` fields: for
// those, Redex does not assume that the object ran a constructor. Fields
// that a keep rule stops Redex from deleting or renaming are never in the set.
// Nor are the fields of a class whose constructors may be skipped (see
// gather_classes_with_skipped_constructors in IFieldAnalysisUtil.h). Accounts
// for L15: an object of the class, or of a subclass, may run no constructor of
// the class.
// This method assumes that cfgs have been built, and exit-blocks calculated.
UnorderedSet<const DexField*> get_definitely_assigned_ifields(
    const Scope& scope);
} // namespace definitely_assigned_ifields
} // namespace constant_propagation
