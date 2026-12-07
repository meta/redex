/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"

namespace method_fixup {

// Rewrites the invoke-virtual instructions in code that name a vmethod that is
// a key of `removed_vmethods`, which the caller has deleted, to name the
// replacement that it maps to, following chains of replacements. The caller
// deletes no method that a method handle in the whole program pins
// (`method::MethodHandlePins`): a handle cannot be made to name the
// replacement, which would change its type on Android 8.1 and 9 (see
// DexMethodHandle.h).
void fixup_references_to_removed_methods(
    const Scope& scope,
    UnorderedMap<DexMethodRef*, DexMethodRef*>& removed_vmethods);

} // namespace method_fixup
