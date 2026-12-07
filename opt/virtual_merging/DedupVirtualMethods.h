/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <vector>

#include "ConcurrentContainers.h"
#include "MethodUtil.h"
#include "PositionJoin.h"

namespace method_profiles {
class MethodProfiles;
} // namespace method_profiles

class DexClass;
class DexMethod;
class DexMethodRef;
class DexStore;
using DexStoresVector = std::vector<DexStore>;
using Scope = std::vector<DexClass*>;

/**
 * Remove small identical virtual methods.
 * 1. Consider non-root and renamable methods whose code does not depend on the
 * class that holds it (`depends_on_holder_class`). Remove the child method if
 * it overrides a method with the same implementation.
 *
 * Example:
 * class P {
 *   public int method() { return 0; }
 * }
 * class Child extends P {
 *   public int method() { return 0; }
 * }
 */
namespace dedup_vmethods {
uint32_t dedup(const DexStoresVector& stores,
               method_profiles::MethodProfiles* method_profiles = nullptr,
               positions::JoinStats* join_stats = nullptr);

// Whether `method` may be removed in favor of an identical implementation in
// a superclass: small code that does not depend on the class that holds it
// (`depends_on_holder_class`), renamable, not a root of `method_handle_pins`
// (kept, or pinned by a method handle, which cannot be redirected to the
// method that it overrides), and not excluded from optimizations.
bool is_removable_copy(const DexMethod* method,
                       const method::MethodHandlePins& method_handle_pins);

// Collects every method that an invoke-super in `scope` names.
void collect_all_invoke_super_called(
    const Scope& scope, ConcurrentSet<DexMethodRef*>* super_invoked_methods);
} // namespace dedup_vmethods
