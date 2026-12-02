/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "Resolver.h"

/**
 * Deletes the candidates in `removable` that nothing in `scope` uses, and
 * returns them. A candidate counts as used only when
 * - an invoke resolves to it through `concurrent_resolver`, called with the
 *   search of the invoke's opcode,
 * - an invoke or a method handle whose target is unknown may run it (see
 *   `PossibleCallTargets`),
 * - a method handle names it or can run it
 *   (method::gather_methods_named_by_method_handles), or
 * - the value of an element of a class, member or parameter annotation is
 *   a method (DEVT_METHOD; not one inside an array or a nested annotation)
 *   that names its definition.
 * Of a resolved invoke only the method it resolves to counts, never an
 * override it can dispatch to: an invoke-virtual of `Base.m` leaves an
 * override `Sub.m` in `removable` unused. Callers must first remove from
 * `removable` every other method a call can dispatch to.
 * On return `removable` holds the unused candidates, the deleted ones
 * included; the used ones are erased from it. Unused candidates that are not
 * concrete, that `can_delete` rejects, or that are argless constructors are
 * not deleted.
 * The resolver must be thread-safe.
 */
std::vector<DexMethod*> delete_methods(
    std::vector<DexClass*>& scope,
    UnorderedSet<DexMethod*>& removable,
    std::function<DexMethod*(DexMethodRef*, MethodSearch, const DexMethod*)>
        concurrent_resolver);
