/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConstantPropagationWholeProgramState.h"

namespace constant_propagation {

// The classes whose constructors may be skipped: a constructor call in `scope`
// may initialize an object of the class, or of a subclass, without running any
// constructor that the class declares. Under its `relaxed_init_inline` option,
// the inliner may copy a constructor's body into its caller. The copied code
// may then call any superclass's constructor on the object.
// For `class A {}`, `class B extends A {}` and `class C extends B {}`:
// - `new C` followed by a call of A's constructor on it skips C and B.
// - In C's constructor, a call of A's constructor on `this` skips B.
// - `new C` followed by a constructor call on it that does not resolve, as
//   when the called class is missing from the input, counts as skipping C, B
//   and A. So does a call that resolves to a constructor of a class that is
//   neither C nor an ancestor of C.
// External classes and classes missing from the input are never included. Nor
// is java.lang.Object, even when a test defines it as an app class: its
// constructor initializes no instance field.
UnorderedSet<const DexType*> gather_classes_with_skipped_constructors(
    const Scope& scope);

EligibleIfields gather_safely_inferable_ifield_candidates(
    const Scope& scope,
    const UnorderedSet<std::string>& allowlist_method_names);

} // namespace constant_propagation
