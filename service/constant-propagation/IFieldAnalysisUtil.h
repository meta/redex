/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConstantPropagationWholeProgramState.h"
#include "ConstructorAccesses.h"
#include "MethodUtil.h"

namespace constant_propagation {

// The instance fields that only constructors of their own class write, none
// of them excluded from optimization, whatever object they write them on.
// Static, external, volatile and kept fields are not included. A field's stores
// then all come from code that runs while some object of its class is under
// construction, which is what an aggregation of every store in the program
// needs. Code in a class that is not part of the app may get or put a field
// that a method handle pins, as through reflection, so the fields that the
// handles of `method_handle_pins` (those of the whole program) pin are not
// included either.
UnorderedSet<const DexField*> gather_ifields_written_only_by_constructors(
    const Scope& scope, const method::MethodHandlePins& method_handle_pins);

// The fields of gather_ifields_written_only_by_constructors that those
// constructors write only through the object under construction. No other code
// can change them, so a constructor still knows their values after `this`
// escapes, and their values in a constructor are the values of the object it
// constructs.
// `constructor_accesses` holds every constructor with code in `scope`; only
// the receivers of its stores matter, which do not depend on which
// constructors keep `this`.
UnorderedSet<const DexField*> gather_constructor_only_ifields(
    const Scope& scope,
    const local_pointers::ConstructorAccessesMap& constructor_accesses,
    const method::MethodHandlePins& method_handle_pins);

// The classes whose constructors may be skipped: a constructor call in `scope`
// may initialize an object of the class, or of a subclass, without running any
// constructor that the class declares. Accounts for L15: under its
// `relaxed_init_inline` option, the inliner may copy a constructor's body into
// its caller. The copied code may then call any superclass's constructor on
// the object.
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

// The fields of `candidate_ifields`, one of the sets above, whose values after
// construction may be inferred from the constructors and used wherever they are
// read: final fields, and non-final fields of classes with one constructor. Of
// the fields of a class with one constructor, it leaves out those that a method
// the constructor calls on `this` may read, and all of them if the constructor
// stores `this` into the heap.
EligibleIfields gather_safely_inferable_ifield_candidates(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph);

} // namespace constant_propagation
