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

// The instructions of a constructor at or after which code may read a field,
// in no particular order; see InferableIfields::observed_from.
using ObservedFrom = std::vector<const IRInstruction*>;

// The fields of `candidate_ifields`, one of the sets above, whose values after
// construction may be inferred from the constructors: final fields, and
// non-final fields of classes with at most one constructor. For a class with
// exactly one constructor, check the instructions that `observed_from` lists
// for the field. If the field keeps its end value from every listed
// instruction onward, that value may replace reads outside the constructor.
struct InferableIfields {
  EligibleIfields fields;
  // The fields in `fields` that the analysis counts as possibly read by other
  // code before their class's only constructor returns. Each maps to the
  // constructor instructions at or after which such a read may happen. A call
  // is listed for the fields counted as read by the methods it may call,
  // directly or through further calls. An instruction is listed for every
  // field of its class in `fields` when it or one of those methods may give
  // the object under construction to code the analysis does not follow. The
  // analysis assumes such code may read any field. The comment on
  // gather_inferable_ifields says which stores, throws and calls count as
  // giving the object away. Only fields of classes with one constructor are
  // checked; final fields of other classes in `fields` are not.
  UnorderedMap<DexField*, ObservedFrom> observed_from;
};

// Returns InferableIfields for `candidate_ifields`: the inferable fields and,
// in observed_from, the constructor instructions from which other code may read
// each one. If a constructor instruction or one of its callees may give the
// object to code that the analysis does not follow, every field counts as
// possibly read from that instruction onward. Storing the object into a field
// or array, including as an element of a filled-new-array, or throwing it,
// counts as giving it to such code, also when the
// value is a call result that may be the object or an array that holds it. So
// does a call that may pass the object to a method whose code Redex does not
// know: an external, native or abstract method, one that does not resolve or is
// excluded from optimization, or the target of an invoke-custom or
// invoke-polymorphic call. In methods called by the constructor, Redex tracks
// values only to find stores and throws of the object, and assumes that each
// parameter, including the receiver, may hold the object if its declared type
// allows it. It checks a call when a parameter type at the call site could hold
// the object, directly or inside an array. It also checks a direct, virtual,
// interface or super call when the object may be an instance of the class that
// declares the resolved method or, if the call does not resolve, of the class
// it names. The object may be an instance of its class, a superclass, a known
// subclass, or an interface that the class definitions show one of these
// implements. If one of those superclasses is missing from the input, such as a
// missing `java.lang.Enum`, it may also be an instance of `Object` or of any
// class or interface that is not part of the app. If the object's class, a
// superclass or a known subclass implements an interface missing from the
// input, the object may also be the receiver of a call on a type that is
// missing from the input or is an external interface. That type is the class
// that declares the resolved method, or else the class the call names. A type
// could hold the object if the object may be an instance of it, if it is
// missing from the input, or if it is an interface (the verifier accepts any
// reference where an interface is expected). A call of `Object`'s or `Enum`'s
// constructor reads no field and neither stores nor throws the object:
// `Object()` is empty, and `Enum(String, int)` calls `Object()` and sets only
// `name` and `ordinal`
// (`method::is_platform_ctor_only_initializing_own_fields`). The field reads in
// the code of a method named in `allowlist_method_names` are ignored;
// everything else it does is checked as for any other method, so a name never
// exempts a method that Redex has no code for or that is excluded from
// optimization.
InferableIfields gather_inferable_ifields(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph);

// The fields of gather_inferable_ifields with no entry in `observed_from`,
// for a consumer that does not check where the constructor keeps a field's
// value. Only classes with one constructor are
// checked: the final fields of a class with several constructors are
// included unchecked.
EligibleIfields gather_safely_inferable_ifield_candidates(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph);

} // namespace constant_propagation
