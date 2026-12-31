/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConstantPropagationAnalysis.h"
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
// instruction onward (see keeps_final_value_from), that value may replace
// reads outside the constructor.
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
// know: an external or native method, an abstract method (except as described
// below), one that does not resolve or is excluded from optimization, or the
// target of an invoke-custom or invoke-polymorphic call. When the global option
// `relaxed_constructor_this_escape_check` (in `RedexContext`) is on, storing
// the object into one of its own fields, as in `this.self = this`, does not
// make every field count as read. This applies only when the target is
// definitely the object under construction and the field resolves to one that a
// class of the app declares; the check then follows the object through loads of
// that field. With the option on, a load of an unresolved field from the object
// may also yield the object, because Redex cannot rule out that the field holds
// it. Without the option, every store of the object into a field makes every
// field count as read. Either way, instructions in blocks that cannot be
// reached from a method's entry do not count as stores, throws, calls or
// returns of the object. In the methods it follows whose field reads are not
// exempt, Redex counts field reads even in unreachable blocks. In the
// constructor and every method it calls, a call is followed when its receiver
// or one of its arguments may hold the object. For a virtual or interface call,
// Redex considers the implementations that can run on the object's class and
// its subclasses; if an argument other than the receiver may hold the object,
// the receiver may be any object, so it also considers overrides in classes
// unrelated to the object's class. For direct, virtual, interface and super
// calls, Redex tests the receiver against the class that declares the resolved
// method or, if the call does not resolve, against the class named in the call.
// If the object cannot be an instance of that class, Redex rules it out as the
// receiver. Redex assumes that the receiver of an interface call implements the
// interface (jvm_rules.md). The object may be an instance of its class, a
// superclass, a known subclass, or an interface that the class definitions show
// one of these implements. If one of those superclasses is missing from the
// input, such as a missing `java.lang.Enum`, it may also be an instance of
// `Object` or of any class or interface that is not part of the app. If the
// object's class, a superclass or a known subclass implements an interface
// missing from the input, the object may also be the receiver of a call on a
// type that is missing from the input or is an external interface. That type is
// the class that declares the resolved method, or else the class the call
// names. A call of `Object`'s or `Enum`'s constructor reads no field and
// neither stores nor throws the object: `Object()` is empty, and `Enum(String,
// int)` calls `Object()` and sets only `name` and `ordinal`
// (`method::is_platform_ctor_only_initializing_own_fields`). The field reads in
// the code of a method named in `allowlist_method_names` are ignored;
// everything else it does is checked as for any other method, so a name never
// exempts a method that Redex has no code for or that is excluded from
// optimization.
// For a virtual call to an abstract method of an app class other than an
// interface, Redex skips the abstract declaration and checks the other methods
// the call may run if two conditions hold. First, the abstract method is not
// excluded from optimization. Second, for every non-abstract app subclass of
// the abstract method's class, the nearest virtual method with the same name
// and prototype in that subclass or a superclass has code, is not excluded from
// optimization and, if the abstract method is package-private, is in the
// abstract method's package. Otherwise the declaration counts as unknown code.
// An abstract interface method always counts as unknown code: the runtime can
// implement an interface without an app class, as a proxy does. `scope` must
// hold every app class: the check finds those subclasses from it. The check
// assumes that no external class extends an app class. It relies on L10
// (specbreaker.md): no type missing from the input extends one either.
InferableIfields gather_inferable_ifields(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph);

// The fields of gather_inferable_ifields with no entry in `observed_from`,
// for a consumer that does not check where the constructor keeps a field's
// value. Only classes with one constructor are
// checked: the final fields of a class with several constructors are
// included unchecked. `scope` must hold every app class: the early-read
// check concludes from it which classes may implement an abstract method.
EligibleIfields gather_safely_inferable_ifield_candidates(
    const Scope& scope,
    const UnorderedSet<const DexField*>& candidate_ifields,
    const UnorderedSet<std::string>& allowlist_method_names,
    const method_override_graph::Graph& method_override_graph);

// Whether `final_value`, the value of `field` at the end of construction,
// covers every value that `intra_cp` allows for `field` wherever other code
// may read it, that is, whether `final_value` allows each of those values.
// The checked points are every point of the class's only constructor that may
// run at or after an instruction of `observed_from` (see
// InferableIfields::observed_from). `intra_cp` has analyzed that constructor,
// whose CFG is `cfg`. With a constant `final_value`, each checked point must
// hold that constant or be unreachable.
//
// `field` must be one of the fields of gather_constructor_only_ifields: only
// its class's constructor stores it, and only on `this`, so code that reads it
// sees its value at one of those points or at a normal return, whose value
// `final_value` covers by definition. If the object escapes, other code may
// read the field after the constructor throws. At a throwing instruction in the
// checked region, `final_value` must cover the field value just before the
// instruction. This holds even if the path is absent from the exit state or
// `intra_cp` proves the instruction always throws. A read on another thread
// that races with the constructor may, under the Java memory model, return the
// field's default or a value that a later store in the constructor replaced.
// Relies on L17 (specbreaker.md): for a field that only its class's single
// constructor sets, a racing read does not see a store overwritten before the
// first point where another thread could get the object or code outside the
// constructor could read the field. If neither can happen before the
// constructor returns normally, that point is the normal return. A store at or
// after that point can write an overwritten value again, so a racing read may
// still see that value. Apart from the long and double case below, a racing
// read therefore sees a value that the field holds at a normal return or at a
// checked point. At a point that no store reaches, that value is the field's
// default. When this check passes, `final_value` covers all those values. A
// racing read of a non-volatile long or double field can also take the high 32
// bits from one of those values and the low 32 bits from another (JLS 17.7).
// WholeProgramState::get_field_value includes those mixed values in its answer
// without changing the values recorded for the field (see
// SignedConstantDomain::close_under_word_tearing). The check is meant only for
// fields of classes with one constructor, the fields for which L17 states this
// assumption.
bool keeps_final_value_from(const cfg::ControlFlowGraph& cfg,
                            const intraprocedural::FixpointIterator& intra_cp,
                            const DexField* field,
                            const ObservedFrom& observed_from,
                            const ConstantValue& final_value);

} // namespace constant_propagation
