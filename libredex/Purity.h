/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"
#include "MethodUtil.h"
#include <optional>

struct ConfigFiles;
class IRInstruction;

enum IROpcode : uint16_t;

enum class CseSpecialLocations : uintptr_t {
  GENERAL_MEMORY_BARRIER,
  ARRAY_COMPONENT_TYPE_INT,
  ARRAY_COMPONENT_TYPE_BYTE,
  ARRAY_COMPONENT_TYPE_CHAR,
  ARRAY_COMPONENT_TYPE_WIDE,
  ARRAY_COMPONENT_TYPE_SHORT,
  ARRAY_COMPONENT_TYPE_OBJECT,
  ARRAY_COMPONENT_TYPE_BOOLEAN,
  END
};

// A (tracked) location is either a special location, or a field.
// Stored in a union, special locations are effectively represented as illegal
// pointer values.
// The nullptr field and CseSpecialLocations::GENERAL_MEMORY_BARRIER are in
// effect aliases.
union CseLocation {
  explicit CseLocation(const DexField* f) : field(f) {}
  explicit CseLocation(CseSpecialLocations sl) : special_location(sl) {}
  bool has_field() { return special_location >= CseSpecialLocations::END; }
  const DexField* get_field() {
    always_assert(has_field());
    return field;
  }
  const DexField* field;
  CseSpecialLocations special_location;
};

inline bool operator==(const CseLocation& a, const CseLocation& b) {
  return a.field == b.field;
}

inline bool operator!=(const CseLocation& a, const CseLocation& b) {
  return !(a == b);
}

inline bool operator<(const CseLocation& a, const CseLocation& b) {
  if (a.special_location < CseSpecialLocations::END) {
    if (b.special_location < CseSpecialLocations::END) {
      return a.special_location < b.special_location;
    } else {
      return true;
    }
  }
  if (b.special_location < CseSpecialLocations::END) {
    return false;
  }
  return dexfields_comparator()(a.field, b.field);
}

struct CseLocationHasher {
  size_t operator()(const CseLocation& l) const { return (size_t)l.field; }
};

using CseUnorderedLocationSet = UnorderedSet<CseLocation, CseLocationHasher>;

std::ostream& operator<<(std::ostream&, const CseLocation&);
std::ostream& operator<<(std::ostream&, const CseUnorderedLocationSet&);

CseLocation get_field_location(IROpcode opcode, const DexField* field);
CseLocation get_field_location(IROpcode opcode, const DexFieldRef* field_ref);
CseLocation get_read_array_location(IROpcode opcode);
CseLocation get_read_location(const IRInstruction* insn);

/*
 * Pure methods...
 * - do not read or write mutable state...
 * - ... in a way that could be observed (by reading state or calling other
 *   methods); so we are actually talking about a notion of "observational
 *   purity" here
 * - are deterministic (and do not return newly allocated objects, unless object
 *                      identity should be truly irrelevant, such as in the case
 *                      of boxing certain values)
 * - may throw trivial exceptions such as null-pointer exception that
 *   generally shouldn't be caught, or return normally
 * - cannot be overridden: each is static, final or declared by a final class,
 *   so a call of one runs that method and no other. `Enum.toString` is not
 *   listed, since an enum, or one of its constants, may override it.
 *
 * If their outputs are not used, pure method invocations can be removed by DCE.
 * Relies on L05: such a removal drops their unchecked exceptions.
 * Redundant invocations with same incoming arguments can be eliminated by CSE.
 *
 * Note that this notion of pure methods is different from ProGuard's
 * notion of assumenosideeffects. The latter includes methods that may read
 * mutable state, as well as non-deterministic methods.
 *
 * Relies on L11: a listed method that reads a final field sees
 * the value its initializer stored.
 *
 * TODO: Derive this list with static analysis rather than hard-coding
 * it.
 */
UnorderedSet<DexMethodRef*> get_pure_methods();

/*
 * The calls that run no code of the app, and so, by the assumptions below, read
 * and write no static field of the app: calls all of whose possible targets are
 * methods of classes that are not part of the app. Relies on L02: Redex assumes
 * that such a method runs no app code, although it may call an app object's
 * `toString`, run another class's initializer, or, like `System.loadLibrary`,
 * run the app's native code (`JNI_OnLoad`). When analyzing a static
 * initializer, Redex also assumes that a method of a class that is not part of
 * the app does not itself read or write a static field of the app, whether
 * directly, through reflection, or through JNI. This does not apply to
 * the app's native methods, to calls that may dispatch to the app's methods, or
 * to calls that invoke a method handle. A class missing from the input counts
 * as a class that is not part of the app.
 * Relies on L10: such a class inherits no method of the app.
 *
 * The checks below are conservative: a call whose targets are all methods of
 * classes that are not part of the app may still count as running app code.
 * A call of a native method of the app, or one that invokes a method handle,
 * counts as running app code. Relies on L11: Redex assumes that no other
 * library call runs app code, or gets or puts an app field, through a method
 * handle that it is given. The targets of a
 * virtual or interface call are its callee and the callee's overrides in the
 * classes the receiver may be; the receiver's type is the class or interface
 * the call names. Unless the callee or its class is final, such a call counts
 * as possibly running app code when:
 * - the callee is an interface method, which a class created at run time, such
 *   as a `Proxy`, may implement;
 * - the receiver's type has no class definition: it is missing from the
 *   input, or, conservatively, it is an array type;
 * - the callee is `Object.equals`, `hashCode` or `toString` and the receiver's
 *   type is `Object`, `Proxy` or an interface: the receiver may be a `Proxy`,
 *   which routes these methods to its handler;
 * - the receiver's type is an interface or a class that is not part of the
 *   app, and a class of the app with a supertype missing from the input
 *   declares a non-abstract virtual method with the callee's name and proto:
 *   the missing supertype can hide that override from the graph, since L10
 *   lets a type missing from the input extend or implement types that are not
 *   part of the app; or
 * - `method_override_graph` links a non-abstract override of the callee in a
 *   class of the app that the receiver may be.
 * `method_override_graph` must cover the whole app: built from fewer classes,
 * it misses overrides such as an enum constant's `toString`, and a call that
 * may run one can be taken to run no app code. The constructor finds the
 * classes with a supertype missing from the input among all the classes
 * `g_redex` knows, not only those the graph covers. Only the methods a call
 * runs are classified here: the caller accounts for the class initializers the
 * call may start.
 */
class CallsRunningNoAppCode {
 public:
  explicit CallsRunningNoAppCode(
      const method_override_graph::Graph& method_override_graph);

  // Whether a call `op` of `method_ref`, which resolves to `callee` (null if
  // it does not resolve), runs no app code.
  bool contains(IROpcode op,
                const DexMethodRef* method_ref,
                const DexMethod* callee) const;

 private:
  const method_override_graph::Graph& m_method_override_graph;
  // The names and protos of the non-abstract virtual methods of the classes
  // of the app that have a supertype missing from the input.
  UnorderedMap<const DexString*, UnorderedSet<const DexProto*>>
      m_signatures_of_classes_with_missing_supertypes;
};

UnorderedSet<DexMethod*> get_immutable_getters(const Scope& scope);

struct LocationsAndDependencies {
  CseUnorderedLocationSet locations;
  UnorderedSet<const DexMethod*> dependencies;
};

// Values indicating what action should be taken for a method
enum class MethodOverrideAction {
  // Ignore this method definition, as it doesn't provide an implementation
  EXCLUDE,
  // The implementation of this method definition is unknown
  UNKNOWN,
  // Consider this method definition and its implementation
  INCLUDE,
};

// Determine what action to take for a method while traversing a base method
// and its overriding methods.
MethodOverrideAction get_base_or_overriding_method_action(
    const DexMethod* method,
    const UnorderedSet<const DexMethod*>* methods_to_ignore,
    bool ignore_methods_with_assumenosideeffects);

// Given a (base) method, iterate over all relevant (base + overriding)
// methods, including default methods of sub-interfaces, and run a handler
// method for each method that should be included in the analysis.
// Returns true if all invoked handlers returned true, and no method with an
// unknown implementation was encountered. A class can inherit a method from a
// type that is missing from the input. If a call of `method` may run such an
// inherited method, the inherited method counts as having an unknown
// implementation.
bool process_base_and_overriding_methods(
    const method_override_graph::Graph* method_override_graph,
    const DexMethod* method,
    const UnorderedSet<const DexMethod*>* methods_to_ignore,
    bool ignore_methods_with_assumenosideeffects,
    const std::function<bool(DexMethod*)>& handler_func);

// Given initial locations and dependencies for each method, compute the closure
// (union) of all such locations over all the stated dependencies, taking into
// account all overriding methods.
// When encountering unknown method implementations, the resulting map will have
// no entry for the relevant (base) methods.
// The return value indicates how many iterations the fixed-point computation
// required.
size_t compute_locations_closure(
    const Scope& scope,
    const method_override_graph::Graph* method_override_graph,
    const std::function<std::optional<LocationsAndDependencies>(DexMethod*)>&
        init_func,
    UnorderedMap<const DexMethod*, CseUnorderedLocationSet>* result);

// Compute all "conditionally pure" methods, i.e. methods which are pure except
// that they may read from a set of well-known locations (not including
// GENERAL_MEMORY_BARRIER). For each conditionally pure method, the returned
// map indicates the set of read locations.
// The return value indicates how many iterations the fixed-point computation
// required.
size_t compute_conditionally_pure_methods(
    const Scope& scope,
    const method_override_graph::Graph* method_override_graph,
    const method::ClInitHasNoSideEffectsPredicate& clinit_has_no_side_effects,
    const UnorderedSet<DexMethodRef*>& pure_methods,
    UnorderedMap<const DexMethod*, CseUnorderedLocationSet>* result);

// Compute all methods with no side effects, i.e. methods which do not mutate
// state and only call other methods which do not have side effects.
// Relies on L05: such a method may still throw an unchecked exception, yet a
// caller may remove a call of it whose result is unused. Relies on L33: a call
// of a method that an `-assumenosideeffects` rule matches, or that
// `pure_methods` lists, counts as having no side effects.
// The return value indicates how many iterations the fixed-point computation
// required.
size_t compute_no_side_effects_methods(
    const Scope& scope,
    const method_override_graph::Graph* method_override_graph,
    const method::ClInitHasNoSideEffectsPredicate& clinit_has_no_side_effects,
    const UnorderedSet<DexMethodRef*>& pure_methods,
    UnorderedSet<const DexMethod*>* result);

// Determines whether for a given (possibly abstract) method, there may be a
// method that effectively implements it. (If not, then that implies that no
// non-null instance of the method's class can ever exist.)
bool has_implementor(const method_override_graph::Graph* method_override_graph,
                     const DexMethod* method);
