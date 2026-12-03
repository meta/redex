/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <boost/functional/hash.hpp>
#include <mutex>
#include <type_traits>
#include <vector>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "DexMethodHandle.h"
#include "Gatherable.h"
#include "IRInstruction.h"
#include "Show.h"
#include "TypeUtil.h"

struct SubtypeMaps;

/*
 * What the resolver returns (`resolve_method`, `resolve_virtual`,
 * `resolve_super`, `resolve_direct`, `resolve_static`, `resolve_invoke_method`;
 * the `*_deprecated` variants keep their older behavior until their callers
 * move):
 *
 * - The method definition, internal or external, that the method reference
 *   resolves to. For a Virtual or Super search that reaches interface methods,
 *   the one runtime selection picks (JVMS 5.4.6). It can be abstract. For a
 *   virtual call, overrides may run instead.
 * - For an Any search, the first vmethod or dmethod of the class chain; no
 *   interfaces are searched, and no invoke resolves this way.
 * - For an Interface search, the first match of a depth-first walk of the
 *   interface and its superinterfaces, skipping undefined ones, and never a
 *   method of java.lang.Object: looked up through `Comparable`, `hashCode()`
 *   resolves to nullptr. Which method an invoke-interface runs is decided by
 *   the receiver's class.
 * - nullptr when the resolver cannot determine that method from the input:
 *   there is none, several default methods are equally specific (the call
 *   throws an IncompatibleClassChangeError), or an undefined type could change
 *   the answer. For example, with `class C implements Known, Missing {}`,
 *   `Missing` could declare `m()` itself, as a default method that conflicts
 *   with `Known.m()`, so `C.m()` resolves to nullptr.
 *
 * Because nullptr also covers targets the input leaves open, callers must not
 * read it as "no such method". Nor is such a call external unless the class the
 * method reference names is not internal (see `is_external_call`). Code that
 * needs every method a call may run visits what `PossibleCallTargets` lists for
 * a call that does not resolve, or treats the call as calling unknown code. A
 * pass that changes a method's name, prototype or staticness leaves alone the
 * methods such calls may run
 * (`method::gather_possible_targets_of_unknown_calls`).
 *
 * An invoke-direct (a Direct search) has no dispatch: its reference resolves
 * to the instance method it names in the class it names, a constructor, a
 * private method or, by IR convention, any instance method that Redex invokes
 * without dispatch (the inliner turns some invoke-supers into such calls). A
 * reference to a method that class does not declare resolves to nullptr.
 *
 * An invoke-super (a Super search with its caller) resolves a reference to an
 * interface method in that interface, and a reference to a class method
 * virtually from the caller's superclass, whatever class the reference names:
 * the resolver checks neither that the caller extends that class nor that the
 * class declares or inherits the method, where the runtime throws. A
 * transformation must keep an invoke-super of an interface method naming a
 * direct superinterface of the caller (JVMS 4.9.2, `I.super.m()`).
 *
 * A class chain without java.lang.Object is incomplete: a search that reaches
 * its end returns nullptr. App inputs have it; tests that build hierarchies by
 * hand need `create_object_class()`. Inputs are linkable: redex-all and the
 * tools reject the hierarchies that `ClassChecker.h` lists.
 *
 * Of the calls that throw an IncompatibleClassChangeError because separately
 * compiled classes no longer fit together, an invoke-interface whose reference
 * names a class resolves to nullptr, unless the reference is already the
 * definition of the class method, and an invoke-virtual whose reference names
 * an interface resolves as if the interface were a class. The resolver does
 * not model the others, such as a static or private method hiding an
 * inherited one: through a subclass it resolves them as if the hiding method
 * were absent, and through the hiding method's own class to the hiding method.
 *
 * After `ResolveRefsPass` (property `NoResolvablePureRefs`), a non-super method
 * reference that resolves is its own definition, and an invoke-virtual that
 * resolves only to an interface method has become an invoke-interface.
 * Resolution then still matters for invoke-super, for references that
 * `ResolveRefsPass` leaves alone (e.g. external methods missing from the
 * minimum SDK, or undefined types), and for lookups through another class,
 * such as an inferred receiver type.
 *
 * `find_top_impl` and `find_top_intf_impl` answer structural questions about
 * the known hierarchy instead; their nullptr means "not in the known chain".
 */

/**
 * Type of search to perform.
 * These flags direct the way lookup if performed up the hierarchy more than
 * the type of method to resolve.
 * Specifically, Direct and Static both look into the dmethods list, however
 * Static searches up the hierarchy whereas Direct only searches into the given
 * class.
 * In a sense they roughly match the opcode and the Dalvik resolution
 * semantic rather than the type of methods.
 */
enum class MethodSearch {
  Direct, // invoke-direct: the named class only, no dispatch (see above)
  Static, // invoke-static: dmethods in class and up the hierarchy
  Virtual, // invoke-virtual: vmethods in class and up the hierarchy
  Super, // invoke-super: vmethods up the hierarchy
  Any, // any method (vmethods or dmethods) in class and up the hierarchy
       // but not interfaces
  Interface, // invoke-interface: first match in the interface graph (see
             // above)
  InterfaceVirtual // invoke-virtual but the final resolved method is interface
                   // method. Fallback to interface search when virtual search
                   // failed.
                   // This is added because we don't have Miranda methods in
                   // Redex but this case exists:
                   // Interface a { something(); }
                   // class b implements a {}
                   // class c extends b { something(){} }
                   // ... invoke-virtual b.something() ...
                   // MethodSearch::Virtual will return nullptr. So we added
                   // MethodSearch::InterfaceVirtual that can resolve to
                   // a.something()
};

struct MethodRefCacheKey {
  DexMethodRef* method;
  MethodSearch search;

  bool operator==(const MethodRefCacheKey& other) const {
    return method == other.method && search == other.search;
  }
};

struct MethodRefCacheKeyHash {
  std::size_t operator()(const MethodRefCacheKey& key) const {
    std::size_t seed = 0;
    boost::hash_combine(seed, key.method);
    boost::hash_combine(
        seed, static_cast<std::underlying_type_t<MethodSearch>>(key.search));
    return seed;
  }
};

using MethodRefCache =
    UnorderedMap<MethodRefCacheKey, DexMethod*, MethodRefCacheKeyHash>;

using ConcurrentMethodRefCache = InsertOnlyConcurrentMap<MethodRefCacheKey,
                                                         DexMethod*,
                                                         MethodRefCacheKeyHash>;

/**
 * Helper to map an opcode to a MethodSearch rule.
 */
inline MethodSearch opcode_to_search(const IROpcode opcode) {
  always_assert(opcode::is_a_method_invoke(opcode));
  switch (opcode) {
  case OPCODE_INVOKE_DIRECT:
    return MethodSearch::Direct;
  case OPCODE_INVOKE_STATIC:
    return MethodSearch::Static;
  case OPCODE_INVOKE_VIRTUAL:
    return MethodSearch::Virtual;
  case OPCODE_INVOKE_SUPER:
    return MethodSearch::Super;
  case OPCODE_INVOKE_INTERFACE:
    return MethodSearch::Interface;
  default:
    return MethodSearch::Any;
  }
}

/**
 * Helper to map an opcode to a MethodSearch rule.
 */
inline MethodSearch opcode_to_search(const IRInstruction* insn) {
  return opcode_to_search(insn->opcode());
}

/**
 * The instruction that calling `method_handle` acts like: the invoke it
 * performs, or the field get or put (`OPCODE_SGET`, `OPCODE_SPUT`,
 * `OPCODE_IGET` or `OPCODE_IPUT`). An invoke-direct handle of a method that
 * is not private is `OPCODE_INVOKE_SUPER`, the kind ART gives it: its call does
 * not dispatch virtually, and what it runs depends on the class of the code
 * that holds it, though not the way an invoke-super's target does (see
 * `resolve_method_handle`).
 */
inline IROpcode method_handle_opcode(const DexMethodHandle* method_handle) {
  switch (method_handle->type()) {
  case METHOD_HANDLE_TYPE_STATIC_PUT:
    return OPCODE_SPUT;
  case METHOD_HANDLE_TYPE_STATIC_GET:
    return OPCODE_SGET;
  case METHOD_HANDLE_TYPE_INSTANCE_PUT:
    return OPCODE_IPUT;
  case METHOD_HANDLE_TYPE_INSTANCE_GET:
    return OPCODE_IGET;
  case METHOD_HANDLE_TYPE_INVOKE_STATIC:
    return OPCODE_INVOKE_STATIC;
  case METHOD_HANDLE_TYPE_INVOKE_INSTANCE:
    return OPCODE_INVOKE_VIRTUAL;
  case METHOD_HANDLE_TYPE_INVOKE_CONSTRUCTOR:
    return OPCODE_INVOKE_DIRECT;
  case METHOD_HANDLE_TYPE_INVOKE_DIRECT: {
    const auto* target = method_handle->methodref()->as_def();
    return (target != nullptr && is_private(target)) ? OPCODE_INVOKE_DIRECT
                                                     : OPCODE_INVOKE_SUPER;
  }
  case METHOD_HANDLE_TYPE_INVOKE_INTERFACE:
    return OPCODE_INVOKE_INTERFACE;
  }
  // DexIdx rejects any other type when it reads a method handle.
  not_reached_log("Unknown MethodHandleType %d", method_handle->type());
}

/**
 * Calls `f(handle)` for every method handle that `insn` holds: the one that
 * const-method-handle loads, and those among the bootstrap method and
 * arguments of a call site.
 */
template <typename Fn>
void for_each_method_handle(const IRInstruction* insn, Fn&& f) {
  if (insn->has_methodhandle()) {
    f(insn->get_methodhandle());
  } else if (insn->has_callsite()) {
    std::vector<DexMethodHandle*> method_handles;
    insn->get_callsite()->gather_methodhandles(method_handles);
    for (const auto* method_handle : method_handles) {
      f(method_handle);
    }
  }
}

/**
 * Calls `f(opcode, method_ref, method_handle)` for every call that `insn`
 * makes: its own if it is an invoke, with a null `method_handle`, and the call
 * that each method handle it holds makes. `opcode` is the invoke whose rules
 * the call follows; `resolve_method_handle` gives the method that a handle's
 * call runs.
 */
template <typename Fn>
void for_each_invoke(const IRInstruction* insn, Fn&& f) {
  if (opcode::is_a_method_invoke(insn->opcode())) {
    f(insn->opcode(), insn->get_method(),
      static_cast<const DexMethodHandle*>(nullptr));
  }
  for_each_method_handle(insn, [&](const DexMethodHandle* method_handle) {
    auto opcode = method_handle_opcode(method_handle);
    if (opcode::is_a_method_invoke(opcode)) {
      f(opcode, method_handle->methodref(), method_handle);
    }
  });
}

/**
 * Whether what `insn` does depends on the class of the method that holds it
 * itself, not only on that class's superclass, beyond access checks: a call by
 * a method handle it holds that resolves like invoke-super, which runs the
 * implementation that class has (see `resolve_method_handle`), or an
 * `invoke-custom`, whose bootstrap method receives a `MethodHandles.Lookup` in
 * that class. Moving it to a method of another class can change what it does
 * even when that class has the same superclass.
 */
inline bool depends_on_holder_class_beyond_superclass(
    const IRInstruction* insn) {
  if (opcode::is_invoke_custom(insn->opcode())) {
    return true;
  }
  bool result = false;
  for_each_method_handle(insn, [&](const DexMethodHandle* method_handle) {
    result =
        result || method_handle_opcode(method_handle) == OPCODE_INVOKE_SUPER;
  });
  return result;
}

/**
 * Whether what `insn` does depends on the class of the method that holds it,
 * beyond access checks, so that moving it to a method of another class can
 * change what it does: an invoke-super, whose target ART finds from that
 * class's superclass, or an instruction that
 * `depends_on_holder_class_beyond_superclass`.
 */
inline bool depends_on_holder_class(const IRInstruction* insn) {
  return insn->opcode() == OPCODE_INVOKE_SUPER ||
         depends_on_holder_class_beyond_superclass(insn);
}

/**
 * Calls `f(opcode, field_ref, method_handle)` for every field that `insn` reads
 * or writes: its own if it is a field instruction, with a null
 * `method_handle`, and the field that each method handle it holds gets or
 * puts. `opcode` is the field instruction whose rules the access follows.
 */
template <typename Fn>
void for_each_field_access(const IRInstruction* insn, Fn&& f) {
  if (insn->has_field()) {
    f(insn->opcode(), insn->get_field(),
      static_cast<const DexMethodHandle*>(nullptr));
  }
  for_each_method_handle(insn, [&](const DexMethodHandle* method_handle) {
    auto opcode = method_handle_opcode(method_handle);
    if (!opcode::is_a_method_invoke(opcode)) {
      f(opcode, method_handle->fieldref(), method_handle);
    }
  });
}

/**
 * Calls `f(type)` for every type that `insn` names inside a method handle, a
 * call site or a prototype: the classes and the field types or prototypes of
 * the members that its method handles name, the prototypes of its call site
 * and of its method types, and the Class constants among its call site's
 * bootstrap arguments; for invoke-polymorphic, its call-site prototype and the
 * signature-polymorphic method it calls. A pass that rewrites the type, field
 * and method operands of instructions does not rewrite these. An array type is
 * reported as is.
 */
template <typename Fn>
void for_each_indirectly_named_type(const IRInstruction* insn, Fn&& f) {
  if (!insn->has_methodhandle() && !insn->has_callsite() &&
      !insn->has_proto() && !insn->has_signature_polymorphic()) {
    return;
  }
  std::vector<const DexType*> types;
  insn->gather_types(types);
  for (const auto* type : types) {
    f(type);
  }
}

/**
 * Calls `f(type)` for every type that `value`, such as a static field value or
 * an annotation, names inside a method handle or a method type, including in
 * nested arrays and annotations: the classes and the field types or prototypes
 * of the members that its method handles name, and the prototypes of its
 * method types. As with an instruction's method handles and method types, a
 * pass that rewrites type, field and method references does not rewrite these.
 * An array type is reported as is.
 */
template <typename Fn>
void for_each_indirectly_named_type(const Gatherable& value, Fn&& f) {
  std::vector<const DexType*> types;
  std::vector<DexMethodHandle*> method_handles;
  value.gather_methodhandles(method_handles);
  for (const auto* method_handle : method_handles) {
    std::vector<DexMethodRef*> methods;
    method_handle->gather_methods(methods);
    for (const auto* method : methods) {
      method->gather_types_shallow(types);
    }
    std::vector<DexFieldRef*> fields;
    method_handle->gather_fields(fields);
    for (const auto* field : fields) {
      field->gather_types_shallow(types);
    }
  }
  std::vector<DexProto*> method_types;
  value.gather_protos(method_types);
  for (const auto* method_type : method_types) {
    method_type->gather_types(types);
  }
  for (const auto* type : types) {
    f(type);
  }
}

/**
 * Calls `f(type)` for every type that `insn` names other than as part of a
 * method or field reference: its type operand, the types of its prototype (the
 * method type of const-method-type, the call-site prototype of
 * invoke-polymorphic), and the types of its call site's method type and of the
 * Class and method type constants among the call site's bootstrap arguments.
 * The methods and fields that `insn` calls and accesses are what
 * `for_each_invoke` and `for_each_field_access` report. Unlike
 * `for_each_indirectly_named_type`, this leaves out the types of the members
 * that method handles name, and includes type operands.
 */
template <typename Fn>
void for_each_named_type(const IRInstruction* insn, Fn&& f) {
  std::vector<const DexType*> types;
  if (insn->has_type()) {
    types.push_back(insn->get_type());
  } else if (insn->has_callsite()) {
    insn->get_callsite()->gather_types(types);
  } else {
    std::vector<DexProto*> protos;
    insn->gather_protos(protos);
    for (const auto* proto : protos) {
      proto->gather_types(types);
    }
  }
  for (const auto* type : types) {
    f(type);
  }
}

/**
 * Given a scope defined by DexClass, a name and a proto look for a method
 * definition in scope.
 * The lookup is performed according to the search rules specified via
 * MethodSearch.
 */
DexMethod* resolve_method_deprecated(const DexClass*,
                                     const DexString*,
                                     const DexProto*,
                                     MethodSearch search = MethodSearch::Any,
                                     const DexMethod* caller = nullptr);

/**
 * The method a `search` from class `cls` finds, as for a reference to `cls`
 * (see the top of this file), but without the shortcut for a reference that is
 * already a definition. For a lookup through another class, such as an
 * inferred receiver type, pass Interface for an interface and Virtual for a
 * class: an Interface search of a class returns nullptr.
 */
DexMethod* resolve_method(const DexClass* cls,
                          const DexString*,
                          const DexProto*,
                          MethodSearch search = MethodSearch::Any,
                          const DexMethod* caller = nullptr);

/**
 * Given a scope defined by DexClass, a name and a proto look for a vmethod
 * definition in scope.
 */
inline DexMethod* resolve_virtual_deprecated(const DexClass* cls,
                                             const DexString* name,
                                             const DexProto* proto) {
  return resolve_method_deprecated(cls, name, proto, MethodSearch::Virtual);
}

inline DexMethod* resolve_virtual(const DexClass* cls,
                                  const DexString* name,
                                  const DexProto* proto) {
  return resolve_method(cls, name, proto, MethodSearch::Virtual);
}

/**
 * Given a scope defined by DexClass, a name and a proto look for a vmethod
 * definition in scope.
 */
inline DexMethod* resolve_super_deprecated(const DexClass* cls,
                                           const DexString* name,
                                           const DexProto* proto,
                                           const DexMethod* caller) {
  return resolve_method_deprecated(cls, name, proto, MethodSearch::Super,
                                   caller);
}

inline DexMethod* resolve_super(const DexClass* cls,
                                const DexString* name,
                                const DexProto* proto,
                                const DexMethod* caller) {
  return resolve_method(cls, name, proto, MethodSearch::Super, caller);
}

/**
 * Given a scope defined by DexClass, a name and a proto look for a dmethod
 * definition in class only.
 */
inline DexMethod* resolve_direct_deprecated(const DexClass* cls,
                                            const DexString* name,
                                            const DexProto* proto) {
  return resolve_method_deprecated(cls, name, proto, MethodSearch::Direct);
}

inline DexMethod* resolve_direct(const DexClass* cls,
                                 const DexString* name,
                                 const DexProto* proto) {
  return resolve_method(cls, name, proto, MethodSearch::Direct);
}

/**
 * Given a scope defined by DexClass, a name and a proto look for a dmethod
 * definition in scope.
 */
inline DexMethod* resolve_static_deprecated(const DexClass* cls,
                                            const DexString* name,
                                            const DexProto* proto) {
  return resolve_method_deprecated(cls, name, proto, MethodSearch::Static);
}

inline DexMethod* resolve_static(const DexClass* cls,
                                 const DexString* name,
                                 const DexProto* proto) {
  return resolve_method(cls, name, proto, MethodSearch::Static);
}

/**
 * Given a scope defined by DexClass, a name and a proto look for a vmethod
 * definition in the scope defined by the interface.
 */
inline DexMethod* resolve_interface_method_deprecated(const DexClass* cls,
                                                      const DexString* name,
                                                      const DexProto* proto) {
  return resolve_method_deprecated(cls, name, proto, MethodSearch::Interface);
}

inline DexMethod* resolve_interface_method(const DexClass* cls,
                                           const DexString* name,
                                           const DexProto* proto) {
  return resolve_method(cls, name, proto, MethodSearch::Interface);
}

/**
 * Resolve a method to its definition, as described at the top of this file.
 *
 * - A Super search needs the `caller` argument. Without it, it is a Virtual
 * search from the class the reference names, and a reference that is already a
 * definition resolves to itself, so its answer can differ from the method that
 * the invoke-super runs (T132919742).
 *
 * - When this is used to search for any invoke other than invoke-super, if the
 * method is already a definition return itself.
 *
 * - If the type the method belongs to is unknown return nullptr.
 */
DexMethod* resolve_method_deprecated(DexMethodRef* method,
                                     MethodSearch search,
                                     const DexMethod* caller = nullptr);
DexMethod* resolve_method(DexMethodRef* method,
                          MethodSearch search,
                          const DexMethod* caller = nullptr);

/**
 * Resolve a method as the overload without a cache does, and cache the mapping.
 * A Super search is not cached, as its answer depends on `caller`.
 * This method takes a cache from refs to defs and populate it
 * to help speed up resolution.
 * When walking all the opcodes this method performs better avoiding lookup
 * of refs that had been resolved already.
 * Clients are responsible for the lifetime of the cache.
 *
 * Note that the cache is not thread-safe.
 */
DexMethod* resolve_method_deprecated(DexMethodRef* method,
                                     MethodSearch search,
                                     MethodRefCache& ref_cache,
                                     const DexMethod* caller = nullptr);
DexMethod* resolve_method(DexMethodRef* method,
                          MethodSearch search,
                          MethodRefCache& ref_cache,
                          const DexMethod* caller = nullptr);
/**
 * Resolve a method and cache the mapping. This method has the same behavior as
 * the other resolve_method with a cache, but this method is thread-safe.
 */
DexMethod* resolve_method_deprecated(
    DexMethodRef* method,
    MethodSearch search,
    ConcurrentMethodRefCache& concurrent_ref_cache,
    const DexMethod* caller = nullptr);

DexMethod* resolve_method(DexMethodRef* method,
                          MethodSearch search,
                          ConcurrentMethodRefCache& concurrent_ref_cache,
                          const DexMethod* caller = nullptr);

/**
 * Resolve the method of an invoke instruction. Note that there are some
 * invoke-virtual call on methods whose def are actually in interface. Thus, for
 * an invoke-virtual, it first tries MethodSearch::Virtual, and then
 * MethodSearch::InterfaceVirtual.
 */
DexMethod* resolve_invoke_method_deprecated(
    const IRInstruction* insn,
    const DexMethod* caller = nullptr,
    bool* resolved_virtual_to_interface = nullptr);

// Resolves `callee_ref` as an invoke instruction with `opcode` would.
DexMethod* resolve_invoke_method_deprecated(
    IROpcode opcode,
    DexMethodRef* callee_ref,
    const DexMethod* caller = nullptr,
    bool* resolved_virtual_to_interface = nullptr);

DexMethod* resolve_invoke_method(const IRInstruction* insn,
                                 const DexMethod* caller = nullptr,
                                 bool* resolved_virtual_to_interface = nullptr);

// Resolves `callee_ref` as an invoke instruction with `opcode` would.
DexMethod* resolve_invoke_method(IROpcode opcode,
                                 DexMethodRef* callee_ref,
                                 const DexMethod* caller = nullptr,
                                 bool* resolved_virtual_to_interface = nullptr);

/**
 * The method that calling `method_handle` from code in `caller` runs, or
 * nullptr when the handle gets or puts a field, the method is unknown, or the
 * handle's kind does not match the class (an invoke-interface handle of a
 * class method, an invoke-instance handle of an interface method).
 *
 * ART calls an invoke-direct handle of a method that is not private without
 * virtual dispatch, but which method it runs differs by version. It resolves
 * the named method and takes the implementation that the caller's class has,
 * which Android 9 runs. Android 10 and later run that implementation only when
 * the named class declares it, and otherwise the method at its vtable index in
 * the named class's superclass. For example, for an invoke-direct handle of
 * `A.m` held by `C extends B extends A`, where `B` overrides `m`, Android 9
 * runs `B.m` and Android 10 and later run what `A`'s superclass has at that
 * index, while an invoke-super of `A.m` from `C` would run `B.m` and the
 * JVM would run `A.m`. Such a handle resolves here only where the versions
 * agree: to the caller's implementation when the named class declares it or
 * inherits it from its superclass, and otherwise to nullptr. It resolves to
 * nullptr as well where a package-private method of that name and prototype
 * may keep a method of another package from taking over its vtable slot, as
 * a package-private `p.B.m` does for `q.C.m` in `p.D extends q.C extends p.B`:
 * the slot then need not hold the method that a search by name finds.
 */
DexMethod* resolve_method_handle(const DexMethodHandle* method_handle,
                                 const DexMethod* caller);

/**
 * Every method that calling `method_handle` from code in `caller` can run as
 * its resolved method on some version of ART: the result of
 * `resolve_method_handle` when it has one. For an invoke-direct handle of a
 * method that is not private on whose target ART versions disagree, these are
 * the implementation in the caller's class, which Android 9 runs, and the
 * implementation in the named class's superclass, which Android 10 and later
 * run; when that superclass has none, Android 10 and later read a vtable entry
 * that does not belong to the method, which no method here stands for. Where
 * a package-private method may make the slots differ from what a search by
 * name finds (see `resolve_method_handle`), these are every virtual method of
 * that name and prototype that the caller's class, the named class's
 * superclass or their superclasses declare.
 */
std::vector<DexMethod*> resolve_method_handle_callees(
    const DexMethodHandle* method_handle, const DexMethod* caller);

/**
 * The method that a call from code in `caller` resolves to, which ART checks
 * access to: for an invoke (null `method_handle`), the method that
 * `method_ref` names, found by `search`; for the call that `method_handle`
 * makes, the method that the handle names, found as the handle's kind finds
 * it. For an invoke-direct handle of a method that is not private, that is the
 * method that the named class has by that name and prototype, which need not
 * be a method the handle runs (see `resolve_method_handle_callees`).
 */
DexMethod* resolve_call(MethodSearch search,
                        DexMethodRef* method_ref,
                        const DexMethodHandle* method_handle,
                        const DexMethod* caller);

/**
 * The method that an invoke-super of `method_ref`, or a method handle that
 * calls like one, names: found in the named interface or class, as its kind
 * requires. ART checks access to it, and a reference keeps its name, but the
 * call can run another method (see `resolve_method_handle_callees`).
 */
DexMethod* resolve_super_reference(DexMethodRef* method_ref);

/**
 * `resolve_call` for an invoke with `opcode` or a call that a method handle
 * makes, which `for_each_invoke` reports.
 */
inline DexMethod* resolve_call(IROpcode opcode,
                               DexMethodRef* method_ref,
                               const DexMethodHandle* method_handle,
                               const DexMethod* caller) {
  return resolve_call(opcode_to_search(opcode), method_ref, method_handle,
                      caller);
}

DexMethod* resolve_invoke_method_deprecated(
    const IRInstruction* insn,
    MethodRefCache& ref_cache,
    const DexMethod* caller = nullptr,
    bool* resolved_virtual_to_interface = nullptr);

DexMethod* resolve_invoke_method(const IRInstruction* insn,
                                 MethodRefCache& ref_cache,
                                 const DexMethod* caller = nullptr,
                                 bool* resolved_virtual_to_interface = nullptr);

/**
 * Whether a call to `ref`, which resolves to `resolved` (nullptr if it does not
 * resolve), is an external call: `resolved` is external, or the call does not
 * resolve and the class `ref` names is not internal (no definition, or
 * external), so its target is above that class, and external classes cannot
 * extend internal ones. A virtual call may still dispatch to an internal
 * override.
 */
bool is_external_call(const DexMethodRef* ref, const DexMethod* resolved);

/**
 * For analyses that collect the methods calls may run, e.g. to find methods
 * that nothing calls. `for_each` visits the method a call resolves to with
 * `search`, or, when the target of a Virtual, Interface or Super search is
 * unknown (`resolved` is nullptr), every virtual method in the scope with the
 * call's name and proto that the call may run: a type without a definition may
 * make any of them the target, or let the call dispatch to one in a subclass. A
 * type missing from the input is not a subtype of a program type, so the call
 * runs on an instance of a known subtype of the class the reference names, or,
 * when that class is outside the program, possibly of a class with a supertype
 * without a definition, which may itself be a subtype of that class. Only
 * methods that such a class declares or inherits are visited. For a Super
 * search they are a superset: they include overrides below the named class,
 * which an invoke-super never runs. MethodOverrideGraph does not list these
 * methods: it knows overrides only through defined supertypes. A Direct
 * or Static call does not dispatch, so one with an unknown target runs no
 * method of the program: the method is missing, or declared in a class outside
 * the program. Nor does a call through an array type, which runs a method of
 * java.lang.Object. Thread-safe.
 */
class PossibleCallTargets {
 public:
  // It reads `scope` lazily, on the first `for_each` whose call has an unknown
  // virtual, interface or super target, so `scope` must outlive it; a
  // temporary scope is rejected.
  explicit PossibleCallTargets(const std::vector<DexClass*>& scope)
      : m_scope(scope) {}
  explicit PossibleCallTargets(std::vector<DexClass*>&& scope) = delete;

  template <typename F>
  void for_each(const DexMethodRef* ref,
                MethodSearch search,
                DexMethod* resolved,
                F&& f) const {
    if (resolved != nullptr) {
      f(resolved);
      return;
    }
    if (search == MethodSearch::Direct || search == MethodSearch::Static ||
        type::is_array(ref->get_class())) {
      return;
    }
    for (auto* method : targets_of_unknown_call(ref)) {
      f(method);
    }
  }

 private:
  // The virtual methods of the scope with the name and proto of `ref` that a
  // receiver of the class `ref` names may run, sorted.
  const std::vector<DexMethod*>& targets_of_unknown_call(
      const DexMethodRef* ref) const;

  // The types of which a value of `type` may be an instance: the known
  // supertypes of its known subtypes, `type` included, and, unless `type` is
  // a program type, of which no type without a definition is a subtype, the
  // known supertypes of the subtypes of types without a definition.
  const std::vector<const DexType*>& possible_receivers(
      const DexType* type) const;

  // The known supertypes of the known subtypes of :types, :types included.
  UnorderedSet<const DexType*> supertypes_of_subtypes(
      std::vector<const DexType*> types) const;

  const std::vector<DexClass*>& m_scope;
  mutable std::once_flag m_subtypes_built;
  // The direct subtypes of each type among the scope's classes and their known
  // supertypes, external classes included. Not `build_subtype_maps`: that
  // walks every external class of the `RedexContext` up front, while this
  // reads only the supertypes the scope reaches.
  mutable UnorderedMap<const DexType*, std::vector<const DexType*>>
      m_direct_subtypes;
  mutable UnorderedSet<const DexType*> m_scope_types;
  mutable UnorderedSet<const DexType*> m_supertypes_of_undefined_subtypes;
  mutable InsertOnlyConcurrentMap<const DexType*, std::vector<const DexType*>>
      m_possible_receivers;
  mutable InsertOnlyConcurrentMap<const DexMethodRef*, std::vector<DexMethod*>>
      m_targets_of_unknown_calls;
};

/**
 * The vmethod with `name` and `proto` that `cls` declares or inherits from a
 * superclass, or nullptr. Unlike the virtual searches above, it ignores
 * interfaces: it answers which class of the chain defines the method, which is
 * not always the method a call runs. Like `find_top_impl`, it stops at the
 * first superclass without a definition, so nullptr can also mean unknown.
 */
DexMethod* find_class_chain_vmethod(const DexClass* cls,
                                    const DexString* name,
                                    const DexProto* proto);

/**
 * Given a scope defined by DexClass, a name and a proto look for the vmethod
 * on the top ancestor. Essentially finds where the method was introduced.
 * Stop the search when the type is unknown.
 * So effectively this returns the method on the top known ancestor.
 */
DexMethod* find_top_impl(const DexClass*, const DexString*, const DexProto*);

/**
 * Find where a method was introduced from an interface.
 * It may return a concrete method or a miranda depending on whether
 * the class where the interface is declared has a concrete method for the
 * interface method.
 */
DexMethod* find_top_intf_impl(const DexClass* cls,
                              const DexString* name,
                              const DexProto* proto);

/**
 * Whether `method` cannot take `new_proto` in place, keeping its class and
 * name, because calls or overrides could then bind differently: a method with
 * its name and `new_proto` is defined in its class, or, if `method` is
 * virtual, in a subtype (a subclass, or a subinterface or a class implementing
 * it if it is an interface), or in a class or interface that one of those
 * inherits from, including interfaces it implements only through a superclass
 * or a superinterface.
 *
 * Static and private methods and constructors are neither inherited nor
 * overridden, so for them only their own class counts.
 *
 * Method references are assumed to be resolved to their definitions, so
 * references with the new signature elsewhere do not count. One on the class
 * of `method` does: `DexMethodRef::change` cannot take its key.
 */
bool has_signature_collision(const SubtypeMaps& subtype_maps,
                             const DexMethod* method,
                             const DexProto* new_proto);

/**
 * Type of fields to resolve.
 */
enum class FieldSearch { Static, Instance, Any };

/**
 * Given a scope, a field name and a field type search the class
 * hierarchy for a definition of the field
 */
DexField* resolve_field(const DexType*,
                        const DexString*,
                        const DexType*,
                        FieldSearch = FieldSearch::Any);

/**
 * Given a field, search its class hierarchy for the definition.
 * If the field is a definition already the field is returned otherwise a
 * lookup in the class hierarchy is performed looking for the definition.
 */
inline DexField* resolve_field(const DexFieldRef* field,
                               FieldSearch search = FieldSearch::Any) {
  if (field->is_def()) {
    return const_cast<DexField*>(dynamic_cast<const DexField*>(field));
  }
  return resolve_field(field->get_class(), field->get_name(), field->get_type(),
                       search);
}

/**
 * The field that `method_handle` gets or puts, resolved as ART resolves it:
 * from the class that the handle names, among the static fields for a
 * static-get or static-put handle and among the instance fields for an
 * instance-get or instance-put handle, even when the handle names a definition
 * of the other kind. nullptr when the field is unknown, or when the handle
 * calls a method.
 */
DexField* resolve_field_handle(const DexMethodHandle* method_handle);

struct ConcurrentMethodResolverDeprecated {
  ConcurrentMethodRefCache concurrent_resolve_cache;
  DexMethod* operator()(DexMethodRef* method,
                        MethodSearch search,
                        const DexMethod* caller) {
    return resolve_method_deprecated(method, search, concurrent_resolve_cache,
                                     caller);
  }
};

struct ConcurrentMethodResolver {
  ConcurrentMethodRefCache concurrent_resolve_cache;
  DexMethod* operator()(DexMethodRef* method,
                        MethodSearch search,
                        const DexMethod* caller) {
    return resolve_method(method, search, concurrent_resolve_cache, caller);
  }
};
