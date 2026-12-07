/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexDefs.h"
#include "RedexContext.h"

#include <string>
#include <vector>

class DexType;

/**
 * A method handle (dex 038): a method or a field, and the kind of access
 * that calling the handle makes (`type()`): an invoke-static,
 * invoke-instance (virtual), invoke-direct, invoke-interface or
 * invoke-constructor call of the method, or a static or instance get or put
 * of the field. The kind is not the handle's run-time `MethodType`, which
 * follows from the kind and from the method's prototype or the field's
 * type.
 *
 * Representation. When DexIdx decodes an input dex file, it caches a
 * DexMethodHandle by method_handle index, and everything it decodes from that
 * file gets its handles through that cache: const-method-handle (dex 039), call
 * sites (as their bootstrap method or among their bootstrap arguments, see
 * DexCallSite), static field values and annotations. So everything that names
 * one index shares one object, except that the cache is not synchronized: when
 * DexLoader decodes classes in parallel, two threads can make two objects for
 * one index. RedexContext owns the handles; they are not interned, so equal
 * handles can be distinct objects. A handle has no setters. To replace handles,
 * a pass visits every holder, instructions and encoded values alike, with one
 * MethodHandleRewriter: within that rewrite, holders share a replacement when
 * they share the original object and map it to the same values, and distinct
 * originals stay distinct. A member renamed in place is renamed in every handle
 * whose reference is that member.
 *
 * Method types are DexProto values, held by const-method-type (dex 039),
 * call sites, static field values and annotations. invoke-polymorphic
 * (dex 038) names a signature-polymorphic method, such as
 * `MethodHandle.invokeExact`, and holds the prototype of the call apart from
 * it (DexSignaturePolymorphicRef). Of the seven IR invokes
 * (`opcode::is_an_invoke`), the five that `opcode::is_a_method_invoke`
 * covers have a method reference operand, which resolves by the rules of
 * their opcode. invoke-polymorphic and invoke-custom get their targets at
 * run time, so they can run any code (`method::has_unknown_target`, which
 * also covers calls of `MethodHandle.invokeWithArguments`). In Redex IR,
 * `has_method()` is false for both: an invoke-custom holds its call site,
 * and an invoke-polymorphic a DexSignaturePolymorphicRef, which holds the
 * method reference and the prototype of the call.
 *
 * PassManager runs a pass's `run_pass` on input that holds a feature of dex
 * 038 (invoke-polymorphic, invoke-custom, handles and method types in static
 * field values and annotations) or dex 039 (const-method-handle,
 * const-method-type) only if `Pass::pass_support_dex_version()` is at least
 * that version; otherwise it aborts the run. A pass that raises its version
 * declares, and nothing checks, that it follows this contract and
 * DexCallSite's, and that each decision it makes to delete a member, change
 * a method's prototype, make a method static or merge a class asks the
 * `method::MethodHandlePins` of the scope it decides on; class merging also
 * keeps the prototype types that
 * `type_reference::gather_types_pinned_by_method_handle` finds.
 *
 * What a handle accesses: `method_handle_opcode` gives the instruction
 * whose rules the access follows. `resolve_method_handle` gives the method
 * that calling the handle runs as its resolved method, when Redex can tell,
 * and otherwise nullptr; `resolve_field_handle` gives the field, or
 * nullptr. `resolve_method_handle_callees` gives the resolved method, or the
 * candidates that some ART version can run as such where ART versions
 * disagree, as for an invoke-direct handle of a method that is not known to
 * be private; there `resolve_method_handle` returns nullptr. Neither lists
 * the overrides that an invoke-instance or invoke-interface handle can
 * dispatch to, and an empty result does not mean that the handle runs
 * nothing.
 *
 * Semantic liberties. website/docs/fb/faq/specbreaker.md ("Method
 * handles") is the source of truth for the semantic liberties Redex takes
 * with method handles and call sites, such as what it assumes about the code
 * that calls a handle: a pass may rely on a liberty only if that page states
 * it, and a new liberty is added there first.
 *
 * Members that handles name. Code that Redex cannot see may use a member
 * that a handle names, as through reflection. `method::MethodHandlePins`
 * states which classes, methods and fields the handles of a scope pin; the
 * helpers listed below give part of them. A change that a handle cannot
 * follow is skipped: code that changes a method's prototype, makes it static
 * or deletes it leaves out the pinned methods, or the part of them that the
 * helper it uses gives, and class merging leaves out the classes that
 * MergeabilityChecker finds. A change that a handle can follow, such as
 * renaming a member, retargeting a reference to a deleted method or replacing
 * a type everywhere, is made in every holder of the handle, through
 * MethodHandleRewriter or by renaming the member in place. For a
 * const-method-handle or a bootstrap argument that names `Foo.bar` in
 *
 *   class Foo {
 *     void bar(int unused) {}
 *   }
 *
 * MethodDevirtualizer does not make `bar` static,
 * `remove_unused_args::RemoveArgs` does not remove its unused parameter,
 * the inliner's `delete_methods` does not delete it after inlining every
 * invoke of it, and MergeabilityChecker keeps class merging from merging
 * `Foo`, while Obfuscate may rename `bar`, and the handle names the new
 * name. DedupVirtualMethods may delete an override that duplicates the
 * method it overrides; the handle then keeps the class, name and prototype
 * that it named, and resolves to the inherited method
 * (`method_fixup::fixup_references_to_removed_methods`). When class merging
 * replaces a merged class, `type_reference` replaces it in method types and
 * in the prototypes of invoke-polymorphic calls too.
 *
 * A field handle gets or puts its field without a field instruction, so an
 * analysis that learns from field instructions how a field is used, or what
 * it holds, takes field handles into account as well, as constant
 * propagation, FinalInlineV2 and global type analysis do.
 *
 * Neither the pins nor the helpers distinguish the source patterns that
 * produce a handle. The helpers give the internal members among their results
 * as part of what the pins hold:
 * - `method::gather_methods_named_by_method_handles`: the pinned methods,
 *   but not those that `PossibleCallTargets` adds for a handle for which
 *   `resolve_method_handle_callees` gives none;
 * - `method::gather_method_handle_callees`: the methods for which
 *   `MethodHandlePins::is_callee` holds, but not those that
 *   `PossibleCallTargets` adds; the call graph strategies root them;
 * - `method::gather_fields_named_by_method_handles` and
 *   `method::gather_method_handle_fields`: the pinned fields, the latter
 *   with those that resolve to no definition;
 * - `class_merging::MergeabilityChecker`: among the classes it excludes, the
 *   pinned classes, except, for a handle in an annotation, the class of the
 *   member that it resolves to.
 *
 * With desugaring, d8's default, Java and Kotlin lambdas, method
 * references, string concatenation, records and pattern switches compile to
 * plain classes and calls that hold no handles; with desugaring disabled,
 * lambdas and method references compile to invoke-custom call sites whose
 * bootstrap method is `LambdaMetafactory.metafactory`. From API 26, a
 * `MethodHandle.invokeExact` call compiles to an invoke-polymorphic that
 * takes its handle from a register. When code creates that handle with a
 * lookup by name, such as `MethodHandles.Lookup.findVirtual`, no
 * DexMethodHandle names the member, so this policy does not cover it, and
 * keep rules must keep it, as for reflection.
 */
class DexMethodHandle {
  friend struct RedexContext;

 public:
  DexMethodHandle(MethodHandleType type, DexMethodRef* methodref);
  DexMethodHandle(MethodHandleType type, DexFieldRef* fieldref);

  MethodHandleType type() const { return m_type; }
  DexMethodRef* methodref() const;
  DexFieldRef* fieldref() const;

  void gather_methods(std::vector<DexMethodRef*>& lmethod) const;
  void gather_fields(std::vector<DexFieldRef*>& lfield) const;

  static bool isInvokeType(MethodHandleType type);

  // A new handle of `type` to `methodref` or `fieldref`, owned by `g_redex`.
  static DexMethodHandle* make_method_handle(MethodHandleType type,
                                             DexMethodRef* methodref);
  static DexMethodHandle* make_method_handle(MethodHandleType type,
                                             DexFieldRef* fieldref);

 private:
  MethodHandleType m_type;
  union {
    DexFieldRef* m_fieldref;
    DexMethodRef* m_methodref;
  };
};
