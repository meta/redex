/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <string_view>

#include "ConcurrentContainers.h"
#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "IROpcode.h"
#include "WellKnownTypes.h"

namespace method {
/**
 * True if the method is a constructor (matches the "<init>" name)
 */
bool is_init(const DexMethodRef* method);

/**
 * True if the method is a static constructor (matches the "<clinit>" name)
 */
bool is_clinit(const DexMethodRef* method);

/**
 * True if the method is a constructor without arguments
 */
bool is_argless_init(const DexMethodRef* method);

/**
 * Whether the method is a ctor or static ctor.
 */
inline bool is_any_init(const DexMethodRef* method) {
  return is_init(method) || is_clinit(method);
}

/**
 * Return true if the clinit is Trivial.
 * A trivial clinit should only contain a return-void instruction.
 */
bool is_trivial_clinit(const IRCode& code);

/**
 * True if the static initializer analysis (clinit_may_have_side_effects) may
 * ignore a call of this method. A true result does not prove the call is
 * harmless: any method named clone, concat or append is accepted by name
 * alone, whatever its class, app methods included. The `values(int)` method
 * of every OptimizeEnums holder (`enum_utils::is_values_method`) is accepted
 * too: it only reads the holders' boxed values.
 *
 * For listed library methods, ignoring the app code they run through
 * callbacks (an override of toString, hashCode or equals, a CharsetProvider,
 * a logging handler) or reflection (the static initializer that
 * Class.forName(String) runs) is a deliberate liberty. It does not cover a
 * change the library method itself makes to an object other code can see, or
 * methods accepted by name alone. See "Static Initializers" in
 * website/docs/fb/faq/specbreaker.md.
 */
bool is_clinit_invoked_method_benign(const DexMethodRef*);

/**
 * Checker whether the method has code that starts with an unreachable
 * instruction, indicating that earlier static analysis determined that this
 * particular method is never a possible target of an invocation.
 */
bool may_be_invoke_target(const DexMethod* method);

/**
 * Whether the definition of `method` allows an optimization to change its
 * signature (its proto, possibly its name): keep rules allow deleting and
 * renaming it, it is not native, so JNI does not bind it by its signature, and
 * it is not marked `no_optimizations`. Allowing renaming alone is not enough:
 * `-keep,allowobfuscation` lets a method be renamed, but reflection may still
 * find it by its parameter types and call it with arguments. ProGuard leaves
 * such a method's proto alone unless the rule adds `allowoptimization`, which
 * Redex does not implement. Whether its references, overrides and colliding
 * signatures allow the change is up to the caller. Making an instance method
 * static needs this too: reflection may call it as an instance method.
 */
bool can_change_signature(const DexMethod* method);

/**
 * Whether a call of `method` may run an implementation created at run time,
 * such as a class from `Proxy.newProxyInstance`: `method` is an interface
 * method that is kept or whose name is kept.
 */
bool may_have_runtime_implementations(const DexMethod* method);

/**
 * Whether calling `method` runs the target of a method handle that the call
 * receives, which can be any code: `MethodHandle.invokeWithArguments`. (Calls
 * of the signature-polymorphic `MethodHandle.invoke` and `invokeExact` are
 * invoke-polymorphic instructions.) An analysis that assumes a call of a
 * library method runs no app code cannot assume that for these calls.
 */
bool runs_method_handle_target(const DexMethodRef* method);

/**
 * Whether the invoke `insn` can run any method: a dynamic invoke
 * (invoke-polymorphic or invoke-custom), which does not name the method it
 * runs, or a call that runs a method handle's target
 * (`runs_method_handle_target`).
 */
bool has_unknown_target(const IRInstruction* insn);

/**
 * The methods whose prototypes the method handles in `scope` fix: for every
 * method handle that code (const-method-handle, or the bootstrap method or a
 * bootstrap argument of a call site), a static field value or an annotation in
 * `scope` holds, the method that it names, the method that it resolves to
 * (`resolve_call`) and every method that calling it can run on some ART
 * version (`resolve_method_handle_callees`; a handle outside code resolves
 * without a caller). Changing the prototype of the member changes the handle's
 * type, and the caller of an invoke-polymorphic fixes the prototype of the
 * call, so a pass cannot rewrite these calls when it changes such a prototype:
 * it must leave these methods, and the virtual scopes that they belong to, as
 * they are.
 */
InsertOnlyConcurrentSet<const DexMethod*>
gather_methods_named_by_method_handles(const Scope& scope);

/**
 * The methods that the method handles in `scope` resolve to: for each handle
 * that code, a static field value or an annotation holds, every method that
 * calling it can run as its resolved method on some ART version
 * (`resolve_method_handle_callees`; a handle outside code resolves without a
 * caller). Calling an invoke-virtual or invoke-interface handle can also run
 * an override of that method, which a caller must add itself if it needs it.
 */
InsertOnlyConcurrentSet<const DexMethod*> gather_method_handle_callees(
    const Scope& scope);

/**
 * Every method that an invoke in `scope` that resolves to no method may run
 * (see `PossibleCallTargets`). Such a call names none of these methods, so a
 * pass cannot rewrite it when it changes how one of them is called (its name,
 * its prototype or whether it is static): it must leave these methods as they
 * are.
 */
InsertOnlyConcurrentSet<const DexMethod*>
gather_possible_targets_of_unknown_calls(const Scope& scope);

/**
 * The fields that the method handles in `scope` get or put: for every method
 * handle that code, a static field value or an annotation in `scope` holds, the
 * field that it names and the field that it resolves to
 * (`resolve_field_handle`). Such a handle reads or writes its field without a
 * field instruction, so a pass that learns how a field is used from field
 * instructions alone cannot delete, move or rewrite these fields.
 */
InsertOnlyConcurrentSet<const DexField*> gather_fields_named_by_method_handles(
    const Scope& scope);

/**
 * The fields that the field method handles of a program name. Code outside the
 * app can get or put such a field through a handle, as through reflection, so
 * analyses treat these fields like root fields. An analysis that changes only
 * some classes still needs the fields that the whole program names: a handle
 * that any class holds can name a field of any class.
 */
struct MethodHandleFields {
  // Field types, by field name.
  using NamesAndTypes =
      UnorderedMap<const DexString*, UnorderedSet<const DexType*>>;

  // The defined fields that field handles name, found as
  // `gather_fields_named_by_method_handles` finds them. Ask `contains` whether
  // a handle can access a given field.
  UnorderedSet<const DexField*> defined;
  // The names and types of the fields that handles name but that resolve to no
  // definition: a field of a library class that Redex did not load, for
  // example, or one that an app class inherits from such a class.
  NamesAndTypes undefined;

  // Whether a field handle can access the field `definition` (a field that
  // `is_def`): whether one names it or a field that resolves to it, or, for a
  // library field, names a field of its name and type that resolves to no
  // definition and so can be `definition` at run time.
  bool contains(const DexField* definition) const;
  // Whether the program holds no field handle.
  bool empty() const { return defined.empty() && undefined.empty(); }
};

/**
 * The fields that the field method handles that code, static field values and
 * annotations in `scope` hold name.
 */
MethodHandleFields gather_method_handle_fields(const Scope& scope);

using ClInitHasNoSideEffectsPredicate = std::function<bool(const DexType*)>;

/**
 * Determine if a change in the execution time of a class' <clinit> may change
 * program behavior.
 *
 * Returns the first type along the chain of super types whose <clinit> actually
 * may have side effects.
 *
 * Note that when a parent class' <clinit> has side effect, then we
 * conservatively assume that all of its children's <clinits> have side effects,
 * as we don't currently have the capability to determine if the side effect
 * does not affect any children.
 *
 * When `allow_benign_method_invocations` is true, we assume that invocations to
 * certain framework methods are benign, i.e. trigger no side effects. Ignoring
 * the app code that listed library methods run through callbacks or reflection
 * is a documented liberty (see is_clinit_invoked_method_benign). Beyond that,
 * this is somewhat optimistic, and not currently conservative.
 * TODO: Make this less optimistic and more precise.
 */
const DexClass* clinit_may_have_side_effects(
    const DexClass* cls,
    bool allow_benign_method_invocations,
    const ClInitHasNoSideEffectsPredicate* clinit_has_no_side_effects = nullptr,
    const InsertOnlyConcurrentSet<DexMethod*>* non_true_virtuals = nullptr);

/**
 * Check that the method contains no invoke-super instruction; this is a
 * requirement to relocate a method outside of its original inheritance
 * hierarchy.
 */
bool no_invoke_super(const IRCode& code);

/**
 * Determine if the method is a constructor.
 *
 * Notes:
 * - Does NOT distinguish between <init> and <clinit>, will return true
 *   for static class initializers
 */

inline bool is_constructor(const DexMethod* meth) {
  return (meth->get_access() & ACC_CONSTRUCTOR) != 0u;
}

inline bool is_constructor(const DexMethodRef* meth) {
  return meth->is_def() &&
         method::is_constructor(dynamic_cast<const DexMethod*>(meth));
}

/** Determine if the method takes no arguments. */
inline bool has_no_args(const DexMethodRef* meth) {
  return meth->get_proto()->get_args()->empty();
}

/** Determine if the method takes exactly n arguments. */
inline bool has_n_args(const DexMethodRef* meth, size_t n) {
  return meth->get_proto()->get_args()->size() == n;
}

/**
 * Determine if the method has code.
 *
 * Notes:
 * - Native methods are not considered to "have code"
 */
inline bool has_code(const DexMethodRef* meth) {
  return meth->is_def() &&
         dynamic_cast<const DexMethod*>(meth)->get_code() != nullptr;
}

/**
 * Whether passes may change the code of `method`: it has code, and it is not
 * marked `no_optimizations`.
 */
inline bool is_optimizable(const DexMethod* method) {
  return method->get_code() != nullptr && !method->rstate.no_optimizations();
}

/**
 * Return true if method signatures (name and proto) match.
 */
inline bool signatures_match(const DexMethodRef* a, const DexMethodRef* b) {
  return a->get_name() == b->get_name() && a->get_proto() == b->get_proto();
}

#define DECLARE_METHOD(name, _) DexMethod* name();

#define FOR_EACH DECLARE_METHOD
WELL_KNOWN_METHODS
#undef FOR_EACH
#undef DECLARE_METHOD

DexMethod* kotlin_jvm_internal_Intrinsics_checkParameterIsNotNull();

DexMethod* kotlin_jvm_internal_Intrinsics_checkNotNullParameter();

DexMethod* kotlin_jvm_internal_Intrinsics_checExpressionValueIsNotNull();

DexMethod* kotlin_jvm_internal_Intrinsics_checkNotNullExpressionValue();

DexMethod* kotlin_jvm_internal_Intrinsics_areEqual();

DexMethod* redex_internal_checkObjectNotNull();

inline unsigned count_opcode_of_types(const cfg::ControlFlowGraph& cfg,
                                      const UnorderedSet<IROpcode>& opcodes) {
  unsigned ret = 0;
  for (auto&& mie : cfg::ConstInstructionIterable(cfg)) {
    auto op = mie.insn->opcode();
    if (opcodes.count(op) != 0u) {
      ret++;
    }
  }
  return ret;
}

template <typename IRCodeContainer>
inline unsigned count_opcode_of_types(const IRCodeContainer& code,
                                      const UnorderedSet<IROpcode>& opcodes) {
  unsigned ret = 0;
  for (auto&& mie : ::InstructionIterable(code)) {
    auto op = mie.insn->opcode();
    if (opcodes.count(op)) {
      ret++;
    }
  }
  return ret;
}

std::optional<std::string_view> get_param_name(const DexMethod* m, size_t idx);

}; // namespace method
