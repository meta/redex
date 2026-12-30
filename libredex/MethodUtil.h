/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <string_view>
#include <utility>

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

bool is_clinit_invoked_method_benign(const DexMethodRef*);

/**
 * Checker whether the method has code that starts with an unreachable
 * instruction, indicating that earlier static analysis determined that this
 * particular method is never a possible target of an invocation.
 */
bool may_be_invoke_target(const DexMethod* method);

/**
 * Whether the definition of `method` allows an optimization to change its
 * signature (its proto, possibly its name): keep rules allow renaming it, it
 * is not native, so JNI does not bind it by its signature, and it is not
 * marked `no_optimizations`. Whether its references, overrides and colliding
 * signatures allow the change is up to the caller.
 */
bool can_change_signature(const DexMethod* method);

/**
 * The methods of a scope that no pass may move to another class or give
 * another signature (name, prototype or whether it is static), because code
 * that the pass must not rewrite would still call them by that signature:
 * `gather_signature_pins` gathers them. A method of the app is pinned when an
 * invoke in `no_optimizations` code names it or resolves to it: a pass must
 * not rewrite that invoke to name the new signature or class, so the invoke
 * would still call the old one. `can_change_signature` also refuses a method
 * that `method::can_change_signature` refuses (keep rules, native,
 * `no_optimizations`).
 * Calling a pinned virtual method can also run its overrides. A pass that
 * changes a virtual method must change all the methods that a call of it may
 * run, its overrides and the methods it overrides, together or not at all, as
 * it must for every invoke it rewrites; so it refuses the whole group when
 * one of them is pinned, and this does not list the overrides.
 *
 * Whether a method may take a particular new signature, without colliding
 * with another method or a reflective lookup, is a separate question for the
 * caller.
 *
 * The value is an immutable snapshot of the scope that it was gathered from:
 * gather it from the whole program where a decision needs it, keep it no
 * longer than that operation, and gather it again after a change to code, to
 * the identity or access of members or to the class hierarchy that can change
 * what a call resolves to. Queries are const reads, safe from parallel walks.
 */
class SignaturePins {
 public:
  // Whether a pass may change the signature of `method` or move it to another
  // class, given that it rewrites every invoke whose reference names `method`.
  bool can_change_signature(const DexMethod* method) const {
    return method::can_change_signature(method) && m_methods.count(method) == 0;
  }

  // Whether `method` is pinned, whatever its keep state: unlike
  // `can_change_signature`, this does not ask `method::can_change_signature`.
  // A consumer whose keep handling differs from that of `can_change_signature`,
  // or that asks `method::can_change_signature` itself, asks this.
  bool contains(const DexMethod* method) const {
    return m_methods.count(method) != 0;
  }

 private:
  explicit SignaturePins(InsertOnlyConcurrentSet<const DexMethod*> methods)
      : m_methods(std::move(methods)) {}
  friend SignaturePins gather_signature_pins(const Scope& scope);

  // The methods that calls pin.
  InsertOnlyConcurrentSet<const DexMethod*> m_methods;
};

/**
 * What the code in `scope` pins (see `SignaturePins`).
 */
[[nodiscard]] SignaturePins gather_signature_pins(const Scope& scope);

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
 * certain framework methods are benign, i.e. trigger no side effects. This is
 * somewhat optimistic, and not currently conservative.
 * TODO: Make this less optimistic and more precise.
 *
 * A method marked `no_optimizations` may have a different implementation at
 * run time, so the analysis never uses its code to rule out side effects.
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

DexMethod* java_lang_invoke_MethodHandle_invoke();

DexMethod* java_lang_invoke_MethodHandle_invokeExact();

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
