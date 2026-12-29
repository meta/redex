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
#include "ReachableClasses.h"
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
 * Whether `method` is a method reference on an array type, of any element type,
 * that names `clone`, takes no parameters and returns `Object`
 * (`()Ljava/lang/Object;`). `Object.clone()` itself does not match.
 */
bool is_array_clone(const DexMethodRef* method);

/**
 * The declared type of parameter `index` of a call of `method`; when
 * `is_static` is false, parameter 0 is the receiver, typed as `method`'s class.
 */
const DexType* get_param_type(bool is_static,
                              const DexMethodRef* method,
                              ParamIndex index);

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
 * Class.forName(String) runs) relies on L02. That does not cover a change the
 * library method itself makes to an object other code can see, or methods
 * accepted by name alone.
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
 * signature (its proto, possibly its name): keep rules allow changing it
 * (`keep_allows_changes`), it is not native, so JNI does not bind it by its
 * signature, it is not marked `no_optimizations`, and no class created at run
 * time may implement it (`may_have_runtime_implementations`): such a class
 * implements the signature the input declares. Allowing renaming alone is not
 * enough: `-keep,allowobfuscation` lets a method be renamed, but reflection may
 * still find it by its parameter types and call it with arguments. ProGuard
 * leaves such a method's proto alone unless the rule adds `allowoptimization`,
 * which Redex does not implement. Whether its references, overrides and
 * colliding signatures allow the change is up to the caller. Making an
 * instance method static needs this too: reflection may call it as an
 * instance method.
 *
 * Relies on L08: keep rules that allow both shrinking and renaming do not
 * prevent a signature change.
 */
bool can_change_signature(const DexMethod* method);

/**
 * Whether a call through `intf` may run an implementation of `method` in a
 * class created at run time, such as a class from `Proxy.newProxyInstance`:
 * `intf` is an interface, and the runtime creates instances of it itself (an
 * annotation interface) or `method` is kept or its name is kept. It does not
 * look at whether `method` is virtual or fits the call;
 * `may_have_runtime_implementations` and `may_run_runtime_implementation` add
 * those tests.
 *
 * Relies on L08: unless `intf` is an annotation, assumes that a Proxy can
 * implement `method` only if it is a root or cannot be renamed.
 */
bool may_be_implemented_at_run_time(const DexClass* intf,
                                    const DexMethod* method);

/**
 * Whether a call of `method` may run an implementation created at run time,
 * such as a class from `Proxy.newProxyInstance`: `method` is a virtual method
 * of an annotation interface, whose instances the runtime creates, or a
 * virtual interface method that is kept or whose name is kept.
 * `may_run_runtime_implementation` answers for one invoke, from its opcode and
 * the class its receiver is known to be an instance of.
 *
 * It asks only about `method` and its own class, so it misses a proxy for an
 * interface that a keep rule without `allowshrinking` keeps but whose methods
 * no rule names; use
 * `method_override_graph::may_be_implemented_at_runtime` instead.
 */
bool may_have_runtime_implementations(const DexMethod* method);

/**
 * Whether an invoke `op` that resolves to `callee` may run an implementation
 * created at run time. `receiver_cls` is the class that the receiver is known
 * to be an instance of: the class that the method reference names, or a more
 * precise one that an analysis inferred. Of calls of the program's methods,
 * only an invoke-interface whose `receiver_cls` is an interface can have such
 * an implementation as its receiver, and it may run one when the runtime
 * creates the instances of that interface itself (an annotation interface) or
 * when `callee` is kept or its name is kept, as for
 * `may_have_runtime_implementations`. `callee` is judged by its keep state
 * alone, even when it does not fit the invoke, such as a static method.
 */
bool may_run_runtime_implementation(IROpcode op,
                                    const DexClass* receiver_cls,
                                    const DexMethod* callee);

/**
 * Whether calling `method` runs the target of a method handle that the call
 * receives, which can be any code: `MethodHandle.invokeWithArguments`. (Calls
 * of the signature-polymorphic `MethodHandle.invoke` and `invokeExact` are
 * invoke-polymorphic instructions.) An analysis that assumes a call of a
 * library method runs no app code cannot assume that for these calls.
 * Relies on L11: Redex assumes that no other library call
 * runs app code through a method handle that it is given.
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
 * Every method that an invoke in `scope` that resolves to no method may run
 * (see `PossibleCallTargets`). Such a call names none of these methods, so a
 * pass cannot rewrite it when it changes how one of them is called (its name,
 * its prototype or whether it is static): it must leave these methods as they
 * are.
 */
InsertOnlyConcurrentSet<const DexMethod*>
gather_possible_targets_of_unknown_calls(const Scope& scope);

/**
 * The classes, methods and fields that the method handles of a scope pin.
 * Code that Redex cannot see may use such a member through the handle, as
 * through reflection, so a pass must not delete a pinned method or field,
 * make a pinned method static or change its prototype, or merge a pinned
 * class. `gather_method_handle_pins` gathers it.
 *
 * A handle held by code of `caller` (nullptr outside code) pins these
 * internal members:
 * - methods: the method that it names, when that method is defined; the
 *   method that it resolves to (`resolve_call`); every method that calling it
 *   can run on some ART version (`resolve_method_handle_callees`); and, for a
 *   handle that calls a method for which `resolve_method_handle_callees` gives
 *   none, every method that `PossibleCallTargets` visits for a call of its
 *   opcode that does not resolve;
 * - fields: the field that it names, when that field is defined, and the
 *   field that it resolves to (`resolve_field_handle`);
 * - classes: the class that it names, and the class of the member that it
 *   resolves to (`resolve_method_handle`, `resolve_field_handle`).
 *
 * The value is an immutable snapshot of the scope that it was gathered from;
 * `can_delete`, `root` and `can_change_signature` read the keep state of the
 * member when asked. It stays valid until a change to the holders of handles,
 * to the identity or access of members or to the class hierarchy can change
 * what a handle resolves to; after such a change, gather it again. A change
 * that only removes holders of handles leaves it a superset of what the
 * remaining handles pin, so a decision may go on using it. A handle
 * that any class holds can name a member of any class, so a decision gathers
 * it from the whole program, even when it changes only some classes. Gather
 * it where a decision needs it and keep it no longer than that operation:
 * never in ReferencedState, RedexContext or a static. Queries are const reads,
 * safe from parallel walks.
 */
class MethodHandlePins {
 public:
  // Whether a handle pins `cls`, `method` or `field`. A consumer whose keep
  // handling differs from that of the queries below asks this: one that
  // ignores keep rules, tests another keep predicate or transforms kept
  // members.
  bool contains(const DexClass* cls) const { return m_classes.count(cls) != 0; }
  bool contains(const DexMethod* method) const {
    return m_methods.count(method) != 0;
  }
  bool contains(const DexField* field) const {
    return m_fields.count(field) != 0;
  }

  // Whether calling a handle may run `method` as its resolved method: a method
  // that `resolve_method_handle_callees` gives for a handle, or, for a handle
  // for which it gives none, one that `PossibleCallTargets` visits. Calling an
  // invoke-instance or invoke-interface handle can also run an override of
  // such a method, which a caller adds itself if it needs it; as this does
  // not say which handle a method comes from, adding the overrides of every
  // such method gives a superset. A pin is not a call: an invoke-direct handle
  // of `A.m` held by code of `C extends B extends A`, where `B` overrides `m`,
  // pins `A.m`, but `resolve_method_handle_callees` does not give `A.m`.
  bool is_callee(const DexMethod* method) const {
    return m_callees.count(method) != 0;
  }

  // `::can_delete` of a member that no handle pins.
  template <class DexMember>
  bool can_delete(const DexMember* member) const {
    return ::can_delete(member) && !contains(member);
  }

  template <class DexMember>
  bool root(const DexMember* member) const {
    return !can_delete(member);
  }

  // `method::can_change_signature` of a method that no handle pins.
  bool can_change_signature(const DexMethod* method) const {
    return method::can_change_signature(method) && !contains(method);
  }

 private:
  MethodHandlePins() = default;
  friend MethodHandlePins gather_method_handle_pins(const Scope& scope);

  InsertOnlyConcurrentSet<const DexClass*> m_classes;
  InsertOnlyConcurrentSet<const DexMethod*> m_methods;
  InsertOnlyConcurrentSet<const DexMethod*> m_callees;
  InsertOnlyConcurrentSet<const DexField*> m_fields;
};

/**
 * What the method handles that code, static field values and annotations in
 * `scope` hold pin (see `MethodHandlePins`).
 *
 * Redex assumes that every method handle that the program holds was published
 * (`RedexContext::has_method_handles`): the dex loader, the IR assembler and
 * MethodHandleRewriter publish theirs. So when none was ever published, this
 * returns an empty value at once; with `slow_invariants_debug`, it first
 * asserts that `scope` holds no handle.
 */
[[nodiscard]] MethodHandlePins gather_method_handle_pins(const Scope& scope);

/**
 * The methods of a scope that no pass may move to another class or give
 * another signature (name, prototype or whether it is static), because code
 * that the pass cannot rewrite would still call them by that signature:
 * `gather_signature_pins` gathers them. A pass that changes a signature or
 * moves a method rewrites the invokes whose reference names the method; after
 * `ResolveRefsPass` (`NoResolvablePureRefs`), those are all the invokes that
 * resolve to it, except an invoke-super that resolves to an interface method,
 * which can run it only when it is a default method (dex 037 and later). A
 * method of the app is pinned when:
 * - a method handle pins it (`MethodHandlePins`);
 * - an invoke in `no_optimizations` code names it or resolves to it: a pass
 *   must not rewrite that invoke to use a new signature, so the invoke would
 *   still call the old one;
 * - an invoke that resolves to no method may run it (see
 *   `PossibleCallTargets`).
 * `can_change_signature` also refuses a method that
 * `method::can_change_signature` refuses (keep rules, native,
 * `no_optimizations`, implementations created at run time).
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
 * The value is an immutable snapshot of the scope that it was gathered from,
 * like `MethodHandlePins`, and has the same lifetime rules: gather it from the
 * whole program where a decision needs it, keep it no longer than that
 * operation, and gather it again after a change to code, to the identity or
 * access of members or to the class hierarchy that can change what a call
 * resolves to. Queries are const reads, safe from parallel walks.
 */
class SignaturePins {
 public:
  // Whether a pass may change the signature of `method` or move it to another
  // class, given that it rewrites every invoke whose reference names `method`.
  bool can_change_signature(const DexMethod* method) const {
    return m_method_handle_pins.can_change_signature(method) &&
           m_methods.count(method) == 0;
  }

  // Whether `method` is pinned, whatever its keep state: unlike
  // `can_change_signature`, this does not ask `method::can_change_signature`.
  // A consumer whose keep handling differs from that of `can_change_signature`,
  // or that asks `method::can_change_signature` itself, asks this, as for
  // `MethodHandlePins::contains`.
  bool contains(const DexMethod* method) const {
    return m_method_handle_pins.contains(method) ||
           m_methods.count(method) != 0;
  }

 private:
  SignaturePins(MethodHandlePins method_handle_pins,
                InsertOnlyConcurrentSet<const DexMethod*> methods)
      : m_method_handle_pins(std::move(method_handle_pins)),
        m_methods(std::move(methods)) {}
  friend SignaturePins gather_signature_pins(const Scope& scope);

  MethodHandlePins m_method_handle_pins;
  // The methods that calls pin.
  InsertOnlyConcurrentSet<const DexMethod*> m_methods;
};

/**
 * What the code, static field values and annotations in `scope` pin (see
 * `SignaturePins`).
 */
[[nodiscard]] SignaturePins gather_signature_pins(const Scope& scope);

using ClInitHasNoSideEffectsPredicate = std::function<bool(const DexType*)>;

/**
 * Determine if a change in the execution time of a class' <clinit> may change
 * program behavior.
 *
 * Returns the first type along the chain of super types whose <clinit> actually
 * may have side effects. Relies on L24: the chain ends at a framework class,
 * whose initializer has no effect the app can observe.
 *
 * Note that when a parent class' <clinit> has side effect, then we
 * conservatively assume that all of its children's <clinits> have side effects,
 * as we don't currently have the capability to determine if the side effect
 * does not affect any children.
 *
 * When `allow_benign_method_invocations` is true, we assume that invocations to
 * certain framework methods are benign, i.e. trigger no side effects. Ignoring
 * the app code that listed library methods run through callbacks or reflection
 * relies on L02; see is_clinit_invoked_method_benign. Beyond that, this is
 * somewhat optimistic, and not currently conservative.
 * TODO: Make this less optimistic and more precise.
 *
 * A call of one of `pure_methods` (get_pure_methods in Purity.h) has no side
 * effect, whatever `allow_benign_method_invocations` says: such a method
 * writes nothing that other code can observe, runs no app code, and cannot be
 * overridden, so the call runs it and nothing else. Null means that no method
 * is known to be pure.
 *
 * A method marked `no_optimizations` may have a different implementation at
 * run time, so the analysis never uses its code to rule out side effects.
 */
const DexClass* clinit_may_have_side_effects(
    const DexClass* cls,
    bool allow_benign_method_invocations,
    const ClInitHasNoSideEffectsPredicate* clinit_has_no_side_effects = nullptr,
    const InsertOnlyConcurrentSet<DexMethod*>* non_true_virtuals = nullptr,
    const UnorderedSet<DexMethodRef*>* pure_methods = nullptr);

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
 * Whether `method` has code and is not marked `no_optimizations`. When the
 * method is marked `no_optimizations`, the rules on
 * ReferencedState::no_optimizations apply to its body: no copying it, no
 * learning from it for use elsewhere, and no rewriting it except in the few
 * ways listed there, such as register allocation and reference resolution.
 * Before inlining the body into another method or using it to decide what a
 * call to this method returns or does, also check `dont_inline`. `dont_inline`
 * alone still allows optimizing the method's own code.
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

/**
 * Whether Redex may treat `ctor` as initializing only the fields its
 * own class declares, without exposing the object to other code.
 * This holds for two Android platform constructors. `Object()` is empty.
 * `Enum(String, int)` calls `Object()` and stores its arguments into
 * `name` and `ordinal`. Neither reads an instance field or runs app
 * code on the object.
 *
 * The guarantee concerns the object under construction, not the
 * arguments stored in it. Neither a `String` nor an `int` can refer to
 * an instance of an app class.
 *
 * "Platform facts" in jvm_rules.md cites the Java Language Specification
 * for `Object()` and Android's libcore source from API 21 through API 37
 * and on the main branch for `Enum(String, int)`.
 *
 * The answer depends only on the method reference, so it also holds for a
 * call that does not resolve, as when `java.lang.Enum` is missing from the
 * input.
 */
bool is_platform_ctor_only_initializing_own_fields(const DexMethodRef* ctor);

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
