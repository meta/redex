/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <vector>

#include "DeterministicContainers.h"

class DexField;
class DexMethod;
class DexType;
class DexClass;
class IRInstruction;

namespace constructor_analysis {

// Whether constructor `init_method` passes the constructor-specific checks
// for inlining into any caller, also a non-constructor; the other legality
// checks of the inliner still apply. `init_method` must be a constructor
// whose code, if any, has a built CFG. True when it has code and
// - before `this` is initialized, no iput on a value that may be `this`
//   writes a field of the declaring class or an unresolvable field, and
// - every constructor call until then resolves, and the one that initializes
//   `this` has `this` (not a value that only may be `this`) as receiver and
//   calls a constructor of the declaring class or, with `relaxed`, of any
//   super class, and
// - no iput writes an unresolvable field, or a field of the declaring class
//   that is final or in `finalizable_fields`. When the first two checks
//   pass, each field failing this one (nullptr for an unresolvable one) is
//   added to `written_final_fields`, when given.
// Relies on L15 when `relaxed`: inlining such a constructor leaves its
// caller initializing the new object with a superclass constructor.
bool can_inline_init(
    const DexMethod* init_method,
    const UnorderedSet<const DexField*>* finalizable_fields = nullptr,
    bool relaxed = false,
    UnorderedSet<DexField*>* written_final_fields = nullptr);

// Checks that the invocation of one constructor within another constructor
// of the same class can be inlined, either for a particular or for all
// callsites (when given callsite is nullptr).
// In particular, this checks that the relevant callsites invocations are
// with the this object as the receiver.
bool can_inline_inits_in_same_class(DexMethod* caller_method,
                                    const DexMethod* callee_method,
                                    IRInstruction* callsite_insn);

// A constructor invocation that initializes the object created by a
// new-instance instruction with a constructor that the instantiated type does
// not define. Accounts for L15: constructor inlining produces it, and the
// input dex may already contain it. After inlining `A.<init>` into its caller,
// the caller's `new-instance A` is initialized by `invoke-direct S.<init>`,
// where S is a superclass of A.
struct RelaxedInit {
  IRInstruction* new_instance;
  IRInstruction* invoke;
  // The constructor the invocation resolves to; nullptr when it does not
  // resolve, for example when it names no constructor of its class.
  DexMethod* resolved_init;
};

// Finds the relaxed inits in the given method, which must have code with built
// CFG, whose new-instance type satisfies `is_relevant_type`, sorted by the CFG
// iteration order of the invocation, then of the new-instance.
std::vector<RelaxedInit> find_relaxed_inits(
    DexMethod* method,
    const std::function<bool(const DexType*)>& is_relevant_type);

} // namespace constructor_analysis
