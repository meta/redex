/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "InlineEnumValues.h"

#include <atomic>

#include "ControlFlow.h"
#include "DexClass.h"
#include "IRInstruction.h"
#include "Inliner.h"
#include "MethodUtil.h"
#include "Resolver.h"
#include "ScopedCFG.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace inline_enum_values {

namespace {

constexpr const char* DOLLAR_VALUES = "$values";

// Find the synthetic `private static E[] $values()` method javac 15+ emits for
// an enum, or nullptr if the class does not have one.
DexMethod* find_dollar_values(DexClass* cls) {
  for (auto* dm : cls->get_dmethods()) {
    if (dm->get_name()->str() != DOLLAR_VALUES) {
      continue;
    }
    // `$values` is private, static and synthetic. Requiring all three keeps the
    // match to compiler-generated methods and guarantees (via `private`) that
    // every caller lives in this class.
    if (!is_static(dm) || !is_private(dm) || !is_synthetic(dm)) {
      continue;
    }
    auto* proto = dm->get_proto();
    if (!proto->get_args()->empty()) {
      continue;
    }
    auto* rtype = proto->get_rtype();
    if (!type::is_array(rtype) ||
        type::make_array_component_type(rtype) != cls->get_type()) {
      continue;
    }
    return dm;
  }
  return nullptr;
}

// Whether `method`'s code calls `callee` through a method handle it holds,
// or, unless `invokes_allowed`, with an invoke.
bool calls_disallowed(DexMethod* method,
                      DexMethod* callee,
                      bool invokes_allowed) {
  auto* code = method->get_code();
  if (code == nullptr) {
    return false;
  }
  cfg::ScopedCFG cfg(code);
  for (auto& mie : cfg::InstructionIterable(*cfg)) {
    bool found = false;
    for_each_invoke(mie.insn, [&](IROpcode op, DexMethodRef* ref,
                                  const DexMethodHandle* handle) {
      if (found) {
        return;
      }
      if (handle != nullptr || !invokes_allowed) {
        found = resolve_call(op, ref, handle, method) == callee;
      }
    });
    if (found) {
      return true;
    }
  }
  return false;
}

} // namespace

Result run(DexClass* cls) {
  auto* clinit = cls->get_clinit();
  if (clinit == nullptr || !method::is_optimizable(clinit)) {
    return Result::kIneligible;
  }

  auto* dollar_values = find_dollar_values(cls);
  // Relies on L28: `$values()` may be deleted when only blanket keep rules
  // keep it. Its keep state is not checked, so this also ignores a rule that
  // names the enum or requires an annotation, and any other reason Redex made
  // it a root, which is bug T305370022.
  if (dollar_values == nullptr || !method::is_optimizable(dollar_values)) {
    return Result::kIneligible;
  }

  // `$values` is private, so only code of this class can call it. Inlining and
  // deleting it is safe only if `<clinit>` is its sole caller and calls it
  // with invokes: a method handle would still name the deleted method.
  for (auto* m : cls->get_all_methods()) {
    if (calls_disallowed(m, dollar_values,
                         /* invokes_allowed */ m == clinit)) {
      return Result::kIneligible;
    }
  }

  // Inline the single `$values()` call in `<clinit>` and drop the method.
  bool inlined = false;
  {
    cfg::ScopedCFG clinit_cfg(clinit->get_code());
    cfg::ScopedCFG dollar_values_cfg(dollar_values->get_code());

    IRInstruction* callsite = nullptr;
    for (auto& mie : cfg::InstructionIterable(*clinit_cfg)) {
      auto* insn = mie.insn;
      if (insn->opcode() == OPCODE_INVOKE_STATIC &&
          resolve_method(insn->get_method(), MethodSearch::Static) ==
              dollar_values) {
        // The above caller checks guarantee `<clinit>` is the sole caller of
        // `$values()`; javac emits exactly one call. Other DEX producers may
        // call it more than once, and then `$values()` stays: inlining one
        // call would leave the others calling the deleted method, and
        // inlining all of them would duplicate the array construction.
        if (callsite != nullptr) {
          return Result::kIneligible;
        }
        callsite = insn;
      }
    }
    if (callsite == nullptr) {
      return Result::kIneligible;
    }

    inlined = inliner::inline_with_cfg(clinit, dollar_values, callsite,
                                       /* needs_receiver_cast */ nullptr,
                                       /* needs_init_class */ nullptr,
                                       clinit_cfg->get_registers_size());
    // A `$values()` that cannot return leaves the rest of `<clinit>`
    // unreachable, and the analyses that run next require every block to be
    // reachable.
    if (inlined) {
      clinit_cfg->simplify();
    }
  }

  if (!inlined) {
    return Result::kInlineFailed;
  }

  // remove_method only detaches from the class's method list; the DexMethod
  // stays interned in RedexContext and resolvable by signature. delete_method
  // erases the ref and drops its IR, matching the inliner's post-inline
  // cleanup.
  cls->remove_method(dollar_values);
  DexMethod::delete_method(dollar_values);
  return Result::kChanged;
}

Stats run(const std::vector<DexClass*>& scope) {
  std::atomic<size_t> enums{0};
  std::atomic<size_t> changed{0};
  std::atomic<size_t> ineligible{0};
  std::atomic<size_t> inline_failed{0};

  // Safe to run per-class in parallel: each task owns a distinct enum class, so
  // the CFG edits, `remove_method` (per-class method list) and `delete_method`
  // (distinct method, plus the concurrent RedexContext maps) never collide, and
  // `inline_with_cfg` only touches the caller/callee CFGs and thread-safe
  // globals.
  walk::parallel::classes(scope, [&](DexClass* cls) {
    if (cls->is_external() || !is_enum(cls)) {
      return;
    }
    enums.fetch_add(1, std::memory_order_relaxed);

    switch (run(cls)) {
    case Result::kIneligible:
      ineligible.fetch_add(1, std::memory_order_relaxed);
      break;
    case Result::kInlineFailed:
      inline_failed.fetch_add(1, std::memory_order_relaxed);
      break;
    case Result::kChanged:
      changed.fetch_add(1, std::memory_order_relaxed);
      break;
    }
  });

  Stats stats;
  stats.enums = enums.load();
  stats.changed = changed.load();
  stats.ineligible = ineligible.load();
  stats.inline_failed = inline_failed.load();

  TRACE(ENUM, 1, "InlineEnumValues: inlined %zu of %zu enums", stats.changed,
        stats.enums);
  return stats;
}

} // namespace inline_enum_values
