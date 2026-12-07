/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "Deleter.h"

#include "Debug.h"
#include "MethodUtil.h"
#include "ReachableClasses.h"
#include "Show.h"
#include "Trace.h"
#include "Walkers.h"

std::vector<DexMethod*> delete_methods(
    std::vector<DexClass*>& scope,
    UnorderedSet<DexMethod*>& removable,
    std::function<DexMethod*(DexMethodRef*,
                             MethodSearch search,
                             const DexMethod*)> concurrent_resolver) {
  const auto method_handle_pins = method::gather_method_handle_pins(scope);

  // if a removable candidate is invoked do not delete
  PossibleCallTargets possible_targets(scope);
  ConcurrentSet<DexMethod*> removable_to_erase;
  walk::parallel::opcodes(
      scope, [](DexMethod* /*meth*/) { return true; },
      [&](DexMethod* meth, IRInstruction* insn) {
        auto keep = [&](DexMethod* callee) {
          if (callee != nullptr && (removable.count(callee) != 0u)) {
            removable_to_erase.insert(callee);
          }
        };
        if (!opcode::is_a_method_invoke(insn->opcode())) {
          return;
        }
        auto* method_ref = insn->get_method();
        auto search = opcode_to_search(insn);
        possible_targets.for_each(method_ref, search,
                                  concurrent_resolver(method_ref, search, meth),
                                  keep);
      });
  for (auto* method : UnorderedIterable(removable_to_erase)) {
    removable.erase(method);
  }

  // if a removable candidate is referenced by an annotation do not delete
  walk::annotations(scope, [&](DexAnnotation* anno) {
    for (const auto& anno_element : anno->anno_elems()) {
      const auto& ev = anno_element.encoded_value;
      if (ev->evtype() == DEVT_METHOD) {
        DexEncodedValueMethod* evm =
            dynamic_cast<DexEncodedValueMethod*>(ev.get());
        if (evm->method()->is_def()) {
          removable.erase(evm->method()->as_def());
        }
      }
    }
  });

  std::vector<DexMethod*> deleted;
  for (auto* callee : UnorderedIterable(removable)) {
    if (!callee->is_concrete()) {
      continue;
    }
    if (!method_handle_pins.can_delete(callee)) {
      continue;
    }
    if (method::is_argless_init(callee)) {
      continue;
    }
    auto* cls = type_class(callee->get_class());
    always_assert_log(cls != nullptr,
                      "%s is concrete but does not have a DexClass\n",
                      SHOW(callee));
    cls->remove_method(callee);
    DexMethod::delete_method(callee);
    deleted.push_back(callee);
    TRACE(DELMET, 4, "removing %s", SHOW(callee));
  }
  return deleted;
}
