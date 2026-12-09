/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ClassInitStrategy.h"

#include "DexUtil.h"
#include "EditableCfgAdapter.h"
#include "IRCode.h"
#include "MethodUtil.h"
#include "Walkers.h"

namespace constant_propagation {

call_graph::CallSites ClassInitStrategy::get_callsites(
    const DexMethod* method) const {
  auto callsites = SingleCalleeStrategy::get_callsites(method);
  const auto* code = method->get_code();
  if (code == nullptr) {
    return callsites;
  }
  cfg_adapter::iterate_with_iterator(
      const_cast<IRCode*>(code), [&](const IRList::iterator& it) {
        for (auto* clinit : get_clinits_run_by(method, it->insn)) {
          callsites.emplace_back(clinit, it->insn);
        }
        return cfg_adapter::LOOP_CONTINUE;
      });
  return callsites;
}

call_graph::RootAndDynamic ClassInitStrategy::get_roots() const {
  call_graph::RootAndDynamic root_and_dynamic;
  auto& roots = root_and_dynamic.roots;

  walk::methods(m_root_classes, [&](DexMethod* method) {
    if (method::is_clinit(method)) {
      roots.insert(method);
    }
  });
  return root_and_dynamic;
}

} // namespace constant_propagation
