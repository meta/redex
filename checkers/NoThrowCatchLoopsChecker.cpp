/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "NoThrowCatchLoopsChecker.h"

#include "ConcurrentContainers.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "PassManager.h"
#include "Show.h"
#include "ThrowCatchLoops.h"
#include "Trace.h"
#include "Walkers.h"

namespace redex_properties {

bool NoThrowCatchLoopsChecker::has_throw_catch_loop(const IRCode& code) {
  if (!code.cfg_built()) {
    IRCode copy(code);
    copy.build_cfg();
    return has_throw_catch_loop(copy);
  }
  return !throw_catch_loops::find_loop_headers(code.cfg()).empty();
}

void NoThrowCatchLoopsChecker::run_checker(DexStoresVector& stores,
                                           ConfigFiles& /* conf */,
                                           PassManager& mgr,
                                           bool established) {
  // The input, checked before the first pass, has no pass to set a metric for.
  const auto* pass = mgr.get_current_pass_info();
  const bool tracing = traceEnabled(PM, 1);
  if (!established || (pass == nullptr && !tracing)) {
    return;
  }
  InsertOnlyConcurrentSet<DexMethod*> found;
  walk::parallel::code(build_class_scope(stores),
                       [&](DexMethod* method, IRCode& code) {
                         if (has_throw_catch_loop(code)) {
                           found.insert(method);
                         }
                       });
  if (tracing) {
    for (auto* method : unordered_to_ordered(found, compare_dexmethods)) {
      TRACE(PM, 1, "[%s] after %s: %s", get_name(get_property()),
            pass == nullptr ? "the input" : pass->name.c_str(), SHOW(method));
    }
  }
  if (pass != nullptr) {
    mgr.set_metric("methods_with_throw_catch_loops", found.size());
  }
}

} // namespace redex_properties

static redex_properties::NoThrowCatchLoopsChecker s_checker;
