/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "RedexPropertyChecker.h"

class IRCode;

namespace redex_properties {

// While the property is established, counts after each pass the methods that
// may have a throw-catch loop (see ThrowCatchLoops.h), in the pass metric
// `methods_with_throw_catch_loops`, and names them in the trace (`TRACE=PM:1`).
// It never fails the build.
class NoThrowCatchLoopsChecker : public PropertyChecker {
 public:
  NoThrowCatchLoopsChecker() : PropertyChecker(names::NoThrowCatchLoops) {}

  void run_checker(DexStoresVector&, ConfigFiles&, PassManager&, bool) override;

  // Accepts code with or without a built CFG and leaves it unchanged.
  static bool has_throw_catch_loop(const IRCode& code);
};

} // namespace redex_properties
