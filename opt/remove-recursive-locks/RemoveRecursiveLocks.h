/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class DexMethod;
class IRCode;

// A pass to remove recursive locks, usually exposed during inlining.
class RemoveRecursiveLocksPass : public Pass {
 public:
  RemoveRecursiveLocksPass() : Pass("RemoveRecursiveLocksPass") {}

  std::string get_config_doc() override {
    return "Removes `monitor-enter`/`monitor-exit` pairs on an object that "
           "the method already holds locked, which typically appear after a "
           "synchronized method is inlined into a caller holding the same "
           "lock; the outermost lock is kept. Methods whose locking is not "
           "properly nested, or where the locked object cannot be traced to "
           "a single definition, are left unchanged, so it is most useful "
           "after inlining.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  // For testing, only. As long as the run will not fail, it is permissible
  // to give method=nullptr.
  static bool run(DexMethod* method, IRCode* code);
};
