/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ControlFlow.h"
#include "InitClassesWithSideEffects.h"

namespace init_classes {

struct Stats {
  size_t init_class_instructions{0};
  size_t init_class_instructions_removed{0};
  size_t init_class_instructions_refined{0};

  Stats& operator+=(const Stats&);
};

// Removes the init-class instructions of `cfg` that need not run: those whose
// class has already started initializing, those that would run no static
// initializer with side effects, and those followed on every path by an
// initialization of the same class, with no call and no other class
// initialization in between. It refines the class of each one it keeps
// (`InitClassesWithSideEffects::refine`). `cfg` is the code of a method
// declared by `declaring_type` (a static method if `is_static`).
// Relies on L02: when every path later initializes the same class, removing the
// init-class delays its initializer to that later point.
class InitClassPruner {
 public:
  InitClassPruner(
      const InitClassesWithSideEffects& init_classes_with_side_effects,
      bool is_static,
      const DexType* declaring_type,
      cfg::ControlFlowGraph& cfg);

  const Stats& get_stats() const { return m_stats; }

  void apply();

 private:
  void apply_forward();
  void apply_backward();
  const InitClassesWithSideEffects& m_init_classes_with_side_effects;
  bool m_is_static;
  const DexType* m_declaring_type;
  cfg::ControlFlowGraph& m_cfg;
  Stats m_stats;
};

} // namespace init_classes
