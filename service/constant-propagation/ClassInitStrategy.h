/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "CallGraph.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"

namespace constant_propagation {

// A call graph rooted at the class initializers of the scope.
class ClassInitStrategy final : public call_graph::SingleCalleeStrategy {
 public:
  explicit ClassInitStrategy(
      const method_override_graph::Graph& method_override_graph,
      const Scope& scope)
      : call_graph::SingleCalleeStrategy(method_override_graph, scope) {}

  // Besides calls, links each instruction to the class initializers it may
  // start, so that a graph rooted at only some of the class initializers still
  // holds all the code they may run.
  call_graph::CallSites get_callsites(const DexMethod* method) const override;

  call_graph::RootAndDynamic get_roots() const override;
};

} // namespace constant_propagation
