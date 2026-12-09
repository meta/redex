/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>

#include "CallGraph.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"

namespace constant_propagation {

// A call graph rooted at the class initializers of some classes of the scope
// (by default, all of them).
class ClassInitStrategy final : public call_graph::SingleCalleeStrategy {
 public:
  explicit ClassInitStrategy(
      const method_override_graph::Graph& method_override_graph,
      const Scope& scope)
      : call_graph::SingleCalleeStrategy(method_override_graph, scope),
        m_root_classes(scope) {}

  // Roots the graph at the class initializers of `root_classes`, but resolves
  // calls against all of `scope`: whether a call has a single target depends
  // on the whole program. Calls `method_override_graph` only once it first
  // needs to know whether a virtual method is overridden. Keeps a reference to
  // `root_classes`, as the base class does to `scope`.
  ClassInitStrategy(std::function<const method_override_graph::Graph&()>
                        method_override_graph,
                    const Scope& scope,
                    const Scope& root_classes)
      : call_graph::SingleCalleeStrategy(std::move(method_override_graph),
                                         scope),
        m_root_classes(root_classes) {}

  // Besides calls, links each instruction to the class initializers it may
  // start, so that a graph rooted at only some of the class initializers still
  // holds all the code they may run.
  call_graph::CallSites get_callsites(const DexMethod* method) const override;

  call_graph::RootAndDynamic get_roots() const override;

 private:
  const Scope& m_root_classes;
};

} // namespace constant_propagation
