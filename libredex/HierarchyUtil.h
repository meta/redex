/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConcurrentContainers.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"

namespace hierarchy_util {

/*
 * Answers whether a virtual method is known not to be overridden. For an
 * external method, count(m) is 1 if the method or its class is final. For any
 * other method, it is 1 if m is a vmethod of a class in the given Scope that
 * no non-interface method overrides in the override graph (a redeclaration in
 * a subinterface does not count), and no call of m may run a method that a
 * class inherits from a type missing from the input
 * (`method_override_graph::Graph::missing_inheritance`). It is 0 otherwise.
 */
class NonOverriddenVirtuals {
 public:
  NonOverriddenVirtuals(const Scope& scope,
                        const method_override_graph::Graph& override_graph);
  explicit NonOverriddenVirtuals(const Scope& scope)
      : NonOverriddenVirtuals(scope,
                              *method_override_graph::build_graph(scope)) {}

  size_t count(const DexMethod*) const;

 private:
  ConcurrentSet<const DexMethod*> m_non_overridden_virtuals;
};

} // namespace hierarchy_util
