/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <algorithm>
#include <cstdint>

#include <sparta/ConstantAbstractDomain.h>
#include <sparta/PatriciaTreeMap.h>
#include <sparta/PatriciaTreeMapAbstractEnvironment.h>
#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "BaseIRAnalyzer.h"
#include "ConcurrentContainers.h"
#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "IRCode.h"
#include "IROpcode.h"
#include "Lazy.h"
#include "LiveRange.h"
#include "MethodOverrideGraph.h"
#include "Resolver.h"
#include "Show.h"

namespace object_escape_analysis_impl {

DexMethod* resolve_invoke_method_if_unambiguous(
    const method_override_graph::Graph& method_override_graph,
    const IRInstruction* insn,
    const DexMethod* caller);

// The methods that a call may run. `with_code` lists the methods with code
// that resolving the call and looking up its overrides finds, including
// methods marked no_optimizations; it is empty when the call does not resolve.
// `any_unknown` says that the call may run code the analysis cannot see:
// - an external or native method;
// - a method in `with_code` marked no_optimizations: the app may load a
//   different definition of its class at run time;
// - an implementation created at run time;
// - an unknown target, when the call does not resolve;
// - an unknown target, when the call may run a method that a class inherits
//   from a type that is missing from the input.
// When `any_unknown` holds, the summary of the call uses no summary of the
// methods in `with_code`: it lets every object argument escape and says
// nothing about where a returned object comes from.
struct Callees {
  std::vector<DexMethod*> with_code;
  bool any_unknown{false};
  bool operator==(const Callees& other) const;
};

using CalleesKey = std::pair<DexMethod*, const DexType*>;
using CalleesKeyHash = boost::hash<CalleesKey>;
using CalleesCache =
    InsertOnlyConcurrentMap<CalleesKey, Callees, CalleesKeyHash>[2];

const Callees* resolve_invoke_callees(
    const method_override_graph::Graph& method_override_graph,
    const IRInstruction* insn,
    const DexMethod* caller,
    CalleesCache* callees_cache);

DexMethod* resolve_invoke_inlinable_callee(
    const method_override_graph::Graph& method_override_graph,
    const IRInstruction* insn,
    const DexMethod* caller,
    CalleesCache* callees_cache,
    const std::function<const DexType*()>&
        inlinable_type_at_src_index_0_getter);

using Locations = std::vector<std::pair<DexMethod*, const IRInstruction*>>;

// The callers of each method with code, for the summary fixpoint and for
// shrinking.
//
// Callers are kept per dispatch group, that is per `Callees` object, not per
// target: a call with many targets stores its caller once. Groups are told
// apart by address, so `record` takes the `Callees` owned by a `CalleesCache`,
// which must outlive `finish`.
//
// Every recorded caller must be a method of the scope given to the
// constructor, but recorded callees may lie outside it. Frontiers list the
// methods of the scope in `walk::code` order, followed by the callees outside
// the scope in `compare_dexmethods` order.
//
// `record` may run concurrently. After `finish`, `get_initial_frontier` and
// `for_each_caller` may run concurrently; `compute_next_frontier` updates
// visit marks, so it must not run concurrently with any other call.
class Dependencies {
 public:
  explicit Dependencies(const Scope& scope);
  Dependencies(const Dependencies&) = delete;
  Dependencies& operator=(const Dependencies&) = delete;

  // Records that `caller` invokes one of `callees`. Groups with an unknown
  // callee, or without a callee with code, are ignored.
  void record(DexMethod* caller, const Callees* callees);

  // Call once, after the last `record`.
  void finish();

  // Every method that has a recorded caller.
  [[nodiscard]] std::vector<DexMethod*> get_initial_frontier() const;

  // The recorded callers of `changed_methods`, each listed once.
  [[nodiscard]] std::vector<DexMethod*> compute_next_frontier(
      const UnorderedSet<DexMethod*>& changed_methods);

  // Calls `visitor` on each recorded caller of `method`, in no particular
  // order. A caller can be visited more than once.
  void for_each_caller(DexMethod* method,
                       const std::function<void(DexMethod*)>& visitor) const;

 private:
  using Id = uint32_t;
  std::vector<DexMethod*> m_methods;
  UnorderedMap<DexMethod*, Id> m_method_ids;
  // The callers of each group while recording; `finish` moves them out.
  ConcurrentMap<const Callees*, std::vector<Id>> m_group_callers;
  // The sorted callers of each group, and the groups of each callee.
  std::vector<std::vector<Id>> m_callers;
  std::vector<std::vector<Id>> m_method_groups;
  // The epoch in which `compute_next_frontier` last visited each group and
  // method. Each call starts a new epoch; when the counter wraps, the marks
  // are cleared.
  std::vector<uint32_t> m_group_epochs;
  std::vector<uint32_t> m_method_epochs;
  uint32_t m_epoch{0};

  friend struct DependenciesTestHelper;
};

// Collect the allocations of internal classes, the invokes whose only callee
// is one method with code, the callees with code of all other invokes, and
// dependencies: for each invoke whose callees are all known, every callee with
// code maps to the invoking method.
void analyze_scope(const Scope& scope,
                   const method_override_graph::Graph& method_override_graph,
                   ConcurrentMap<const DexType*, Locations>* new_instances,
                   ConcurrentMap<DexMethod*, Locations>* single_callee_invokes,
                   InsertOnlyConcurrentSet<DexMethod*>* multi_callee_invokes,
                   Dependencies* dependencies,
                   CalleesCache* callees_cache);

// A benign method invocation can be ignored during the escape analysis.
bool is_benign(const DexMethodRef* method_ref);

// For each allocating instruction that escapes (not including returns), all
// uses by which it escapes.
using Escapes = UnorderedMap<const IRInstruction*, live_range::Uses>;

// For each object, we track which instruction might have allocated it:
// - new-instance, invoke-, and load-param-object instructions might represent
//   allocation points
// - NO_ALLOCATION is a value for which the allocation instruction is not known,
//   or it is not an object
using Domain = sparta::PatriciaTreeSetAbstractDomain<const IRInstruction*>;

// For each register that holds a relevant value, keep track of it.
using Environment = sparta::PatriciaTreeMapAbstractEnvironment<reg_t, Domain>;

struct MethodSummary {
  // A parameter is "benign" if a provided argument does not escape
  UnorderedSet<src_index_t> benign_params;

  // Whether the method returns nothing of interest, or only the result of a
  // unique instruction which allocates an object, or only a particular
  // parameter.
  std::variant<std::monostate, const IRInstruction*, src_index_t> returns;

  bool returns_allocation_or_param() const {
    return !std::holds_alternative<std::monostate>(returns);
  }

  const IRInstruction* allocation_insn() const {
    const auto* ptr = std::get_if<const IRInstruction*>(&returns);
    return ptr != nullptr ? *ptr : nullptr;
  }

  std::optional<src_index_t> returned_param_index() const {
    const auto* ptr = std::get_if<src_index_t>(&returns);
    return ptr != nullptr ? std::optional<src_index_t>(*ptr) : std::nullopt;
  }

  bool empty() const {
    return benign_params.empty() && !returns_allocation_or_param();
  }

  bool operator==(const MethodSummary& other) const {
    return benign_params == other.benign_params && returns == other.returns;
  }
};

using MethodSummaries = UnorderedMap<DexMethod*, MethodSummary>;

using MethodSummaryCache =
    InsertOnlyConcurrentMap<const Callees*, MethodSummary>;

const MethodSummary* resolve_invoke_method_summary(
    const method_override_graph::Graph& method_override_graph,
    const MethodSummaries& method_summaries,
    const IRInstruction* insn,
    const DexMethod* caller,
    CalleesCache* callees_cache,
    MethodSummaryCache* method_summary_cache);

// The analyzer computes...
// - which instructions allocate (new-instance, invoke-)
// - which allocations escape (and how)
// - which allocations return
class Analyzer final : public ir_analyzer::BaseIRAnalyzer<Environment> {
 public:
  explicit Analyzer(const method_override_graph::Graph& method_override_graph,
                    const UnorderedSet<DexClass*>& excluded_classes,
                    const MethodSummaries& method_summaries,
                    DexMethodRef* incomplete_marker_method,
                    DexMethod* method,
                    CalleesCache* callees_cache,
                    MethodSummaryCache* method_summary_cache);

  void analyze_instruction(const IRInstruction* insn,
                           Environment* current_state) const override;

  const Escapes& get_escapes() const { return m_escapes; }

  const UnorderedSet<const IRInstruction*>& get_returns() const {
    return m_returns;
  }

  // Returns set of new-instance and invoke- allocating instructions that do not
  // escape (or return).
  UnorderedSet<IRInstruction*> get_inlinables() const;

 private:
  const method_override_graph::Graph& m_method_override_graph;
  const UnorderedSet<DexClass*>& m_excluded_classes;
  const MethodSummaries& m_method_summaries;
  DexMethodRef* m_incomplete_marker_method;
  DexMethod* m_method;
  mutable Escapes m_escapes;
  mutable UnorderedSet<const IRInstruction*> m_returns;
  mutable CalleesCache* m_callees_cache;
  mutable MethodSummaryCache* m_method_summary_cache;

  bool is_incomplete_marker(const IRInstruction* insn) const {
    return insn->opcode() == OPCODE_INVOKE_STATIC &&
           insn->get_method() == m_incomplete_marker_method;
  }
};

MethodSummaries compute_method_summaries(
    Dependencies& dependencies,
    const method_override_graph::Graph& method_override_graph,
    const UnorderedSet<DexClass*>& excluded_classes,
    size_t* analysis_iterations,
    CalleesCache* callees_cache,
    MethodSummaryCache* method_summary_cache);

// For an inlinable new-instance or invoke- instruction, determine first
// resolved callee (if any), and (eventually) allocated type
std::pair<DexMethod*, const DexType*> resolve_inlinable(
    const MethodSummaries& method_summaries,
    DexMethod* method,
    const IRInstruction* insn);

} // namespace object_escape_analysis_impl
