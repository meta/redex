/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>

#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "CallGraph.h"
#include "ClassInitStrategy.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"
#include "Purity.h"

class IRInstruction;

namespace constant_propagation {

class StaticFieldReadAnalysis {
 public:
  using Result = sparta::PatriciaTreeSetAbstractDomain<const DexField*>;

  /*
   * Where the static fields of a class may be read while its initializer runs.
   *
   * `at_insn`: for each instruction of the initializer, the fields of the
   * class that the code it runs (the methods it calls and the class
   * initializers it starts) may read. For a field that only the initializer
   * writes (`get_clinit_only_written_fields`), that code sees its value on
   * entry to the instruction. Instructions whose code reads none of the
   * class's fields are left out. The keys point into the initializer's code,
   * so the map is valid only until that code changes.
   *
   * `read_during_clinit`: the fields that must stay unencoded. These are the
   * fields in `at_insn` plus the ones the initializer reads itself, since any
   * of these reads may run before the initializer writes the field, and
   * encoding the field would change the default value that read sees.
   * Keeping a field unencoded only when such a read can actually precede the
   * write would take a dominance check, and static fields are rarely read
   * while their class initializer runs, so it is not attempted.
   */
  struct ClinitReads {
    UnorderedMap<const IRInstruction*, Result> at_insn;
    Result read_during_clinit;
  };

  // `method_override_graph` must cover the whole app, as
  // `CallsRunningNoAppCode` requires, also when `call_graph` covers only some
  // of its classes.
  StaticFieldReadAnalysis(
      const call_graph::Graph& call_graph,
      const method_override_graph::Graph& method_override_graph,
      const UnorderedSet<std::string>& allowed_opaque_callee_names);

  // The static fields that `method` and the code it runs may read: the
  // methods it calls and the class initializers it starts.
  Result analyze(const DexMethod* method);

  // How many times the analysis has analyzed the code of a method.
  size_t num_method_analyses() const { return m_num_method_analyses; }

  // The static fields of `cls` that the class initializers that run before its
  // own, those of its superclasses and of its superinterfaces that declare
  // default methods, may read.
  Result analyze_reads_before_clinit(const DexClass* cls);

  // Requires `cls` to have a class initializer with code.
  ClinitReads analyze_clinit(const DexClass* cls);

 private:
  const call_graph::Graph& m_graph;
  UnorderedMap<const DexMethod*, Result> m_summaries;
  UnorderedSet<const DexMethod*> m_finalized;
  size_t m_num_method_analyses{0};
  UnorderedSet<const DexMethodRef*> m_allowed_opaque_callees;
  CallsRunningNoAppCode m_calls_running_no_app_code;

  Result analyze(const DexMethod* method,
                 UnorderedSet<const DexMethod*>& pending_methods);

  // The static fields that the code `insn` in `method` runs may read.
  Result analyze_code_run_by(const DexMethod* method,
                             const IRInstruction* insn);

  // Calls `f` on the sets of methods that `insn` in `method` may run: first
  // the class initializers it starts, then its callees, until `f` returns
  // false. Returns false if what `insn` runs is unknown. If `f` stops first,
  // it returns true without looking at the rest, which is safe because every
  // caller's `f` stops only once its result is top.
  template <typename F>
  bool for_each_method_set_run_by(const DexMethod* method,
                                  const IRInstruction* insn,
                                  F&& f);
};

call_graph::Graph build_class_init_graph(const Scope& scope);

} // namespace constant_propagation
