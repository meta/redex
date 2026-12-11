/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <array>
#include <functional>
#include <optional>
#include <string>

#include <sparta/PatriciaTreeSet.h>
#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "CallGraph.h"
#include "ClassInitStrategy.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "MethodOverrideGraph.h"
#include "Purity.h"

class IRInstruction;

namespace constant_propagation {

/*
 * The static fields that a method and the code it runs -- the methods it
 * calls and the class initializers it starts -- may read, or may write.
 * Relies on L12: the fields that class-loader code reads or
 * writes when an instruction resolves a type are not counted.
 *
 * These may read any of the fields: a call into a class that is not part of
 * the app (`is_external_call`) unless it runs no app code
 * (`CallsRunningNoAppCode`), which Redex assumes of methods of classes that
 * are not part of the app, relying on L02, but not of a call that may dispatch
 * to a method of the app that overrides one; a native method of the app,
 * through JNI; a method excluded from optimization, since it may run other code
 * at run time than the code Redex sees; and code decided at run time. A method
 * allowed to be opaque is assumed to read none.
 *
 * For writes, every kind of code above, and methods allowed to be opaque, may
 * write any field: the analysis does not look at their code, so a write
 * summary that reaches one is top. A call that runs no app code writes none
 * of them; the class initializers it may start count separately.
 *
 * Not thread-safe: summaries are computed on demand and memoized.
 */
class StaticFieldAccessAnalysis {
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
   *
   * Keeps L22: if A's initializer starts B's, and B's reads a field of A,
   * `at_insn` and `read_during_clinit` include that field: B's initializer may
   * read it before A's finishes.
   */
  struct ClinitReads {
    UnorderedMap<const IRInstruction*, Result> at_insn;
    Result read_during_clinit;
  };

  /*
   * For instructions of a class initializer that may run other code (calls,
   * and instructions other than calls that may start other class
   * initializers), the fields of its class that this code may access: read,
   * write or both, as the query asks; top if it may run code whose accesses
   * the analysis cannot see. Each query says which instructions get entries;
   * an instruction without one, such as one added after the analysis, may run
   * any code. The keys are valid while the initializer's code is unchanged. An
   * entry leaves out the class initializers of the classes that have started
   * initializing on every path to the instruction.
   */
  using ClinitAccesses = UnorderedMap<const IRInstruction*, Result>;

  // `ClinitAccesses` holding the fields that the code may write.
  using ClinitWrites = ClinitAccesses;

  // `method_override_graph` must cover the whole app, as
  // `CallsRunningNoAppCode` requires, also when `call_graph` covers only some
  // of its classes. A virtual, interface or super call that `call_graph` links
  // to a method other than a class initializer must resolve with
  // `resolve_invoke_method` from the method that holds it, as the call graph
  // strategies resolve the calls they link; the analysis asserts this, and
  // code rewritten after the graph was built must keep it. Calls into
  // classes that are not part of the app are decided before the graph is
  // consulted.
  StaticFieldAccessAnalysis(
      const call_graph::Graph& call_graph,
      const method_override_graph::Graph& method_override_graph,
      const UnorderedSet<std::string>& allowed_opaque_callee_names);

  // As above, but stores the getter and calls it first when the analysis
  // checks whether a call into a class that is not part of the app, made by an
  // invoke or by a method handle, runs no app code. Each call must return the
  // same graph, which must outlive the analysis.
  StaticFieldAccessAnalysis(
      const call_graph::Graph& call_graph,
      std::function<const method_override_graph::Graph&()>
          method_override_graph,
      const UnorderedSet<std::string>& allowed_opaque_callee_names);

  // The static fields that `method` and the code it runs may read.
  Result analyze_reads(const DexMethod* method);

  // How many times the analysis has analyzed the code of a method.
  size_t num_method_analyses() const { return m_num_method_analyses; }

  // The static fields of `cls` that the class initializers that run before its
  // own, those of its superclasses and of its superinterfaces that declare
  // default methods, may read.
  Result analyze_reads_before_clinit(const DexClass* cls);

  // The static fields of `cls` that the class initializers that run before its
  // own may write, while `cls` and its superclasses have started initializing.
  // Code whose writes the analysis cannot see counts as writing every field of
  // `cls`, so the result is never top.
  Result analyze_writes_before_clinit(const DexClass* cls);

  // Requires `cls` to have a class initializer with code.
  ClinitReads analyze_clinit_reads(const DexClass* cls);

  // Requires `cls` to have a class initializer with code. Every call and every
  // instruction that may start another class initializer gets an entry.
  ClinitWrites analyze_clinit_writes(const DexClass* cls);

  // For a caller that tracks the contents of the arrays the fields hold: per
  // instruction of the class initializer of `cls` that may start other class
  // initializers, other than a call, the fields of `cls` that those may read
  // or write, since code that reads a field may change its array. Calls get no
  // entry, so such a caller counts a call as accessing every field. Requires
  // `cls` to have a class initializer with code.
  ClinitAccesses analyze_started_clinit_accesses(const DexClass* cls);

 private:
  enum class Access : size_t { Read = 0, Write = 1 };

  // What `analyze_clinit_accesses` answers: the writes of the code that every
  // call and every instruction that may start a class initializer runs, or
  // the reads and writes of the class initializers that instructions other
  // than calls start.
  enum class ClinitAccessKind { WritesOfAllCode, AccessesOfStartedClinits };

  using ClinitSet = sparta::PatriciaTreeSet<const DexMethod*>;
  using TypeSet = sparta::PatriciaTreeSet<const DexType*>;

  /*
   * What a method and the code it runs may access: `fields` holds only what
   * the method and its callees access, and `starts` the class initializers
   * that they may start. Whether such an initializer runs depends on which
   * classes have started initializing, so the accesses of the initializers
   * are added per context (`accesses_in_context`).
   */
  struct Summary {
    Result fields;
    ClinitSet starts;

    bool operator==(const Summary& other) const {
      return fields == other.fields && starts.equals(other.starts);
    }
  };

  struct Summaries {
    UnorderedMap<const DexMethod*, Summary> results;
    UnorderedSet<const DexMethod*> finalized;
  };

  // The fields that a class initializer and the initializers it may start,
  // transitively, access, regardless of which classes have started
  // initializing, and those initializers' classes.
  struct Reach {
    Result fields;
    TypeSet classes;
  };

  const call_graph::Graph& m_graph;
  std::function<const method_override_graph::Graph&()> m_method_override_graph;
  std::array<Summaries, 2> m_summaries;
  std::array<UnorderedMap<const DexMethod*, Reach>, 2> m_reaches;
  size_t m_num_method_analyses{0};
  UnorderedSet<const DexMethodRef*> m_allowed_opaque_callees;
  // Built on first use, since it needs the override graph.
  std::optional<CallsRunningNoAppCode> m_calls_running_no_app_code;

  const CallsRunningNoAppCode& get_calls_running_no_app_code();

  Summary analyze(const DexMethod* method, Access access);

  Summary analyze(const DexMethod* method,
                  Access access,
                  UnorderedSet<const DexMethod*>& pending_methods);

  // What the code `insn` in `method` runs may access.
  Summary analyze_code_run_by(const DexMethod* method,
                              const IRInstruction* insn,
                              Access access);

  // The fields that the code of `summary` and the class initializers it
  // starts may access, when the classes in `started` have started
  // initializing: their initializers do not run again.
  Result accesses_in_context(const Summary& summary,
                             Access access,
                             const UnorderedSet<const DexClass*>& started);

  const Reach& get_reach(const DexMethod* clinit, Access access);

  ClinitAccesses analyze_clinit_accesses(const DexClass* cls,
                                         ClinitAccessKind kind);

  // Calls `f(methods, deferred)` on the sets of methods that `insn` in
  // `method` may run whose accesses the analysis can see: first the class
  // initializers it may start, then its callees, until `f` returns false.
  // `deferred` is true for the class initializers: the caller records them
  // instead of joining their accesses. Returns false if
  // `insn` may run code whose accesses are unknown: code decided at run time,
  // or, for writes, code the analysis cannot see. If `f` stops first, it
  // returns true without looking at the rest, which is safe because every
  // caller's `f` stops only once its result is top.
  template <typename F>
  bool for_each_method_set_run_by(const DexMethod* method,
                                  const IRInstruction* insn,
                                  Access access,
                                  F&& f);
};

call_graph::Graph build_class_init_graph(const Scope& scope);

} // namespace constant_propagation
