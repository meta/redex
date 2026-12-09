/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StaticFieldAccessAnalysis.h"

#include <optional>
#include <vector>

#include <sparta/AbstractDomain.h>
#include <sparta/MonotonicFixpointIterator.h>

#include "ControlFlow.h"
#include "DexUtil.h"
#include "EditableCfgAdapter.h"
#include "IRCode.h"
#include "MethodUtil.h"
#include "Resolver.h"
#include "Show.h"
#include "Timer.h"
#include "Trace.h"

namespace constant_propagation {

namespace {

// Calls `f` on each static field that `insn` reads, or writes if `writes`. An
// access is recorded as the field it resolves to; a handle accesses the field
// that ART resolves for it.
template <typename F>
void for_each_static_field_access(const IRInstruction* insn,
                                  bool writes,
                                  F&& f) {
  for_each_field_access(insn, [&](IROpcode op, DexFieldRef* field_ref,
                                  const DexMethodHandle* method_handle) {
    if (writes ? !opcode::is_an_sput(op) : !opcode::is_an_sget(op)) {
      return;
    }
    auto* field = method_handle == nullptr
                      ? resolve_field(field_ref, FieldSearch::Static)
                      : resolve_field_handle(method_handle);
    if (field != nullptr) {
      f(field);
    }
  });
}

using ClassSet = sparta::PatriciaTreeSet<const DexClass*>;

// Classes whose initialization has started on every path: the set domain
// turned upside down, so join is intersection, top (which no state of this
// analysis reaches) holds no class, and bottom means that the code cannot run.
class StartedClassesDomain final
    : public sparta::AbstractDomainReverseAdaptor<
          sparta::PatriciaTreeSetAbstractDomain<const DexClass*>,
          StartedClassesDomain> {
 public:
  using AbstractDomainReverseAdaptor::AbstractDomainReverseAdaptor;

  // Some compilers do not inherit the default constructor.
  StartedClassesDomain() = default;

  // Requires a domain that is not bottom; top holds no class.
  UnorderedSet<const DexClass*> elements() const {
    UnorderedSet<const DexClass*> classes;
    if (!is_top()) {
      for (const auto* cls : unwrap().elements()) {
        classes.insert(cls);
      }
    }
    return classes;
  }
};

// Which classes have started initializing whenever a block of `clinit` is
// entered: those that had on entry to `clinit`, and those that the
// instructions on every path to the block have started. An instruction counts
// only on its normal exit: when it throws, it may have thrown before
// attempting the initialization, for example on a linking error, so a throw
// edge adds nothing. An instruction that may start an initializer may throw,
// so in a try region it ends its block: a throw edge drops only the
// instruction that threw.
//
// Not InitClassForwardFixpointIterator: that tracks only classes with side
// effects (InitClassesWithSideEffects), and it counts an instruction whose
// throw edge is taken.
class StartedClassesFixpointIterator final
    : public sparta::MonotonicFixpointIterator<cfg::GraphInterface,
                                               StartedClassesDomain> {
 public:
  explicit StartedClassesFixpointIterator(const cfg::ControlFlowGraph& cfg)
      : MonotonicFixpointIterator(cfg) {}

  // Adds the classes whose initialization has started once `insn` completed
  // (`get_classes_started_by`), for the code that runs after it.
  void analyze_instruction(const IRInstruction* insn,
                           StartedClassesDomain* started) const {
    for (const auto* started_cls : get_classes_started_by(insn)) {
      started->unwrap().add(started_cls);
    }
  }

  // A block's instructions count on its outgoing edges.
  void analyze_node(const NodeId& /* block */,
                    StartedClassesDomain* /* started */) const override {}

  StartedClassesDomain analyze_edge(
      const EdgeId& edge,
      const StartedClassesDomain& started_at_exit) const override {
    auto started = started_at_exit;
    if (edge->type() != cfg::EDGE_THROW) {
      for (const auto& mie : InstructionIterable(edge->src())) {
        analyze_instruction(mie.insn, &started);
      }
    }
    return started;
  }
};

} // namespace

call_graph::Graph build_class_init_graph(const Scope& scope) {
  Timer t("Build class init graph");
  auto graph = call_graph::Graph(
      ClassInitStrategy(*method_override_graph::build_graph(scope), scope));
  return graph;
}

StaticFieldAccessAnalysis::StaticFieldAccessAnalysis(
    const call_graph::Graph& call_graph,
    const method_override_graph::Graph& method_override_graph,
    const UnorderedSet<std::string>& allowed_opaque_callee_names)
    : StaticFieldAccessAnalysis(
          call_graph,
          [&method_override_graph]() -> const method_override_graph::Graph& {
            return method_override_graph;
          },
          allowed_opaque_callee_names) {}

StaticFieldAccessAnalysis::StaticFieldAccessAnalysis(
    const call_graph::Graph& call_graph,
    std::function<const method_override_graph::Graph&()> method_override_graph,
    const UnorderedSet<std::string>& allowed_opaque_callee_names)
    : m_graph(call_graph),
      m_method_override_graph(std::move(method_override_graph)) {

  // By default, the analysis gives up when it sees a true virtual callee.
  // However, we can allow some methods to be treated as if no field is read
  // from the callees so the analysis gives up less often. For writes they are
  // code the analysis cannot see, which may write any field.
  for (const auto& name : UnorderedIterable(allowed_opaque_callee_names)) {
    DexMethodRef* callee = DexMethod::get_method(name);
    if (callee != nullptr) {
      m_allowed_opaque_callees.emplace(callee);
    }
  }
}

/*
 * This analysis is an interprocedural analysis that collects all static field
 * reads, or writes, from the current method, the methods it calls and the
 * class initializers its instructions start.
 */

StaticFieldAccessAnalysis::Result StaticFieldAccessAnalysis::analyze_reads(
    const DexMethod* method) {
  // Reads assume nothing has started: counting an initializer that cannot run
  // again only adds reads, which costs precision, not correctness.
  return accesses_in_context(analyze(method, Access::Read), Access::Read,
                             /* started */ {});
}

StaticFieldAccessAnalysis::Summary StaticFieldAccessAnalysis::analyze(
    const DexMethod* method, Access access) {
  UnorderedSet<const DexMethod*> pending;

  Summary last{Result::bottom(), {}};
  while (true) {
    Summary new_result = analyze(method, access, pending);
    if (pending.count(method) == 0 || new_result == last) {
      pending.erase(method);
      m_summaries[static_cast<size_t>(access)].finalized.emplace(method);
      return new_result;
    } else {
      last = new_result;
    }
  }
}

StaticFieldAccessAnalysis::Summary StaticFieldAccessAnalysis::analyze(
    const DexMethod* method,
    Access access,
    UnorderedSet<const DexMethod*>& pending_methods) {
  auto& summaries = m_summaries[static_cast<size_t>(access)];
  // The result for `m` when it needs no analysis of its own code.
  auto known_result = [&](const DexMethod* m) -> std::optional<Summary> {
    // Every method set the analysis is given or builds names its methods.
    always_assert(m != nullptr);
    if (m->rstate.no_optimizations()) {
      // Its code at run time may differ from the code Redex sees.
      return Summary{Result::top(), {}};
    }
    if (summaries.finalized.count(m) != 0u) {
      return summaries.results.at(m);
    }
    if (m->get_code() == nullptr) {
      // `analyze` marks every method it is given as finalized, even one
      // without code, and later answers it with `summaries.results.at`, so the
      // method needs an entry. A method of the app without code is native or
      // abstract. A native method may read or write any field through JNI; an
      // abstract one also counts as writing any field, which costs only
      // precision.
      summaries.results[m] = Summary{
          access == Access::Write || is_native(m) ? Result::top() : Result(),
          {}};
      return summaries.results.at(m);
    }
    return std::nullopt;
  };
  if (auto result = known_result(method)) {
    return *result;
  }

  // A method whose code is being analyzed. Its callees are analyzed in turn
  // on an explicit stack of frames rather than by recursion, since call
  // chains can be deeper than the native stack.
  struct MethodSetRun {
    std::vector<const DexMethod*> methods;
    // Record these class initializers in `starts` instead of joining their
    // accesses: whether they run depends on the classes that have started
    // initializing.
    bool deferred{false};
  };
  struct Frame {
    const DexMethod* method{nullptr};
    Summary ret;
    bool callee_pending{false};
    bool finished{false};
    std::vector<const IRInstruction*> insns;
    size_t next_insn{0};
    // The sets of methods that the current instruction runs, each in the
    // order it is joined, and whether the instruction also runs code the
    // analysis cannot see.
    std::vector<MethodSetRun> sets;
    bool runs_unknown_code{false};
    size_t next_set{0};
    size_t next_callee{0};
  };
  std::vector<Frame> stack;

  auto push = [&](const DexMethod* m) {
    ++m_num_method_analyses;
    Frame frame;
    frame.method = m;
    auto* code = const_cast<IRCode*>(m->get_code());
    cfg_adapter::iterate_with_iterator(code, [&](const IRList::iterator& it) {
      for_each_static_field_access(
          it->insn, access == Access::Write,
          [&](const DexField* field) { frame.ret.fields.add(field); });
      frame.insns.push_back(it->insn);
      return cfg_adapter::LOOP_CONTINUE;
    });
    pending_methods.emplace(m);
    summaries.results[m] = frame.ret;
    stack.push_back(std::move(frame));
  };

  // Joins what `callee` accesses into `frame`.
  auto join = [&](Frame& frame, const DexMethod* callee,
                  const Summary& callee_result) {
    ++frame.next_callee;
    frame.ret.fields.join_with(callee_result.fields);
    frame.ret.starts.union_with(callee_result.starts);
    if (frame.ret.fields.is_top()) {
      // Top cannot grow: the summary is final even if a callee it joined is
      // still pending.
      frame.callee_pending = false;
      frame.finished = true;
      return;
    }
    if (pending_methods.count(callee) != 0u) {
      frame.callee_pending = true;
    }
  };

  push(method);
  while (true) {
    auto& frame = stack.back();
    if (!frame.finished) {
      if (frame.next_set < frame.sets.size()) {
        auto& run = frame.sets[frame.next_set];
        if (frame.next_callee == run.methods.size()) {
          ++frame.next_set;
          frame.next_callee = 0;
          continue;
        }
        const auto* callee = run.methods[frame.next_callee];
        if (run.deferred) {
          frame.ret.starts.insert(callee);
          ++frame.next_callee;
        } else if (pending_methods.count(callee) != 0u) {
          frame.callee_pending = true;
          join(frame, callee, summaries.results.at(callee));
        } else if (auto result = known_result(callee)) {
          join(frame, callee, *result);
        } else {
          // `frame` is resumed with the callee's result once it is popped.
          push(callee);
        }
        continue;
      }
      if (frame.runs_unknown_code) {
        frame.ret.fields = Result::top();
        frame.callee_pending = false;
        frame.finished = true;
        continue;
      }
      if (frame.next_insn < frame.insns.size()) {
        const auto* insn = frame.insns[frame.next_insn++];
        frame.sets.clear();
        frame.next_set = 0;
        frame.next_callee = 0;
        frame.runs_unknown_code = !for_each_method_set_run_by(
            frame.method, insn, access,
            [&](const call_graph::MethodSet& methods, bool deferred) {
              auto& run = frame.sets.emplace_back();
              run.deferred = deferred;
              for (const DexMethod* m : UnorderedIterable(methods)) {
                run.methods.push_back(m);
              }
              return true;
            });
        continue;
      }
      frame.finished = true;
    }
    if (frame.ret.fields.is_top()) {
      // Top already covers whatever the started initializers access.
      frame.ret.starts.clear();
    }
    if (!frame.callee_pending) {
      // Nothing this summary depends on is still being computed, so it is
      // final.
      pending_methods.erase(frame.method);
      summaries.finalized.emplace(frame.method);
    }
    summaries.results[frame.method] = frame.ret;
    if (stack.size() == 1) {
      return frame.ret;
    }
    const auto* callee = frame.method;
    auto callee_result = frame.ret;
    stack.pop_back();
    join(stack.back(), callee, callee_result);
  }
}

const StaticFieldAccessAnalysis::Reach& StaticFieldAccessAnalysis::get_reach(
    const DexMethod* clinit, Access access) {
  auto& reaches = m_reaches[static_cast<size_t>(access)];
  auto it = reaches.find(clinit);
  if (it != reaches.end()) {
    return it->second;
  }
  Reach reach;
  std::vector<const DexMethod*> work{clinit};
  UnorderedSet<const DexMethod*> visited{clinit};
  while (!work.empty()) {
    const auto* m = work.back();
    work.pop_back();
    if (m != clinit) {
      auto known = reaches.find(m);
      if (known != reaches.end()) {
        reach.fields.join_with(known->second.fields);
        reach.classes.union_with(known->second.classes);
        continue;
      }
    }
    reach.classes.insert(m->get_class());
    auto summary = analyze(m, access);
    reach.fields.join_with(summary.fields);
    for (const auto* start : summary.starts) {
      if (visited.insert(start).second) {
        work.push_back(start);
      }
    }
  }
  return reaches.emplace(clinit, std::move(reach)).first->second;
}

StaticFieldAccessAnalysis::Result
StaticFieldAccessAnalysis::accesses_in_context(
    const Summary& summary,
    Access access,
    const UnorderedSet<const DexClass*>& started) {
  Result ret = summary.fields;
  auto has_started = [&](const DexType* type) {
    return started.count(type_class(type)) != 0u;
  };
  std::vector<const DexMethod*> work;
  UnorderedSet<const DexMethod*> visited;
  auto add = [&](const ClinitSet& clinits) {
    for (const auto* clinit : clinits) {
      if (!has_started(clinit->get_class()) && visited.insert(clinit).second) {
        work.push_back(clinit);
      }
    }
  };
  add(summary.starts);
  while (!work.empty() && !ret.is_top()) {
    const auto* clinit = work.back();
    work.pop_back();
    // The memoized reach holds the answer unless it reaches a class that has
    // started initializing, such as the class being initialized or one of its
    // superclasses.
    const auto& reach = get_reach(clinit, access);
    bool reaches_started =
        unordered_any_of(started, [&](const DexClass* started_cls) {
          return reach.classes.contains(started_cls->get_type());
        });
    if (!reaches_started) {
      ret.join_with(reach.fields);
      continue;
    }
    auto clinit_summary = analyze(clinit, access);
    ret.join_with(clinit_summary.fields);
    add(clinit_summary.starts);
  }
  return ret;
}

const CallsRunningNoAppCode&
StaticFieldAccessAnalysis::get_calls_running_no_app_code() {
  if (!m_calls_running_no_app_code) {
    m_calls_running_no_app_code.emplace(m_method_override_graph());
  }
  return *m_calls_running_no_app_code;
}

template <typename F>
bool StaticFieldAccessAnalysis::for_each_method_set_run_by(
    const DexMethod* method, const IRInstruction* insn, Access access, F&& f) {
  if (opcode::is_invoke_polymorphic(insn->opcode()) ||
      opcode::is_invoke_custom(insn->opcode()) ||
      (opcode::is_a_method_invoke(insn->opcode()) &&
       method::runs_method_handle_target(insn->get_method()))) {
    // The method handle or call site decides at run time what runs.
    return false;
  }
  // The class initializers an instruction starts run whatever else it runs,
  // even when it calls a method assumed to read nothing.
  call_graph::MethodSet clinits;
  for (auto* clinit : get_clinits_run_by(method, insn)) {
    clinits.insert(clinit);
  }
  if (!clinits.empty() && !f(clinits, /* deferred */ true)) {
    return true;
  }
  bool known = true;
  bool keep_going = true;
  for_each_invoke(insn, [&](IROpcode op, DexMethodRef* method_ref,
                            const DexMethodHandle* method_handle) {
    if (!keep_going) {
      return;
    }
    // A call into a class that is not part of the app (`is_external_call`),
    // or of a resolved method that is not concrete, may access any field,
    // unless the call runs no app code. An unresolved call through a class of
    // the app is not external: it can run methods of the app, e.g. the
    // implementations of an interface method declared in a superinterface
    // missing from the input.
    auto is_external_callee = [&](const DexMethod* callee) {
      return is_external_call(method_ref, callee) ||
             (callee != nullptr && !callee->is_concrete());
    };
    auto give_up = [&]() {
      TRACE(FINALINLINE, 2, "%s has opaque callees %s", SHOW(method),
            SHOW(method_ref));
      known = false;
      keep_going = false;
    };
    // True if the caller need not analyze `callee`: it is assumed to access
    // nothing, or `give_up` has made the call's accesses unknown. A method
    // excluded from optimization may run other code at run time than the code
    // Redex sees, so it may access any field. A call that runs no app code
    // writes no field of the app either. A method allowed to be opaque is
    // assumed to read none of the fields, but it is code the analysis does not
    // see, which may write any field.
    auto skip_unseen = [&](const DexMethod* callee) {
      if (callee != nullptr && callee->rstate.no_optimizations()) {
        give_up();
        return true;
      }
      if (callee != nullptr && m_allowed_opaque_callees.count(callee) != 0u) {
        if (access == Access::Write) {
          give_up();
        }
        return true;
      }
      if (is_external_callee(callee)) {
        if (!get_calls_running_no_app_code().contains(op, method_ref, callee)) {
          give_up();
        }
        return true;
      }
      return false;
    };
    bool dispatches =
        opcode::is_invoke_virtual(op) || opcode::is_invoke_interface(op);
    if (method_handle != nullptr && !dispatches) {
      // The call graph has no edges for the calls that method handles make.
      // A handle that does not dispatch runs one of these methods, which for
      // an invoke-direct handle can depend on the ART version.
      auto handle_callees =
          resolve_method_handle_callees(method_handle, method);
      if (handle_callees.empty()) {
        // Its target is unknown, unless it is external.
        if (!skip_unseen(nullptr)) {
          give_up();
        }
        return;
      }
      call_graph::MethodSet analyzed_callees;
      for (auto* callee : handle_callees) {
        if (!skip_unseen(callee)) {
          analyzed_callees.insert(callee);
        }
      }
      if (keep_going) {
        keep_going = f(analyzed_callees, /* deferred */ false);
      }
      return;
    }
    // An invoke resolves as the call graphs resolve it.
    auto* callee_method_def =
        method_handle == nullptr ? resolve_invoke_method(insn, method)
                                 : resolve_method_handle(method_handle, method);
    if (skip_unseen(callee_method_def)) {
      return;
    }
    // A call whose target is unknown, and a method handle that dispatches,
    // have no callees in the graph, so the analysis gives up on them. The
    // graph also links the call to the class initializers it may start,
    // which are joined above and are not callees.
    call_graph::MethodSet callees;
    if (method_handle == nullptr) {
      for (const auto* callee :
           UnorderedIterable(resolve_callees_in_graph(m_graph, insn))) {
        if (!method::is_clinit(callee)) {
          callees.insert(callee);
        }
      }
    }
    if (callees.empty()) {
      give_up();
      return;
    }
    // The call graph strategies link a virtual, interface or super call only
    // when it resolves with `resolve_invoke_method`, as above.
    if (dispatches || opcode::is_invoke_super(op)) {
      always_assert_log(callee_method_def != nullptr,
                        "The call graph links %s in %s, which does not resolve",
                        SHOW(method_ref), SHOW(method));
    }
    // A call that may dispatch to implementations created at run time runs
    // unknown code, and so does a call of a method that the call graph marks
    // as dynamic because it cannot list all its implementations, such as an
    // app interface method that a class implements with a method it inherits
    // from a class that is not part of the app.
    if (dispatches &&
        (m_graph.get_dynamic_methods().count(callee_method_def) != 0u ||
         method::may_have_runtime_implementations(callee_method_def))) {
      give_up();
      return;
    }
    keep_going = f(callees, /* deferred */ false);
  });
  return known;
}

StaticFieldAccessAnalysis::Summary
StaticFieldAccessAnalysis::analyze_code_run_by(const DexMethod* method,
                                               const IRInstruction* insn,
                                               Access access) {
  Summary ret;
  bool known = for_each_method_set_run_by(
      method, insn, access, [&](const auto& methods, bool deferred) {
        for (const DexMethod* m : UnorderedIterable(methods)) {
          if (deferred) {
            ret.starts.insert(m);
            continue;
          }
          auto summary = analyze(m, access);
          ret.fields.join_with(summary.fields);
          ret.starts.union_with(summary.starts);
          if (ret.fields.is_top()) {
            return false;
          }
        }
        return true;
      });
  if (!known) {
    ret.fields = Result::top();
  }
  return ret;
}

StaticFieldAccessAnalysis::ClinitReads
StaticFieldAccessAnalysis::analyze_clinit_reads(const DexClass* cls) {
  const auto* clinit = cls->get_clinit();
  always_assert_log(clinit != nullptr && clinit->get_code() != nullptr,
                    "%s has no class initializer with code", SHOW(cls));
  ClinitReads reads;
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return reads;
  }
  for (const auto& mie :
       cfg::ConstInstructionIterable(clinit->get_code()->cfg())) {
    const auto* insn = mie.insn;
    // Code that is unknown (top) may read every field of the class. As in
    // analyze_reads, nothing counts as started.
    auto at_insn =
        accesses_in_context(analyze_code_run_by(clinit, insn, Access::Read),
                            Access::Read, /* started */ {});
    at_insn.meet_with(own_fields);
    // The initializer's own reads are modeled by its own constant propagation
    // and only keep the field unencoded.
    for_each_static_field_access(insn, /* writes */ false,
                                 [&](const DexField* field) {
                                   if (field->get_class() == cls->get_type()) {
                                     reads.read_during_clinit.add(field);
                                   }
                                 });
    reads.read_during_clinit.join_with(at_insn);
    if (!at_insn.empty()) {
      reads.at_insn.emplace(insn, std::move(at_insn));
    }
  }
  return reads;
}

StaticFieldAccessAnalysis::Result
StaticFieldAccessAnalysis::analyze_reads_before_clinit(const DexClass* cls) {
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return own_fields;
  }
  Result reads;
  for (const auto* before : get_clinits_run_before(cls)) {
    reads.join_with(analyze_reads(before));
  }
  reads.meet_with(own_fields);
  return reads;
}

StaticFieldAccessAnalysis::Result
StaticFieldAccessAnalysis::analyze_writes_before_clinit(const DexClass* cls) {
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return own_fields;
  }
  // These initializers write a field of `cls` before its initializer runs
  // only when `cls` started initializing first (a write to a field of `cls`
  // would otherwise start it), so `cls` and its superclasses have started and
  // their initializers do not run again.
  UnorderedSet<const DexClass*> started;
  for (const auto* c = cls; c != nullptr;
       c = type_class(c->get_super_class())) {
    started.insert(c);
  }
  Result writes;
  for (const auto* before : get_clinits_run_before(cls)) {
    writes.join_with(accesses_in_context(analyze(before, Access::Write),
                                         Access::Write, started));
  }
  writes.meet_with(own_fields);
  return writes;
}

StaticFieldAccessAnalysis::ClinitWrites
StaticFieldAccessAnalysis::analyze_clinit_writes(const DexClass* cls) {
  return analyze_clinit_accesses(cls, ClinitAccessKind::WritesOfAllCode);
}

StaticFieldAccessAnalysis::ClinitAccesses
StaticFieldAccessAnalysis::analyze_started_clinit_accesses(
    const DexClass* cls) {
  return analyze_clinit_accesses(cls,
                                 ClinitAccessKind::AccessesOfStartedClinits);
}

StaticFieldAccessAnalysis::ClinitAccesses
StaticFieldAccessAnalysis::analyze_clinit_accesses(const DexClass* cls,
                                                   ClinitAccessKind kind) {
  const auto* clinit = cls->get_clinit();
  always_assert_log(clinit != nullptr && clinit->get_code() != nullptr,
                    "%s has no class initializer with code", SHOW(cls));
  ClinitAccesses accesses;
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  const auto& cfg = clinit->get_code()->cfg();
  auto has_entry = [&](const IRInstruction* insn) {
    if (opcode::is_an_invoke(insn->opcode())) {
      return kind == ClinitAccessKind::WritesOfAllCode;
    }
    return !get_clinits_run_by(clinit, insn).empty();
  };
  // Skips the per-block analysis when no instruction gets an entry.
  if (std::none_of(cfg::ConstInstructionIterable(cfg).begin(),
                   cfg::ConstInstructionIterable(cfg).end(),
                   [&](const auto& mie) { return has_entry(mie.insn); })) {
    return accesses;
  }
  StartedClassesFixpointIterator started_at_block(cfg);
  const auto started_on_entry_classes =
      get_classes_started_initializing(clinit);
  ClassSet started_on_entry_set;
  for (const auto* started_cls : UnorderedIterable(started_on_entry_classes)) {
    started_on_entry_set.insert(started_cls);
  }
  const StartedClassesDomain started_on_entry(std::move(started_on_entry_set));
  started_at_block.run(started_on_entry);
  for (auto* block : cfg.blocks()) {
    auto started = started_at_block.get_entry_state_at(block);
    if (started.is_bottom()) {
      // The block cannot run; its instructions still get entries, as at the
      // start of the initializer, so that every instruction that may run other
      // code has one.
      started = started_on_entry;
    }
    for (const auto& mie : InstructionIterable(block)) {
      const auto* insn = mie.insn;
      if (has_entry(insn)) {
        const auto started_classes = started.elements();
        auto at_insn = accesses_in_context(
            analyze_code_run_by(clinit, insn, Access::Write), Access::Write,
            started_classes);
        if (kind == ClinitAccessKind::AccessesOfStartedClinits &&
            !at_insn.is_top()) {
          at_insn.join_with(accesses_in_context(
              analyze_code_run_by(clinit, insn, Access::Read), Access::Read,
              started_classes));
        }
        // Top stays distinct from the set of all the class's fields: for
        // unknown code, a caller still keeps the fields that only this
        // initializer writes.
        if (!at_insn.is_top()) {
          at_insn.meet_with(own_fields);
        }
        accesses.emplace(insn, std::move(at_insn));
      }
      // The instructions after it in the block run only if it completed.
      started_at_block.analyze_instruction(insn, &started);
    }
  }
  return accesses;
}

} // namespace constant_propagation
