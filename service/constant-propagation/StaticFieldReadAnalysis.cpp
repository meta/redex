/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StaticFieldReadAnalysis.h"

#include <optional>
#include <vector>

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

// Calls `f` on each static field that `insn` reads. A read is recorded as the
// field it resolves to, as writes are; a handle reads the field that ART
// resolves for it.
template <typename F>
void for_each_static_field_read(const IRInstruction* insn, F&& f) {
  for_each_field_access(insn, [&](IROpcode op, DexFieldRef* field_ref,
                                  const DexMethodHandle* method_handle) {
    if (!opcode::is_an_sget(op)) {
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

} // namespace

call_graph::Graph build_class_init_graph(const Scope& scope) {
  Timer t("Build class init graph");
  auto graph = call_graph::Graph(
      ClassInitStrategy(*method_override_graph::build_graph(scope), scope));
  return graph;
}

StaticFieldReadAnalysis::StaticFieldReadAnalysis(
    const call_graph::Graph& call_graph,
    const method_override_graph::Graph& method_override_graph,
    const UnorderedSet<std::string>& allowed_opaque_callee_names)
    : m_graph(call_graph), m_calls_running_no_app_code(method_override_graph) {

  // By default, the analysis gives up when it sees a true virtual callee.
  // However, we can allow some methods to be treated as if no field is read
  // from the callees so the analysis gives up less often.
  for (const auto& name : UnorderedIterable(allowed_opaque_callee_names)) {
    DexMethodRef* callee = DexMethod::get_method(name);
    if (callee != nullptr) {
      m_allowed_opaque_callees.emplace(callee);
    }
  }
}

/*
 * This analysis is an interprocedural analysis that collects all static field
 * reads from the current method, the methods it calls and the class
 * initializers its instructions start.
 *
 * A call into a class that is not part of the app (`is_external_call`) may
 * read any static field unless it runs no app code (`CallsRunningNoAppCode`):
 * Redex assumes that methods of classes that are not part of the app run none
 * and read no static field of the app themselves (liberty "Static
 * Initializers"), but a virtual or interface call of one may dispatch to a
 * method of the app that overrides it. A native method of the app may read any
 * static field, through JNI.
 */

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze(
    const DexMethod* method) {
  UnorderedSet<const DexMethod*> pending;

  Result last = Result::bottom();
  while (true) {
    Result new_result = analyze(method, pending);
    if (pending.count(method) == 0 || new_result == last) {
      pending.erase(method);
      m_finalized.emplace(method);
      return new_result;
    } else {
      last = new_result;
    }
  }
}

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze(
    const DexMethod* method, UnorderedSet<const DexMethod*>& pending_methods) {
  // The result for `m` when it needs no analysis of its own code.
  auto known_result = [&](const DexMethod* m) -> std::optional<Result> {
    if (m == nullptr) {
      return Result{};
    }
    if (m->rstate.no_optimizations()) {
      // Its code at run time may differ from the code Redex sees.
      return Result::top();
    }
    if (m_finalized.count(m) != 0u) {
      return m_summaries.at(m);
    }
    if (m->get_code() == nullptr) {
      // The public `analyze` marks every method it is given as finalized, even
      // one without code, and later answers it with `m_summaries.at`, so the
      // method needs an entry.
      m_summaries[m] = is_native(m) ? Result::top() : Result();
      return m_summaries.at(m);
    }
    return std::nullopt;
  };
  if (auto result = known_result(method)) {
    return *result;
  }

  // A method whose code is being analyzed. Its callees are analyzed in turn
  // on an explicit stack of frames rather than by recursion, since call
  // chains can be deeper than the native stack.
  struct Frame {
    const DexMethod* method{nullptr};
    Result ret;
    bool callee_pending{false};
    bool finished{false};
    std::vector<const IRInstruction*> insns;
    size_t next_insn{0};
    // The sets of methods that the current instruction runs, each in the
    // order it is joined, and whether the instruction also runs code the
    // analysis cannot see.
    std::vector<std::vector<const DexMethod*>> sets;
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
      for_each_static_field_read(
          it->insn, [&](const DexField* field) { frame.ret.add(field); });
      frame.insns.push_back(it->insn);
      return cfg_adapter::LOOP_CONTINUE;
    });
    pending_methods.emplace(m);
    m_summaries[m] = frame.ret;
    stack.push_back(std::move(frame));
  };

  // Joins what `callee` reads into `frame`.
  auto join = [&](Frame& frame, const DexMethod* callee,
                  const Result& callee_result) {
    ++frame.next_callee;
    frame.ret.join_with(callee_result);
    if (frame.ret.is_top()) {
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
        auto& callees = frame.sets[frame.next_set];
        if (frame.next_callee == callees.size()) {
          ++frame.next_set;
          frame.next_callee = 0;
          continue;
        }
        const auto* callee = callees[frame.next_callee];
        if (pending_methods.count(callee) != 0u) {
          frame.callee_pending = true;
          join(frame, callee, m_summaries.at(callee));
        } else if (auto result = known_result(callee)) {
          join(frame, callee, *result);
        } else {
          // `frame` is resumed with the callee's result once it is popped.
          push(callee);
        }
        continue;
      }
      if (frame.runs_unknown_code) {
        frame.ret = Result::top();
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
            frame.method, insn, [&](const call_graph::MethodSet& methods) {
              auto& callees = frame.sets.emplace_back();
              for (const DexMethod* m : UnorderedIterable(methods)) {
                callees.push_back(m);
              }
              return true;
            });
        continue;
      }
      frame.finished = true;
    }
    if (!frame.callee_pending) {
      // Nothing this summary depends on is still being computed, so it is
      // final.
      pending_methods.erase(frame.method);
      m_finalized.emplace(frame.method);
    }
    m_summaries[frame.method] = frame.ret;
    if (stack.size() == 1) {
      return frame.ret;
    }
    const auto* callee = frame.method;
    auto callee_result = frame.ret;
    stack.pop_back();
    join(stack.back(), callee, callee_result);
  }
}

template <typename F>
bool StaticFieldReadAnalysis::for_each_method_set_run_by(
    const DexMethod* method, const IRInstruction* insn, F&& f) {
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
  if (!clinits.empty() && !f(clinits)) {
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
    // or of a resolved method that is not concrete, may read any field, unless
    // the call runs no app code. An unresolved call through a class of the app
    // is not external: it can run methods of the app, e.g. the implementations
    // of an interface method declared in a superinterface missing from the
    // input.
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
    // True if the caller need not analyze `callee`: it is assumed to read
    // nothing, or the call is now taken to read any field (`give_up`). A
    // method excluded from optimization may run other code at run time than
    // the code Redex sees, so it may read any field. A method allowed to be
    // opaque is assumed to read none of the fields.
    auto skip_unseen = [&](const DexMethod* callee) {
      if (callee != nullptr && callee->rstate.no_optimizations()) {
        give_up();
        return true;
      }
      if (callee != nullptr && m_allowed_opaque_callees.count(callee) != 0u) {
        return true;
      }
      if (is_external_callee(callee)) {
        if (!m_calls_running_no_app_code.contains(op, method_ref, callee)) {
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
        keep_going = f(analyzed_callees);
      }
      return;
    }
    auto* callee_method_def =
        method_handle == nullptr
            ? resolve_method(method_ref, opcode_to_search(op), method)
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
    // A call that may dispatch to implementations created at run time runs
    // unknown code.
    if (callees.empty() ||
        (dispatches && callee_method_def != nullptr &&
         method::may_have_runtime_implementations(callee_method_def))) {
      give_up();
      return;
    }
    keep_going = f(callees);
  });
  return known;
}

StaticFieldReadAnalysis::Result StaticFieldReadAnalysis::analyze_code_run_by(
    const DexMethod* method, const IRInstruction* insn) {
  Result ret;
  bool known =
      for_each_method_set_run_by(method, insn, [&](const auto& methods) {
        for (const DexMethod* m : UnorderedIterable(methods)) {
          ret.join_with(analyze(m));
          if (ret.is_top()) {
            return false;
          }
        }
        return true;
      });
  return known ? ret : Result::top();
}

StaticFieldReadAnalysis::ClinitReads StaticFieldReadAnalysis::analyze_clinit(
    const DexClass* cls) {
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
    // Code that is unknown (top) may read every field of the class.
    auto at_insn = analyze_code_run_by(clinit, insn);
    at_insn.meet_with(own_fields);
    // The initializer's own reads are modeled by its own constant propagation
    // and only keep the field unencoded.
    for_each_static_field_read(insn, [&](const DexField* field) {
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

StaticFieldReadAnalysis::Result
StaticFieldReadAnalysis::analyze_reads_before_clinit(const DexClass* cls) {
  Result own_fields;
  for (const auto* field : cls->get_sfields()) {
    own_fields.add(field);
  }
  if (own_fields.empty()) {
    return own_fields;
  }
  Result reads;
  for (const auto* before : get_clinits_run_before(cls)) {
    reads.join_with(analyze(before));
  }
  reads.meet_with(own_fields);
  return reads;
}

} // namespace constant_propagation
