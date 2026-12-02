/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "StaticFieldReadAnalysis.h"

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
    const UnorderedSet<std::string>& allowed_opaque_callee_names)
    : m_graph(call_graph) {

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

  if (method == nullptr) {
    return {};
  }

  if (m_finalized.count(method) != 0u) {
    return m_summaries.at(method);
  }

  auto* code = const_cast<IRCode*>(method->get_code());
  if (code == nullptr) {
    // The public `analyze` marks every method it is given as finalized, even
    // one without code, and later answers it with `m_summaries.at`, so the
    // method needs an entry.
    m_summaries[method] = Result{};
    return {};
  }

  ++m_num_method_analyses;
  Result ret{};
  cfg_adapter::iterate_with_iterator(code, [&](const IRList::iterator& it) {
    for_each_static_field_read(it->insn,
                               [&](const DexField* field) { ret.add(field); });
    return cfg_adapter::LOOP_CONTINUE;
  });

  pending_methods.emplace(method);
  m_summaries[method] = ret;

  bool callee_pending = false;

  // Joins what `callees` read into `ret`; returns false once `ret` is top.
  auto join_callees = [&](const call_graph::MethodSet& callees) {
    for (const DexMethod* callee : UnorderedIterable(callees)) {
      Result callee_result;
      if (pending_methods.count(callee) != 0u) {
        callee_pending = true;
        callee_result = m_summaries.at(callee);
      } else {
        callee_result = analyze(callee, pending_methods);
      }
      ret.join_with(callee_result);
      if (ret.is_top()) {
        callee_pending = false;
        return false;
      }
      if (pending_methods.count(callee) != 0u) {
        callee_pending = true;
      }
    }
    return true;
  };

  cfg_adapter::iterate_with_iterator(code, [&](const IRList::iterator& it) {
    if (!for_each_method_set_run_by(method, it->insn, join_callees)) {
      ret = Result::top();
      callee_pending = false;
    }
    return ret.is_top() ? cfg_adapter::LOOP_BREAK : cfg_adapter::LOOP_CONTINUE;
  });
  if (!callee_pending) {
    // Nothing this summary depends on is still being computed, so it is final.
    pending_methods.erase(method);
    m_finalized.emplace(method);
  }
  m_summaries[method] = ret;
  return ret;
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
    // Like the callee of an invoke, a method that is external or allowed to
    // be opaque is assumed to read none of the fields.
    auto reads_nothing = [&](const DexMethod* callee) {
      return is_external_call(method_ref, callee) ||
             (callee != nullptr &&
              (!callee->is_concrete() ||
               m_allowed_opaque_callees.count(callee) != 0u));
    };
    auto give_up = [&]() {
      TRACE(FINALINLINE, 2, "%s has opaque callees %s", SHOW(method),
            SHOW(method_ref));
      known = false;
      keep_going = false;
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
        if (!reads_nothing(nullptr)) {
          give_up();
        }
        return;
      }
      call_graph::MethodSet analyzed_callees;
      for (auto* callee : handle_callees) {
        if (!reads_nothing(callee)) {
          analyzed_callees.insert(callee);
        }
      }
      keep_going = f(analyzed_callees);
      return;
    }
    auto* callee_method_def =
        method_handle == nullptr ? resolve_method_deprecated(
                                       method_ref, opcode_to_search(op), method)
                                 : resolve_method_handle(method_handle, method);
    if (reads_nothing(callee_method_def)) {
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
