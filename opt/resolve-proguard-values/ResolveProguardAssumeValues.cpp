/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ResolveProguardAssumeValues.h"

#include <optional>

#include "CFGMutation.h"
#include "ConfigFiles.h"
#include "Debug.h"
#include "DexUtil.h"
#include "MethodUtil.h"
#include "ProguardConfiguration.h"
#include "RedexContext.h"
#include "Resolver.h"
#include "Show.h"
#include "Trace.h"
#include "Walkers.h"

namespace {

// The literal that loads `value` into a register: the boolean, or 0 for null.
// nullopt when there is no value.
std::optional<int32_t> literal_of(const keep_rules::AssumeReturnValue* value) {
  if (value == nullptr) {
    return std::nullopt;
  }
  switch (value->value_type) {
  case keep_rules::AssumeReturnValue::ValueBool:
    return value->value.v;
  case keep_rules::AssumeReturnValue::ValueNull:
    return 0;
  case keep_rules::AssumeReturnValue::ValueNone:
    return std::nullopt;
  }
  not_reached();
}

} // namespace

void ResolveProguardAssumeValuesPass::run_pass(DexStoresVector& stores,
                                               ConfigFiles&,
                                               PassManager& mgr) {

  Scope scope = build_class_scope(stores);

  Stats stats = walk::parallel::methods<Stats>(scope, [&](DexMethod* method) {
    if ((method == nullptr) || !method::is_optimizable(method)) {
      return Stats{};
    }
    always_assert(method->get_code()->cfg_built());
    auto& cfg = method->get_code()->cfg();
    return process_for_code(cfg);
  });
  stats.report(mgr);
  TRACE(PGR,
        2,
        "ResolveProguardAssumeValuesPass return values changed: %zu",
        stats.method_return_values_changed);
  TRACE(PGR,
        2,
        "ResolveProguardAssumeValuesPass field values changed: %zu",
        stats.field_values_changed);
}

// Relies on L32: the value that a rule states is what the call returns or the
// field holds; Redex does not check it.
ResolveProguardAssumeValuesPass::Stats
ResolveProguardAssumeValuesPass::process_for_code(cfg::ControlFlowGraph& cfg) {

  Stats stat;
  cfg::CFGMutation mutation(cfg);

  auto ii = InstructionIterable(cfg);
  for (auto insn_it = ii.begin(); insn_it != ii.end(); ++insn_it) {
    auto* insn = insn_it->insn;
    switch (insn->opcode()) {
    case OPCODE_SGET_BOOLEAN:
    case OPCODE_SGET_OBJECT: {
      auto* field = resolve_field(insn->get_field());
      auto literal = literal_of(g_redex->get_field_value(field));
      if (!literal) {
        break;
      }

      auto move_result_it = cfg.move_result_of(insn_it);
      if (!move_result_it.is_end()) {
        auto* move_insn = move_result_it->insn;
        IRInstruction* new_insn = new IRInstruction(OPCODE_CONST);
        new_insn->set_literal(*literal)->set_dest(move_insn->dest());

        TRACE(PGR,
              5,
              "Inserting after:\n %s and %s\nWith:\n %s",
              SHOW(insn),
              SHOW(move_insn),
              SHOW(new_insn));
        mutation.insert_after(move_result_it, {new_insn});
        stat.field_values_changed++;
      }
      break;
    }
    case OPCODE_INVOKE_STATIC: {
      auto* m = insn->get_method()->as_def();
      // We consider static methods and methods that are not external.
      if ((m == nullptr) || insn->get_method()->is_external()) {
        break;
      }
      auto literal = literal_of(g_redex->get_return_value(m));
      if (!literal) {
        break;
      }

      auto move_result_it = cfg.move_result_of(insn_it);
      if (!move_result_it.is_end()) {
        auto* move_insn = move_result_it->insn;
        IRInstruction* new_insn = new IRInstruction(OPCODE_CONST);
        new_insn->set_literal(*literal)->set_dest(move_insn->dest());

        TRACE(PGR, 5, "Changing:\n %s and %s", SHOW(insn), SHOW(move_insn));
        TRACE(PGR, 5, "TO:\n %s", SHOW(new_insn));
        mutation.replace(move_result_it, {new_insn});
        stat.method_return_values_changed++;
      }
      break;
    }
    default:
      break;
    } // switch
  }
  mutation.flush();
  return stat;
}

static ResolveProguardAssumeValuesPass s_pass;
