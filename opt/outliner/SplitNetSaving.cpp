/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "SplitNetSaving.h"

#include <algorithm>
#include <variant>

#include "Debug.h"
#include "IRInstruction.h"
#include "RegionPlan.h"
#include "TypeUtil.h"

namespace method_splitting_impl {

namespace {

// A non-range invoke names at most this many registers. Past it, the
// launchpad moves every argument into consecutive registers for the /range
// form, one move per register.
constexpr size_t kMaxNonRangeInvokeRegisters = 5;

// The dex code units of a `const` of `literal`.
size_t const_literal_code_units(int64_t literal) {
  return instruction_lowering::const_code_units(OPCODE_CONST, literal);
}

// Code the call block adds to the host, counted two ways. `dex` is its size in
// the dex. `compiled` sizes it the way `Block::estimate_code_units` sizes the
// evicted code it is weighed against, with every `const` at its widest form.
struct LaunchpadCost {
  size_t dex{0};
  size_t compiled{0};

  void add(size_t units) {
    dex += units;
    compiled += units;
  }

  LaunchpadCost& operator+=(const LaunchpadCost& other) {
    dex += other.dex;
    compiled += other.compiled;
    return *this;
  }
};

// The code units a region's return shape adds: in the call block, the code
// after its invoke that writes the split's result into the host's registers;
// in the split, what its `return_sites` return blocks build for that result
// before they return it.
struct ShapeCost {
  LaunchpadCost launchpad;
  size_t split{0};
};

ShapeCost region_shape_cost(const NetSavingInput::Region& region,
                            size_t return_sites) {
  ShapeCost cost;
  const auto& ret = region.plan.ret();
  const size_t move_result = opcode_code_units(OPCODE_MOVE_RESULT);
  if (std::holds_alternative<ReturnDirect>(ret)) {
    cost.launchpad.add(move_result);
  } else if (const auto* array = std::get_if<ReturnArray>(&ret)) {
    // The call block moves the array out of the result; the split puts the
    // array's size in a register for `new-array`.
    cost.launchpad.add(move_result);
    cost.split =
        const_literal_code_units(static_cast<int64_t>(array->elements.size())) +
        opcode_code_units(OPCODE_NEW_ARRAY);
    // For each element, the split stores it and the call block loads it back.
    // Both first put the element's index in a register with a `const`. The
    // call block also casts an element whose `Unpack` is `Cast`. For a `Box`
    // element the split first boxes it, with `valueOf` and its `move-result`
    // (`emit_box`), and the call block casts it to the wrapper and unboxes it,
    // with `xxxValue` and its `move-result` (`emit_unbox`).
    for (size_t i = 0; i < array->elements.size(); i++) {
      const size_t index = const_literal_code_units(static_cast<int64_t>(i));
      cost.launchpad.dex += index + opcode_code_units(OPCODE_AGET);
      cost.launchpad.compiled +=
          opcode_code_units(OPCODE_CONST) + opcode_code_units(OPCODE_AGET);
      cost.split += index + opcode_code_units(OPCODE_APUT);
      switch (array->elements[i].unpack) {
      case Unpack::Plain:
        break;
      case Unpack::Cast:
        cost.launchpad.add(opcode_code_units(OPCODE_CHECK_CAST));
        break;
      case Unpack::Box:
        cost.launchpad.add(opcode_code_units(OPCODE_CHECK_CAST) +
                           opcode_code_units(OPCODE_INVOKE_VIRTUAL) +
                           move_result);
        cost.split += opcode_code_units(OPCODE_INVOKE_STATIC) + move_result;
        break;
      }
    }
    // Each return block builds the array.
    cost.split *= return_sites;
  } else if (const auto* selector = std::get_if<ReturnSelector>(&ret)) {
    // The split returns the index of the exit it left by: a `const` of that
    // index precedes the return of each return block. The call block branches
    // on the index with an `if` for two exits. For n >= 3 it uses a `switch`
    // over the values 0..n-2, with the last exit as its default, and the cost
    // includes the switch's payload.
    const size_t n = selector->n;
    always_assert(n >= 2);
    size_t dispatch = opcode_code_units(OPCODE_IF_EQZ);
    if (n > 2) {
      instruction_lowering::CaseKeysExtentBuilder selector_keys;
      for (size_t i = 0; i + 1 < n; i++) {
        selector_keys.insert(static_cast<int32_t>(i));
      }
      dispatch = switch_dispatch_code_units(selector_keys,
                                            /*selector_live=*/true);
    }
    cost.launchpad.add(move_result + dispatch);
    always_assert(region.selectors.size() == return_sites);
    for (const size_t i : region.selectors) {
      always_assert(i < n);
      cost.split += const_literal_code_units(static_cast<int64_t>(i));
    }
  }
  return cost;
}

} // namespace

size_t opcode_code_units(IROpcode op) { return IRInstruction(op).size(); }

size_t dex_code_units(const IRInstruction* insn) {
  const auto op = insn->opcode();
  if (op != OPCODE_CONST && op != OPCODE_CONST_WIDE) {
    return insn->size();
  }
  const auto units =
      instruction_lowering::const_code_units(op, insn->get_literal());
  redex_assert(units <= insn->size());
  return units;
}

size_t dex_code_units(const cfg::Block* b) {
  size_t units = b->estimate_code_units();
  for (const auto& mie : ir_list::ConstInstructionIterable(b)) {
    units -= mie.insn->size() - dex_code_units(mie.insn);
  }
  return units;
}

SwitchPartition partition_switch(
    const cfg::Block* sw, const UnorderedSet<cfg::BlockId>& grouped_heads) {
  SwitchPartition partition;
  bool saw_default = false;
  for (const auto* e : sw->succs()) {
    if (e->type() == cfg::EDGE_THROW) {
      continue;
    }
    const bool grouped = grouped_heads.contains(e->target()->id());
    if (e->type() == cfg::EDGE_BRANCH) {
      always_assert(e->case_key());
      partition.all.insert(*e->case_key());
      (grouped ? partition.grouped : partition.kept).insert(*e->case_key());
      continue;
    }
    always_assert(e->type() == cfg::EDGE_GOTO && !e->case_key());
    always_assert(!saw_default);
    saw_default = true;
    partition.default_grouped = grouped;
  }
  return partition;
}

size_t switch_dispatch_code_units(
    const instruction_lowering::CaseKeysExtentBuilder& keys,
    bool selector_live) {
  if (keys.empty()) {
    return 0;
  }
  if (keys.size() == 1) {
    const auto key = keys->first_key;
    if (key == 0) {
      // ReduceGotos turns a switch with one key, 0, into `if-eqz`.
      return opcode_code_units(OPCODE_IF_EQZ);
    }
    if (!selector_live && key == static_cast<int8_t>(key)) {
      // ...and one with another key it can subtract from a dead selector into
      // `rsub-int/lit8; if-eqz`.
      return opcode_code_units(OPCODE_RSUB_INT_LIT) +
             opcode_code_units(OPCODE_IF_EQZ);
    }
  }
  return opcode_code_units(OPCODE_SWITCH) +
         keys->estimate_switch_payload_code_units();
}

size_t host_dispatch_after(const SwitchPartition& partition,
                           HostSwitchEdit edit,
                           bool selector_live) {
  const bool deletes_grouped =
      host_switch_edge_edit(edit, /*into_taken_head=*/true,
                            /*is_default=*/false) == SwitchEdgeEdit::Delete;
  return switch_dispatch_code_units(
      deletes_grouped ? partition.kept : partition.all, selector_live);
}

ClosureNetTerms split_net_saving(const NetSavingInput& input,
                                 const Config& config,
                                 bool host_compiled) {
  const auto* region = std::get_if<NetSavingInput::Region>(&input.split);
  // The edit the host's switch gets. A region's plan decides it. A suffix
  // taking several cases deletes them, because it takes the switch's edges
  // into them.
  HostSwitchEdit edit = HostSwitchEdit::None;
  if (region != nullptr) {
    edit = region->plan.host_switch_edit();
  } else if (input.dispatch) {
    edit = HostSwitchEdit::DeleteGrouped;
  }
  // With per-case exits, the host gets one call block per distinct
  // continuation: the switch edges into cases that continue at one block
  // share a call block.
  size_t launchpads = 1;
  if (region != nullptr) {
    if (const auto* per_case = std::get_if<ExitPerCase>(&region->plan.exit())) {
      launchpads = per_case->continuations;
    }
  }
  // Code the call blocks add to the host. It costs dex, and in a compiled host
  // it is compiled code added back.
  LaunchpadCost hot;
  // Code that costs dex only: the split's metadata and the code its body
  // gains, the duplicated code, and the parts of a launchpad that are not
  // compiled code.
  const size_t return_units = opcode_code_units(OPCODE_RETURN);
  const size_t move_result = opcode_code_units(OPCODE_MOVE_RESULT);
  size_t dex_only = config.net_cu_method_metadata +
                    config.net_cu_load_param * input.passed_args +
                    input.recreated_defs + return_units * input.return_sites +
                    input.duplicated;
  const size_t spill =
      input.passed_arg_registers > kMaxNonRangeInvokeRegisters
          ? input.passed_arg_registers * config.net_cu_range_spill_per_reg
          : 0;
  hot.add(launchpads * (opcode_code_units(OPCODE_INVOKE_STATIC) + spill));
  if (region == nullptr) {
    hot.add(return_units +
            (std::get<NetSavingInput::Suffix>(input.split).returns_value
                 ? move_result
                 : 0));
  } else {
    dex_only += launchpads * opcode_code_units(OPCODE_GOTO);
    const auto shape = region_shape_cost(*region, input.return_sites);
    hot += shape.launchpad;
    dex_only += shape.split;
  }
  // A split taking several cases of a switch starts with a copy of it over
  // the cases it takes. The host's switch sheds what the edit removes. It can
  // also grow, which counts as a negative shed: when the edit leaves the
  // selector live, a one-key switch cannot shrink to `rsub-int/lit8; if-eqz`.
  int64_t host_dispatch_shed = 0;
  if (input.dispatch) {
    const auto& partition = input.dispatch->partition;
    dex_only += switch_dispatch_code_units(
        partition.grouped, input.dispatch->selector_live_in_split);
    if (region != nullptr && !partition.default_grouped) {
      if (const auto* direct = std::get_if<ReturnDirect>(&region->plan.ret())) {
        // The copied switch's default returns a dummy value: a `const`, or a
        // `const-wide`, of 0.
        dex_only += instruction_lowering::const_code_units(
            type::is_wide_type(direct->value.type) ? OPCODE_CONST_WIDE
                                                   : OPCODE_CONST,
            0);
      }
    }
    host_dispatch_shed =
        static_cast<int64_t>(
            host_dispatch_after(partition, HostSwitchEdit::None,
                                input.dispatch->selector_live_in_host_before)) -
        static_cast<int64_t>(host_dispatch_after(
            partition, edit, input.dispatch->selector_live_in_host_after));
  }
  // The shed counts as SAVED even though the host's switch is hot. It is
  // compiled code the host no longer holds, so the OAT shrinks by it, and no
  // code moves into the interpreter for it.
  const auto before = static_cast<int64_t>(input.compiled_copies);
  const auto after = input.copies_after
                         ? static_cast<int64_t>(input.copies_after->copies)
                         : before;
  const auto copies = std::min(before, after);
  // The copies the split removes, each of the whole host, and those it adds,
  // each of the host it leaves.
  int64_t removed = 0;
  int64_t added = 0;
  if (input.copies_after) {
    removed = (before - copies) *
              static_cast<int64_t>(input.copies_after->host_before);
    added = (after - copies) *
            static_cast<int64_t>(input.copies_after->host_after + hot.compiled);
  }
  const auto evicted = static_cast<int64_t>(input.evicted);
  const auto saved = host_compiled
                         ? copies * (evicted + host_dispatch_shed) + removed -
                               (input.split_compiled ? evicted : 0)
                         : int64_t{0};
  const auto added_ccuc =
      host_compiled ? copies * static_cast<int64_t>(hot.compiled) + added
                    : int64_t{0};
  const auto dex_added =
      static_cast<int64_t>(hot.dex + dex_only) - host_dispatch_shed;
  return ClosureNetTerms{.saved = saved,
                         .added_ccuc = added_ccuc,
                         .dex_added = dex_added,
                         .net = static_cast<double>(config.net_oat_weight) *
                                    static_cast<double>(saved - added_ccuc) -
                                static_cast<double>(dex_added)};
}

} // namespace method_splitting_impl
