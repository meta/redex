/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <sparta/AbstractDomain.h>
#include <sparta/PatriciaTreeMapAbstractEnvironment.h>
#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include <algorithm>
#include <utility>
#include <vector>

#include <boost/dynamic_bitset.hpp>

#include "BaseIRAnalyzer.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "GraphUtil.h"
#include "IROpcode.h"

namespace reaching_defs {

using Domain = sparta::PatriciaTreeSetAbstractDomain<IRInstruction*>;

using Environment = sparta::PatriciaTreeMapAbstractEnvironment<reg_t, Domain>;

using Filter = std::function<bool(const IRInstruction*)>;

/*
 * Reaching definitions per register: the environment maps vN to the
 * instructions whose write to vN may reach the current point. Registers are
 * names, not storage: an instruction defines only its dest(). Writing a wide
 * value to vN:vN+1 records a definition of vN alone, leaving vN+1's earlier
 * definitions in place; a later write to vN+1 destroys the wide value but
 * leaves vN's definitions in place.
 *
 * FixpointIterator records every instruction with a dest, moves and
 * move-results included, or the empty set if the filter rejects it.
 * MoveAwareFixpointIterator looks through moves and move-results without
 * filtering them: a move copies its source's definitions, and a move-result
 * takes those of the instruction whose result it reads.
 */
class FixpointIterator final : public ir_analyzer::BaseIRAnalyzer<Environment> {
  Filter m_filter;

 public:
  explicit FixpointIterator(const cfg::ControlFlowGraph& cfg,
                            Filter filter = nullptr)
      : ir_analyzer::BaseIRAnalyzer<Environment>(cfg),
        m_filter(std::move(filter)) {}

  void analyze_instruction(const IRInstruction* insn,
                           Environment* current_state) const override {
    if (insn->has_dest()) {
      current_state->set(insn->dest(), make_domain(insn));
    }
  }

  bool has_filter() const { return m_filter != nullptr; }

  Domain make_domain(const IRInstruction* insn) const {
    if (!m_filter || m_filter(insn)) {
      return Domain(const_cast<IRInstruction*>(insn));
    }
    return Domain();
  }
};

class MoveAwareFixpointIterator final
    : public ir_analyzer::BaseIRAnalyzer<Environment> {
  Filter m_filter;

 public:
  explicit MoveAwareFixpointIterator(const cfg::ControlFlowGraph& cfg,
                                     Filter filter = nullptr)
      : ir_analyzer::BaseIRAnalyzer<Environment>(cfg),
        m_filter(std::move(filter)) {}

  void analyze_instruction(const IRInstruction* insn,
                           Environment* current_state) const override {
    if (opcode::is_a_move(insn->opcode())) {
      current_state->set(insn->dest(), current_state->get(insn->src(0)));
    } else if (opcode::is_move_result_any(insn->opcode())) {
      current_state->set(insn->dest(), current_state->get(RESULT_REGISTER));
      current_state->set(RESULT_REGISTER, Domain::top());
    } else if (insn->has_move_result_any()) {
      current_state->set(RESULT_REGISTER, make_domain(insn));
    } else if (insn->has_dest()) {
      current_state->set(insn->dest(), make_domain(insn));
    }
  }

  bool has_filter() const { return m_filter != nullptr; }

  Domain make_domain(const IRInstruction* insn) const {
    if (!m_filter || m_filter(insn)) {
      return Domain(const_cast<IRInstruction*>(insn));
    }
    return Domain();
  }
};

/*
 * Reaching definitions of just `defs`, without looking through moves: calls
 * `on_use(def, block, insn, src_index)` for every instruction `insn` in a
 * block reachable from the entry whose source `src_index` reads the register
 * that `def` defines, while that definition may reach it. An instruction in
 * `defs` without a dest is ignored, and one listed twice counts once.
 *
 * `cfg` must have an entry block, and no element of `defs` may be null.
 * `on_use` must not change the CFG or its instructions.
 *
 * It asserts that no instruction in a reachable block reads a register that
 * may be undefined there, including a register that no instruction writes;
 * FixpointIterator gives Top for such a read. When the assertion fails,
 * `on_use` may already have run for earlier uses.
 *
 * It keeps one bit per definition plus one per register, so it costs far less
 * than FixpointIterator, which tracks every definition of every register,
 * when a caller needs the uses of only a few definitions.
 */
template <typename OnUse>
void for_each_use(const cfg::ControlFlowGraph& cfg,
                  const std::vector<IRInstruction*>& defs,
                  OnUse&& on_use) {
  // One bit per definition, rather than the sets of definitions of every
  // register. One more bit per register means "may still be undefined": it is
  // set at the entry and cleared by any definition of that register.
  UnorderedSet<const IRInstruction*> tracked;
  UnorderedMap<reg_t, std::vector<std::pair<size_t, IRInstruction*>>>
      defs_of_reg;
  for (auto* def : defs) {
    if (!def->has_dest()) {
      continue;
    }
    const size_t idx = tracked.size();
    const bool inserted = tracked.insert(def).second;
    if (inserted) {
      defs_of_reg[def->dest()].emplace_back(idx, def);
    }
  }
  const size_t num_tracked = tracked.size();
  auto undefined_bit = [&](reg_t reg) { return num_tracked + reg; };

  using Bits = boost::dynamic_bitset<>;
  // Applies the definition (if any) of `insn` to `bits`.
  auto apply = [&](const IRInstruction* insn, Bits* bits) {
    if (!insn->has_dest()) {
      return;
    }
    bits->reset(undefined_bit(insn->dest()));
    auto it = defs_of_reg.find(insn->dest());
    if (it == defs_of_reg.end()) {
      return;
    }
    for (const auto& [idx, def] : it->second) {
      bits->set(idx, def == insn);
    }
  };

  // Only blocks reachable from the entry have reaching definitions.
  auto blocks = graph::postorder_sort<cfg::GraphInterface>(cfg);
  std::reverse(blocks.begin(), blocks.end());
  // Every register up to the highest one those blocks write gets an undefined
  // bit. A higher register is written nowhere, so it is undefined on every
  // path; reads of it are caught by the bounds check below.
  size_t num_regs = 0;
  for (auto* block : blocks) {
    for (const auto& mie : InstructionIterable(block)) {
      auto* insn = mie.insn;
      if (insn->has_dest()) {
        num_regs = std::max(num_regs, size_t{insn->dest()} + 1);
      }
    }
  }
  UnorderedMap<cfg::BlockId, Bits> exit_bits;
  for (auto* block : blocks) {
    exit_bits.emplace(block->id(), Bits(num_tracked + num_regs));
  }
  auto entry_bits = [&](const cfg::Block* block) {
    Bits bits(num_tracked + num_regs);
    if (block == cfg.entry_block()) {
      bits.set(undefined_bit(0), num_regs, true);
    }
    for (auto* e : block->preds()) {
      auto it = exit_bits.find(e->src()->id());
      if (it != exit_bits.end()) {
        bits |= it->second;
      }
    }
    return bits;
  };
  // The sets only grow, so the iteration reaches the least fixpoint in any
  // order.
  bool changed;
  do {
    changed = false;
    for (auto* block : blocks) {
      auto bits = entry_bits(block);
      for (const auto& mie : InstructionIterable(block)) {
        apply(mie.insn, &bits);
      }
      auto& exit = exit_bits.at(block->id());
      if (bits != exit) {
        exit = std::move(bits);
        changed = true;
      }
    }
  } while (changed);

  for (auto* block : cfg.blocks()) {
    if (exit_bits.find(block->id()) == exit_bits.end()) {
      continue;
    }
    auto bits = entry_bits(block);
    for (const auto& mie : InstructionIterable(block)) {
      auto* insn = mie.insn;
      for (size_t s = 0; s < insn->srcs_size(); ++s) {
        auto src = insn->src(s);
        always_assert_log(src < num_regs && !bits.test(undefined_bit(src)),
                          "Undefined register v%u", src);
        auto it = defs_of_reg.find(src);
        if (it == defs_of_reg.end()) {
          continue;
        }
        for (const auto& [idx, def] : it->second) {
          if (bits.test(idx)) {
            on_use(def, block, insn, s);
          }
        }
      }
      apply(insn, &bits);
    }
  }
}

} // namespace reaching_defs
