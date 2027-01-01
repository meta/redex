/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ThrowCatchLoops.h"

#include <algorithm>
#include <map>
#include <utility>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "Dominators.h"
#include "IROpcode.h"

namespace {

using Dominators = dominators::SimpleFastDominators<cfg::GraphInterface>;
using BlockMap = UnorderedMap<cfg::Block*, cfg::Block*>;

bool throws_in_art(const cfg::Block* b) {
  auto insns = ir_list::ConstInstructionIterable(b);
  return std::any_of(insns.begin(), insns.end(), [](const auto& mie) {
    auto op = mie.insn->opcode();
    return opcode::can_throw(op) && !opcode::is_monitor_exit(op);
  });
}

// Whether `b` holds at most an `if`, which `IRCode::try_sync` drops when it
// goes to the next instruction either way.
bool may_emit_nothing(const cfg::Block* b) {
  auto first = b->get_first_insn();
  return first == b->end() ||
         (first == b->get_last_insn() &&
          opcode::is_a_conditional_branch(first->insn->opcode()));
}

// Returns the code block of `b`: where the chain of entries in `next` from `b`
// ends. Blocks with the same code block count as sharing an address.
cfg::Block* find_code_block(const BlockMap& next, cfg::Block* b) {
  auto it = next.find(b);
  return it == next.end() ? b : find_code_block(next, it->second);
}

// Builds `next`: a block gets an entry if it may emit nothing and the targets
// of its normal edges all have the same code block, other than the block
// itself. The entry is that code block, which can get its own entry later.
BlockMap find_shared_addresses(const cfg::ControlFlowGraph& cfg) {
  BlockMap next;
  size_t old_size;
  // A new entry can make the edges of another block agree, so repeat.
  do {
    old_size = next.size();
    for (auto* b : cfg.blocks()) {
      auto* code = find_code_block(next, b->goes_to());
      auto* branch = cfg.get_succ_edge_of_type(b, cfg::EDGE_BRANCH);
      if (may_emit_nothing(b) && code != nullptr && code != b &&
          (branch == nullptr ||
           find_code_block(next, branch->target()) == code)) {
        next.emplace(b, code);
      }
    }
  } while (next.size() != old_size);
  return next;
}

// Reduces `throws`, the throw edges into the catch blocks that may start at
// `code`'s address, to those that may close a loop: their source is a `u` of
// ThrowCatchLoops.h. If every thrower is one, leaves out the thrower with the
// lowest id.
void keep_closing_throws(const Dominators& dominators,
                         cfg::Block* code,
                         std::vector<cfg::Edge*>& throws) {
  std::map<cfg::BlockId, cfg::Block*> throwers;
  for (auto* e : throws) {
    throwers.emplace(e->src()->id(), e->src());
  }
  if (throwers.size() < 2) {
    // One thrower closes no loop, so skip the walk.
    throws.clear();
    return;
  }
  UnorderedSet<cfg::Block*> closing;
  for (const auto& [_, u0] : throwers) {
    // The walk below must not enter `u0` or a block that dominates it, so it
    // reaches nothing when `code` is one of them.
    UnorderedSet<cfg::Block*> seen{u0};
    bool dominated_by_thrower = false;
    auto* d = u0;
    while (!dominated_by_thrower && d != code->cfg().entry_block()) {
      d = dominators.get_idom(d);
      seen.insert(d);
      dominated_by_thrower = throwers.contains(d->id());
    }
    if (dominated_by_thrower) {
      // That thrower's walk reaches at least as much.
      continue;
    }
    std::vector<cfg::Block*> work{code};
    while (!work.empty()) {
      auto* b = work.back();
      work.pop_back();
      if (!seen.insert(b).second) {
        continue;
      }
      if (throwers.contains(b->id())) {
        closing.insert(b);
      }
      for (auto* e : b->succs()) {
        work.push_back(e->target());
      }
    }
  }
  if (closing.size() == throwers.size()) {
    closing.erase(throwers.begin()->second);
  }
  std::erase_if(throws, [&](auto* e) { return !closing.contains(e->src()); });
}

} // namespace

namespace throw_catch_loops {

std::vector<std::vector<cfg::Edge*>> find_loop_headers(
    const cfg::ControlFlowGraph& cfg) {
  // The throws into each group of catch blocks that may share an address, by
  // the id of its first one.
  std::map<cfg::BlockId, std::vector<cfg::Edge*>> throws_into;
  const auto next = find_shared_addresses(cfg);
  UnorderedMap<cfg::Block*, cfg::BlockId> first_catch_blocks;
  for (auto* b : cfg.blocks()) {
    for (auto* e : cfg.get_pred_edges_of_type(b, cfg::EDGE_THROW)) {
      auto* code = find_code_block(next, b);
      auto first = first_catch_blocks.emplace(code, b->id()).first->second;
      if (throws_in_art(e->src())) {
        throws_into[first].push_back(e);
      }
    }
  }
  if (throws_into.empty()) {
    return {};
  }
  std::vector<std::vector<cfg::Edge*>> headers;
  Dominators dominators(cfg);
  for (auto& [first, throws] : throws_into) {
    auto* code = find_code_block(next, cfg.get_block(first));
    keep_closing_throws(dominators, code, throws);
    if (!throws.empty()) {
      headers.push_back(std::move(throws));
    }
  }
  return headers;
}

} // namespace throw_catch_loops
