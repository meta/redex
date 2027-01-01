/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "BreakThrowCatchLoops.h"

#include <map>
#include <memory>
#include <vector>

#include "ControlFlow.h"
#include "DexClass.h"
#include "DexPosition.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodUtil.h"
#include "PassManager.h"
#include "SourceBlocks.h"
#include "SourceBlocksUtils.h"
#include "ThrowCatchLoops.h"
#include "Walkers.h"

namespace {

// Returns the source block that counts `b`'s entries: the first one, or nullptr
// if there is none or an instruction that can throw comes before it.
SourceBlock* get_entry_source_block(cfg::Block* b) {
  for (auto& mie : *b) {
    if (mie.type == MFLOW_SOURCE_BLOCK) {
      return mie.src_block.get();
    }
    if (mie.type == MFLOW_OPCODE && opcode::can_throw(mie.insn->opcode())) {
      break;
    }
  }
  return nullptr;
}

// Creates a synthetic source block that counts `b`'s entries, with unknown
// values if no source block of `b` does; nullptr if `b` has no source block.
std::unique_ptr<SourceBlock> make_entry_source_block(cfg::Block* b) {
  if (auto* entries = get_entry_source_block(b)) {
    return source_blocks::clone_as_synthetic(entries);
  }
  auto* later = source_blocks::get_first_source_block(b);
  return later == nullptr ? nullptr
                          : source_blocks::clone_as_synthetic(
                                later, nullptr, SourceBlock::Val::none());
}

// Splits `handler` right after its `move-exception`. Both halves run equally
// often, and the layout can separate them, so both should have a source block
// that counts `handler`'s entries, and a position:
// - Source blocks in front of the `move-exception` stay there, and the second
//   half gets a synthetic copy of the last one, unless it starts with its own.
// - Without those, the source block that counts the second half's entries moves
//   behind the `move-exception` and leaves a synthetic copy. If all of that
//   half's source blocks come after an instruction that can throw, the first
//   half gets a synthetic one with unknown values.
// - The second half gets the position in front of the `move-exception`, unless
//   it starts with its own.
void split_after_move_exception(cfg::ControlFlowGraph& cfg,
                                cfg::Block* handler) {
  auto move_exception = handler->get_first_insn();
  auto* rest = cfg.split_block(handler, move_exception);
  if (auto* before = source_blocks::get_last_source_block_before(
          handler, move_exception)) {
    if (auto at = source_blocks::first_uncovered_insn(rest, rest->begin())) {
      rest->insert_before(*at, source_blocks::clone_as_synthetic(before));
    }
  } else if (auto* entries = get_entry_source_block(rest)) {
    handler->insert_after(move_exception,
                          std::make_unique<SourceBlock>(*entries));
    entries->id = SourceBlock::kSyntheticId;
    entries->next = nullptr;
  } else if (auto unknown = make_entry_source_block(rest)) {
    handler->insert_after(move_exception, std::move(unknown));
  }
  auto* pos =
      cfg.get_dbg_pos(handler->to_cfg_instruction_iterator(move_exception));
  if (pos != nullptr && rest->get_first_insn_before_position() != rest->end()) {
    cfg.insert_before(rest, rest->begin(), std::make_unique<DexPosition>(*pos));
  }
}

// Creates a catch block that can take over throw edges into `handler`; see
// BreakThrowCatchLoops.h.
cfg::Block* add_catch_block(cfg::ControlFlowGraph& cfg, cfg::Block* handler) {
  if (handler->starts_with_move_exception()) {
    if (handler->num_opcodes() > 1) {
      split_after_move_exception(cfg, handler);
    }
    auto* copy = cfg.duplicate_block(handler);
    cfg.copy_succ_edges(handler, copy);
    return copy;
  }
  auto* nop_block = cfg.create_block();
  nop_block->push_back(new IRInstruction(OPCODE_NOP));
  if (auto entries = make_entry_source_block(handler)) {
    nop_block->insert_before(nop_block->begin(), std::move(entries));
  }
  cfg.add_edge(nop_block, handler, cfg::EDGE_GOTO);
  return nop_block;
}

// Moves the closing throws of all `headers` to new catch blocks, one for each
// catch block that they go to.
void break_loops(cfg::ControlFlowGraph& cfg,
                 const std::vector<std::vector<cfg::Edge*>>& headers,
                 BreakThrowCatchLoopsPass::Stats& stats) {
  std::map<cfg::BlockId, cfg::Block*> new_blocks;
  for (const auto& closing_throws : headers) {
    for (auto* edge : closing_throws) {
      auto* handler = edge->target();
      auto& new_block = new_blocks[handler->id()];
      if (new_block == nullptr) {
        new_block = add_catch_block(cfg, handler);
      }
      cfg.set_edge_target(edge, new_block);
    }
    stats.throw_edges_moved += closing_throws.size();
  }
  stats.catch_blocks_added += new_blocks.size();
  // A new block can be a predecessor of its handler, so it is capped first. A
  // handler can also be a predecessor of an earlier one, so there is one round
  // per handler: each carries the caps at least one handler further.
  for (size_t round = 0; round < new_blocks.size(); ++round) {
    for (const auto& [handler, new_block] : new_blocks) {
      for (auto* block : {new_block, cfg.get_block(handler)}) {
        if (source_blocks::has_source_blocks(block)) {
          source_blocks::scale_source_blocks(block);
        }
      }
    }
  }
}

} // namespace

BreakThrowCatchLoopsPass::Stats BreakThrowCatchLoopsPass::process_method(
    DexMethod* method) {
  Stats stats;
  auto& cfg = method->get_code()->cfg();
  auto headers = throw_catch_loops::find_loop_headers(cfg);
  stats.loop_headers_found = headers.size();
  // A new catch block can head a loop itself, so repeat. This ends: each round
  // raises the number of addresses that throw edges go to, since every old one
  // keeps an edge. It cannot exceed the number of throw edges, which never
  // changes.
  // No block becomes unreachable: a new block leads to the same code as its
  // handler, which keeps a throw edge or gets a `nop` that goes to it.
  while (!headers.empty()) {
    break_loops(cfg, headers, stats);
    headers = throw_catch_loops::find_loop_headers(cfg);
  }
  return stats;
}

void BreakThrowCatchLoopsPass::run_pass(DexStoresVector& stores,
                                        ConfigFiles& /* conf */,
                                        PassManager& mgr) {
  const auto stats = walk::parallel::methods_individually<Stats>(
      build_class_scope(stores), method::is_optimizable, process_method);
  mgr.incr_metric("loop_headers_found", stats.loop_headers_found);
  mgr.incr_metric("catch_blocks_added", stats.catch_blocks_added);
  mgr.incr_metric("throw_edges_moved", stats.throw_edges_moved);
}

static BreakThrowCatchLoopsPass s_pass;
