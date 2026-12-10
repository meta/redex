/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

/*
 * MethodClosures discovers the splittable closures of a method: suffix closures
 * (the reachable set running to a return) and cold regions (single-entry
 * regions embedded in hot methods). A cold region either returns to the host at
 * one continuation or, when it has several exits, returns the index of the exit
 * it left by (its selector) for the host to dispatch on. MethodClosures builds
 * the reduced CFG and runs the dominator / post-dominator analysis that region
 * detection relies on.
 */
#include "MethodClosures.h"

#include <algorithm>
#include <iterator>

#include "Debug.h"
#include "Dominators.h"
#include "Lazy.h"
#include "Liveness.h"
#include "MethodSplittingConfig.h"
#include "MethodSplittingStats.h"
#include "MethodUtil.h"
#include "MonitorCount.h"
#include "RedexContext.h"
#include "RegionGrowth.h"
#include "Resolver.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "Trace.h"

namespace {

using namespace method_splitting_impl;

// The blocks of an initializer that put a final field of the initializer's
// own class. Such a put must stay in the initializer.
UnorderedSet<const cfg::Block*> get_blocks_with_final_field_puts(
    DexMethod* method) {
  if (!method::is_any_init(method)) {
    return {};
  }
  bool is_clinit = method::is_clinit(method);
  auto* type = method->get_class();
  auto has_unsplittable_insn = [&](const cfg::Block* block) {
    for (const auto& mie : InstructionIterable(block)) {
      auto* insn = mie.insn;
      if (is_clinit && opcode::is_an_sput(insn->opcode())) {
        auto* f = resolve_field(insn->get_field(), FieldSearch::Static);
        if (f != nullptr && f->get_class() == type && is_final(f)) {
          return true;
        }
      }
      if (!is_clinit && opcode::is_an_iput(insn->opcode())) {
        auto* f = resolve_field(insn->get_field(), FieldSearch::Instance);
        if (f != nullptr && f->get_class() == type && is_final(f)) {
          return true;
        }
      }
    }
    return false;
  };
  UnorderedSet<const cfg::Block*> res;
  for (const auto* block : method->get_code()->cfg().blocks()) {
    if (has_unsplittable_insn(block)) {
      res.insert(block);
    }
  }
  return res;
}

// Will the split block have a position before the first
// instruction, or do we need to insert one?
bool needs_pos(const IRList::iterator& begin, const IRList::iterator& end) {
  for (auto it = begin; it != end; it++) {
    switch (it->type) {
    case MFLOW_OPCODE: {
      auto op = it->insn->opcode();
      if (opcode::may_throw(op) || opcode::is_throw(op)) {
        return true;
      }
      continue;
    }
    case MFLOW_POSITION:
      return false;
    default:
      continue;
    }
  }
  return true;
}

void split_blocks(DexMethod* method,
                  cfg::ControlFlowGraph& cfg,
                  uint64_t split_block_size) {
  // TODO: Instead of "blindly" going by opcode count, instead nudge the split
  // points towards points with least live registers.
  for (auto* block : cfg.blocks()) {
    if (cfg.get_succ_edge_of_type(block, cfg::EDGE_THROW) != nullptr) {
      // don't bother
      continue;
    }
    auto ii = InstructionIterable(block);
    // We don't want to break up chains of load-param instructions, let's skip
    // over them.
    auto begin = ir_list::InstructionIterator(
        block->get_first_non_param_loading_insn(), block->end());
    if (begin == ii.end()) {
      // don't bother
      continue;
    }
    size_t count = 1;
    for (auto it = std::prev(ii.end()); it != begin; it--, count++) {
      if (count < split_block_size) {
        continue;
      }
      auto cfg_it = block->to_cfg_instruction_iterator(it);
      if (it->insn->has_move_result_any() &&
          !cfg.move_result_of(cfg_it).is_end()) {
        continue;
      }
      auto* pos = cfg.get_dbg_pos(cfg_it);
      auto* split_block = cfg.split_block(cfg_it);
      if ((pos != nullptr) &&
          needs_pos(split_block->begin(), split_block->end())) {
        // Make sure new block gets proper position
        cfg.insert_before(split_block, split_block->begin(),
                          std::make_unique<DexPosition>(*pos));
      }
      auto* template_sb = source_blocks::get_first_source_block(block);
      if ((template_sb != nullptr) &&
          (source_blocks::get_first_source_block(split_block) == nullptr)) {
        auto new_sb = source_blocks::clone_as_synthetic(template_sb, method);
        auto split_it = split_block->get_first_insn();
        split_block->insert_before(split_it, std::move(new_sb));
      }
      count = 1;
    }
  }
}

// The cfg blocks outside `region_set` that jump to the region's `entry`. They
// are read off `entry` itself, which is exact for any set of blocks; the
// outside predecessors of `entry`'s reduced node are the region's only when
// the region is a union of whole nodes.
UnorderedSet<cfg::Block*> region_srcs(
    cfg::Block* entry, const UnorderedSet<cfg::Block*>& region_set) {
  UnorderedSet<cfg::Block*> srcs;
  for (const auto* e : entry->preds()) {
    if (!region_set.contains(e->src())) {
      srcs.insert(e->src());
    }
  }
  return srcs;
}

// The reduced nodes holding a block of `blocks`, once each: with
// `region_cyclic` a region takes a cold loop whole, so several of its blocks
// belong to one node.
template <typename Block>
UnorderedSet<const ReducedBlock*> nodes_of(const ReducedControlFlowGraph& rcfg,
                                           const UnorderedSet<Block*>& blocks) {
  UnorderedSet<const ReducedBlock*> res;
  for (auto* b : UnorderedIterable(blocks)) {
    res.insert(rcfg.get_reduced_block(b));
  }
  return res;
}

} // namespace

namespace method_splitting_impl {

RegionMembers::RegionMembers(std::vector<cfg::Block*> blocks)
    : m_blocks(std::move(blocks)) {
  std::sort(m_blocks.begin(), m_blocks.end(), block_id_less);
  for (auto* b : m_blocks) {
    always_assert_log(m_ids.insert(b->id()).second, "block B%zu repeats",
                      (size_t)b->id());
  }
}

RegionMembers::RegionMembers(const std::vector<const Closure*>& members) {
  for (const auto* c : members) {
    always_assert(c->region.has_value());
    for (auto* b : c->region->members.blocks()) {
      if (m_ids.insert(b->id()).second) {
        m_blocks.push_back(b);
      }
    }
  }
}

std::vector<cfg::Edge*> RegionMembers::exit_edges() const {
  std::vector<cfg::Edge*> out;
  for (auto* b : m_blocks) {
    const auto first = out.size();
    for (auto* e : b->succs()) {
      if (!m_ids.contains(e->target()->id())) {
        out.push_back(e);
      }
    }
    // A switch can leave by several edges to one block, and the raw successor
    // list follows the order of earlier CFG edits. So edges to one block are
    // ordered by type and case key too: the default before the cases.
    std::sort(out.begin() + static_cast<std::ptrdiff_t>(first), out.end(),
              [](const cfg::Edge* a, const cfg::Edge* b) {
                if (a->target()->id() != b->target()->id()) {
                  return a->target()->id() < b->target()->id();
                }
                if (a->type() != b->type()) {
                  return a->type() < b->type();
                }
                return a->case_key() < b->case_key();
              });
  }
  return out;
}

std::vector<std::vector<cfg::Edge*>> RegionMembers::exit_sites() const {
  std::vector<std::vector<cfg::Edge*>> sites;
  for (auto* e : exit_edges()) {
    // `exit_edges` keeps a member's edges to one block next to each other.
    if (sites.empty() || sites.back().front()->src() != e->src() ||
        sites.back().front()->target() != e->target()) {
      sites.emplace_back();
    }
    sites.back().push_back(e);
  }
  return sites;
}

RegionMembers RegionMembers::in(cfg::ControlFlowGraph& cfg) const {
  RegionMembers copy;
  copy.m_ids = m_ids;
  copy.m_blocks.reserve(m_blocks.size());
  for (auto* b : m_blocks) {
    copy.m_blocks.push_back(cfg.get_block(b->id()));
  }
  return copy;
}

void normalize_cfg_for_splitting(DexMethod* method,
                                 std::optional<uint64_t> split_block_size) {
  auto* code = method->get_code();
  auto& cfg = code->cfg();
  // The loop below merges any return-only successor block into its sole
  // predecessor and deletes the successor's incoming edge. A rejoin block whose
  // only instruction is a `return` therefore does not survive: the return is
  // appended to the cold predecessor, whose branchingness becomes
  // BRANCH_RETURN, and cold-region discovery's non-return-entry filter then
  // rejects it without surfacing a useful error. A rejoin needs at least one
  // non-return instruction to survive this.
  bool changed;
  do {
    changed = false;
    for (auto* block : cfg.blocks()) {
      auto* goes_to_block = block->goes_to_only_edge();
      if (goes_to_block == nullptr) {
        continue;
      }
      auto first_insn_it = goes_to_block->get_first_insn();
      if (first_insn_it == goes_to_block->end()) {
        continue;
      }
      if (opcode::is_a_return(first_insn_it->insn->opcode())) {
        auto* last_existing_sb = source_blocks::get_last_source_block(block);
        if (last_existing_sb != nullptr && !g_redex->disable_violation_fixes) {
          // The copy goes right after the last source blocks of `block`, so it
          // takes the value of the last of them, which joins them into one
          // chain when nothing separates them
          last_existing_sb = last_existing_sb->get_last_in_chain();
        }
        auto it = goes_to_block->begin();
        while (true) {
          switch (it->type) {
          case MFLOW_OPCODE:
            block->push_back(new IRInstruction(*it->insn));
            break;
          case MFLOW_SOURCE_BLOCK: {
            auto sb_copy = std::make_unique<SourceBlock>(*it->src_block);
            if (last_existing_sb != nullptr) {
              // The source blocks chained behind the first describe the same
              // point, so each takes that value too (with
              // `disable_violation_fixes`, only the first takes the value of
              // the first of the last source blocks of `block`)
              for (auto* sb = sb_copy.get(); sb != nullptr;
                   sb = sb->next.get()) {
                source_blocks::normalize::normalize(last_existing_sb, sb,
                                                    sb->vals_size);
                if (g_redex->disable_violation_fixes) {
                  break;
                }
              }
            }
            block->insert_before(block->end(), std::move(sb_copy));
            break;
          }
          default:
            break;
          }
          if (it == first_insn_it) {
            break;
          }
          it++;
        }
        // TODO(T225634378) - When we improve our profiling data to include
        // proper hit counts, we need to gather the source blocks of
        // `goes_to_block` here and scale them down as well.
        cfg.delete_succ_edges(block);
        changed = true;
      }
    }
    cfg.remove_unreachable_blocks();
  } while (changed);
  if (split_block_size) {
    split_blocks(method, cfg, *split_block_size);
  }
}

std::shared_ptr<const ReducedControlFlowGraph> reduce_cfg(DexMethod* method) {
  auto& cfg = method->get_code()->cfg();
  // Precondition: the CFG has been normalized. An unnormalized CFG still has
  // return-only successors, and reducing over one yields a graph whose block
  // shapes disagree with what the splitter later sees -- wrong quietly, rather
  // than broken loudly. Cheap to check, so check it.
  for (auto* block : cfg.blocks()) {
    auto* goes_to = block->goes_to_only_edge();
    if (goes_to == nullptr) {
      continue;
    }
    auto first = goes_to->get_first_insn();
    always_assert_log(first == goes_to->end() ||
                          !opcode::is_a_return(first->insn->opcode()),
                      "reduce_cfg: CFG not normalized -- call "
                      "normalize_cfg_for_splitting first (%s)",
                      SHOW(method));
  }
  return std::make_shared<const ReducedControlFlowGraph>(cfg);
}

std::vector<Closure> SuffixStrategy::discover(
    DexMethod* method, const ReducedControlFlowGraph& rcfg) const {
  std::vector<Closure> closures;
  Lazy<monitor_count::Analyzer> mca([method] {
    return std::make_unique<monitor_count::Analyzer>(method->get_code()->cfg());
  });
  auto excluded_blocks =
      nodes_of(rcfg, get_blocks_with_final_field_puts(method));
  for (const auto* reduced_block : rcfg.blocks()) {
    if (reduced_block == rcfg.entry_block()) {
      continue;
    }
    bool any_throw{false};
    bool any_non_zero_monitor_count{false};
    bool too_many_targets{false};
    UnorderedSet<cfg::Block*> srcs;
    cfg::Block* target{nullptr};
    auto expanded_preds = reduced_block->expand_preds();
    for (const auto* e : UnorderedIterable(expanded_preds)) {
      if (e->type() == cfg::EDGE_THROW) {
        any_throw = true;
        break;
      }
      const auto& count = mca->get_exit_state_at(e->src());
      if (count != sparta::ConstantAbstractDomain<uint32_t>(0)) {
        any_non_zero_monitor_count = true;
        break;
      }
      srcs.insert(e->src());
      if (target != nullptr && target != e->target()) {
        too_many_targets = true;
        break;
      }
      target = e->target();
    }
    if (any_throw || any_non_zero_monitor_count || too_many_targets) {
      continue;
    }
    if (target->starts_with_move_result() ||
        target->starts_with_move_exception()) {
      // TODO: Consider splitting the block?
      continue;
    }
    auto reachable = rcfg.reachable(reduced_block);
    if (unordered_any_of(excluded_blocks,
                         [&](auto* e) { return reachable.contains(e); })) {
      continue;
    }
    // A suffix is a union of whole nodes, so its cfg blocks are exactly its
    // nodes' blocks. `srcs` above holds the cfg preds into the head node from
    // outside that node. These are also the preds of `target` from outside
    // this membership: a block reachable from the head that jumped back to
    // `target` would be in the head's SCC.
    UnorderedSet<cfg::Block*> cfg_blocks;
    for (const auto* rb : UnorderedIterable(reachable)) {
      for (const auto* b : UnorderedIterable(rb->blocks)) {
        cfg_blocks.insert(const_cast<cfg::Block*>(b));
      }
    }
    closures.push_back(Closure{
        .reduced_block = reduced_block,
        .reduced_components = std::move(reachable),
        .cfg_blocks = std::move(cfg_blocks),
        .srcs = std::move(srcs),
        .target = target,
        .region = std::nullopt,
    });
  }
  return closures;
}

std::vector<Closure> RegionStrategy::discover(
    DexMethod* method, const ReducedControlFlowGraph& rcfg) const {
  std::vector<Closure> closures;
  auto& cfg = method->get_code()->cfg();
  // SimpleFastPostDominators needs an exit block. The ReducedControlFlowGraph
  // constructor already created one: it calls calculate_exit_block on this same
  // CFG before building its mappings, so `rcfg` also holds the synthetic exit
  // block of a method with several returns. Do NOT recompute it here:
  // calculate_exit_block starts with reset_exit_block, which removes that
  // synthetic block and would leave rcfg's pointers to it dangling.
  redex_assert(cfg.exit_block() != nullptr);
  // Post-dominators and liveness each cost O(N) or more over the whole CFG.
  // Most methods have no eligible region, so build them only once a candidate
  // survives the cheap filters below.
  Lazy<PostDominators> postdoms(
      [&cfg] { return std::make_unique<PostDominators>(cfg); });
  Lazy<LivenessFixpointIterator> liveness([&cfg] {
    auto l = std::make_unique<LivenessFixpointIterator>(cfg);
    l->run({});
    return l;
  });
  Lazy<monitor_count::Analyzer> mca([method] {
    return std::make_unique<monitor_count::Analyzer>(method->get_code()->cfg());
  });
  auto excluded_blocks = get_blocks_with_final_field_puts(method);

  // Monitors. Extracting code from inside a monitor would split the monitor
  // across the invoke, so a block entered with a monitor held is refused. A
  // block that itself holds a `monitor-enter` or `monitor-exit` is refused
  // too: when the matching op stays outside the block, the split and the host
  // each hold an unbalanced monitor, which the verifier rejects. This is
  // conservative: it also refuses a self-contained synchronized block.
  //
  // The answer is per cfg block, so a block of a hot loop is not refused for a
  // `synchronized` statement elsewhere in the loop. It is memoized: the
  // regions grown from several heads can reach the same block, and the answer
  // does not depend on the head.
  UnorderedMap<const cfg::Block*, bool> monitor_excluded;
  auto is_monitor_excluded = [&](const cfg::Block* b) {
    auto it = monitor_excluded.find(b);
    if (it != monitor_excluded.end()) {
      return it->second;
    }
    bool exclude = std::any_of(
        b->preds().begin(), b->preds().end(), [&mca](const cfg::Edge* e) {
          return mca->get_exit_state_at(e->src()) !=
                 sparta::ConstantAbstractDomain<uint32_t>(0);
        });
    if (!exclude) {
      for (const auto& mie : InstructionIterable(b)) {
        auto op = mie.insn->opcode();
        if (op == OPCODE_MONITOR_ENTER || op == OPCODE_MONITOR_EXIT) {
          exclude = true;
          break;
        }
      }
    }
    monitor_excluded.emplace(b, exclude);
    return exclude;
  };

  const bool try_with_handler = m_config.region_try_with_handler;
  const bool hot_loop_interior = m_config.region_hot_loop_interior;
  // Judges hotness per block rather than per node while
  // `region_hot_loop_interior` is on. The reduced graph ORs hotness over an
  // SCC's members, so a loop with one cold branch reads as entirely hot. For a
  // single-block node both answers agree.
  auto block_is_hot = [&](const cfg::Block* b) {
    return hot_loop_interior ? is_hot(b) : rcfg.get_reduced_block(b)->is_hot;
  };
  // Why block `b` may not be part of a region, or nullopt when it may. The
  // same checks apply to the head and to every block that growing the region
  // reaches. Whether a whole node may join is decided by
  // `RegionUnits::node_admission` from this answer for each of its blocks.
  auto region_block_refusal =
      [&](cfg::Block* b) -> std::optional<BlockRefusal> {
    // The synthetic exit block holds no code; growth reaches it from a block
    // that returns or throws, and it is never a head.
    if (is_ghost_exit_block(cfg, b)) {
      return BlockRefusal::GhostExit;
    }
    if (block_is_hot(b)) {
      return BlockRefusal::Hot;
    }
    // Only the entry block itself is refused. A node taken whole is admitted
    // only if every block of it is (see `RegionUnits::node_admission`), so such
    // a node fails when it holds the entry. In a node that is not taken whole,
    // such as a loop the method starts straight into, the other blocks are
    // judged on their own.
    if (b == cfg.entry_block()) {
      return BlockRefusal::MethodEntry;
    }
    // A block that ends in a return is a suffix, not a region. A block that
    // ends in an `if` or a `switch` may join a region: emission copies the
    // branch with all its edges. Growth reaches every arm or case target and
    // puts each through this check. When the check refuses a target, control
    // would leave a single-exit candidate there before its continuation, so
    // that candidate is refused (`grow_to_rejoin`); a region with several
    // exits takes the target as one of its exits (`select_multi_exit`).
    if (b->branchingness() == opcode::BRANCH_RETURN) {
      return BlockRefusal::Return;
    }
    // A block headed by `move-exception` is a catch handler, entered only by a
    // throw edge. With `region_try_with_handler` it may be an interior block: a
    // handler reached by a throw edge from inside the region is exactly what
    // that flag exists to bring along. It is never a region's entry: the
    // split's entry block would have to `goto` it, and only a throw may enter
    // a `move-exception` block (see the loop over candidate heads below).
    if (b->starts_with_move_exception() && !try_with_handler) {
      return BlockRefusal::ResultReadingHead;
    }
    // A throw out of the region leaves the host's handler reading pre-region
    // values, since the region's register writes happened in the split's frame.
    // Regions that write nothing a reachable handler reads would be fine; we
    // don't compute that.
    //
    // Without `region_try_with_handler`, this is enforced per block: any block
    // with a throw edge at all is refused. That also refuses an edge with both
    // ends inside the region, which crosses no boundary. With the flag, the
    // question is asked of the grown region instead (see `throw_edge_crosses`).
    if (!try_with_handler) {
      auto is_throw = [](const cfg::Edge* e) {
        return e->type() == cfg::EDGE_THROW;
      };
      if (std::any_of(b->preds().begin(), b->preds().end(), is_throw) ||
          std::any_of(b->succs().begin(), b->succs().end(), is_throw)) {
        return BlockRefusal::ThrowEdge;
      }
    }
    if (is_monitor_excluded(b)) {
      return BlockRefusal::Monitor;
    }
    if (excluded_blocks.contains(b)) {
      return BlockRefusal::FinalFieldPut;
    }
    return std::nullopt;
  };
  const RegionUnits units(rcfg, m_config, region_block_refusal);
  // How many values a region may return, read by the boundary selection.
  const size_t max_live_outs = max_marshalable_live_outs(m_config);

  // Records the outcome of a head that discovery refuses. A head that
  // discovery accepts is recorded later, at its final outcome, as the region
  // closure it became.
  auto refuse = [&](const cfg::Block* seed,
                    CandidateFate fate,
                    std::optional<BlockRefusal> reason,
                    size_t code_units) {
    m_stats.record(
        SplitKind::Region,
        [&] { return std::vector<cfg::BlockId>{seed->id()}; }, std::nullopt,
        fate, code_units, /* split */ nullptr, reason);
    // Names the method of each refused head, under `--trace MS:5`. The `%.*s`
    // formats pass an explicit length because a string_view need not be
    // NUL-terminated.
    TRACE(MS, 5, "region seed %s block %zu -> %.*s%s%.*s", SHOW(method),
          (size_t)seed->id(), (int)describe(fate).size(), describe(fate).data(),
          reason ? " reason=" : "", reason ? (int)describe(*reason).size() : 0,
          reason ? describe(*reason).data() : "");
  };

  // Candidate heads: one per cold unit (a block, or a loop taken whole; see
  // `takes_whole_node`) with a hot predecessor, whose edge into the head will
  // go to the call block that calls the split. A node taken whole gives one
  // head: its only block, or for an SCC its single way in. A node that is not
  // taken whole gives one head per cold block. Growth can still add a cold
  // block with no hot predecessor, inside a region.
  //
  // A head has a hot predecessor when one of its entry block's own cfg
  // predecessors is a hot block. Both halves matter inside a loop: the node's
  // predecessors are the loop's, not the head's, and node hotness would count
  // a cold block of a hot loop as a hot predecessor.
  auto hot_fed = [&](const cfg::Block* entry, const ReducedBlock* node) {
    return std::any_of(
        entry->preds().begin(), entry->preds().end(), [&](const cfg::Edge* e) {
          return (node == nullptr || !node->blocks.contains(e->src())) &&
                 block_is_hot(e->src());
        });
  };
  struct SeedCandidate {
    const ReducedBlock* node;
    cfg::Block* entry;
    size_t code_units;
  };
  std::vector<SeedCandidate> seeds;
  for (const auto* reduced_block : rcfg.blocks()) {
    if (reduced_block->blocks.size() == 1) {
      auto* entry_block = const_cast<cfg::Block*>(
          *UnorderedIterable(reduced_block->blocks).begin());
      // The synthetic exit block holds no code; it is not a head.
      if (!is_ghost_exit_block(cfg, entry_block) &&
          !block_is_hot(entry_block) && hot_fed(entry_block, nullptr)) {
        m_stats.region_fates.candidates++;
        seeds.push_back({reduced_block, entry_block, reduced_block->code_size});
      }
      continue;
    }
    if (!units.takes_whole_node(reduced_block)) {
      for (auto* b : blocks_in_id_order(reduced_block)) {
        if (!block_is_hot(b) && hot_fed(b, nullptr)) {
          m_stats.region_fates.candidates++;
          seeds.push_back({reduced_block, b, b->estimate_code_units()});
        }
      }
      continue;
    }
    // An SCC (a loop) taken whole that is hot (any of its blocks), or that no
    // hot block feeds, is no candidate. That includes a node holding the cfg
    // entry, which nothing outside reaches.
    auto ordered = blocks_in_id_order(reduced_block);
    // A node of one block took the branch above.
    always_assert(ordered.size() > 1);
    if (reduced_block->is_hot ||
        std::none_of(ordered.begin(), ordered.end(), [&](cfg::Block* b) {
          return hot_fed(b, reduced_block);
        })) {
      continue;
    }
    // Without `region_cyclic` a loop is never a region.
    if (!m_config.region_cyclic) {
      m_stats.region_fates.candidates++;
      refuse(ordered.front(), CandidateFate::Discovery_Cycle,
             BlockRefusal::Cycle, reduced_block->code_size);
      continue;
    }
    // An SCC (a loop) is either entered through one block or irreducible.
    // Only an irreducible loop is refused as a head: growth may still take an
    // irreducible loop whole inside a region entered elsewhere.
    bool multi_entry = false;
    auto* entry = scc_entry_block(reduced_block, &multi_entry);
    m_stats.region_fates.candidates++;
    if (multi_entry) {
      // Entered at more than one block, so no single block can be where the
      // split starts. The refusal is recorded at the node's min-id block, so
      // the record does not depend on hashing.
      refuse(ordered.front(), CandidateFate::Discovery_IrreducibleCycle,
             std::nullopt, reduced_block->code_size);
      continue;
    }
    always_assert(entry != nullptr);
    seeds.push_back({reduced_block, entry, reduced_block->code_size});
  }

  for (const auto& seed : seeds) {
    const auto* reduced_block = seed.node;
    auto* entry_block = seed.entry;
    const auto code_units = seed.code_units;
    // A block headed by a result read cannot be the split's entry, though it
    // may be an interior block. Inside a `try`, a throwing instruction that
    // produces a value ends its block, so the read of its result
    // (`move-result*`) starts the next block; the jump into the split would
    // skip the instruction that produced the result. Inside a region it is
    // fine: no region keeps a block other than its entry that code outside the
    // region enters, so the producer's block, which falls through into this
    // one, is in the region too. A catch handler (`move-exception`) is entered
    // only by throw edges, which the split entry's `goto` cannot replace; with
    // `region_try_with_handler` it is admitted as an interior block, and growth
    // would refuse it as an entry anyway; it is refused here under its own
    // reason.
    if (entry_block->starts_with_move_result() ||
        entry_block->starts_with_move_exception()) {
      refuse(entry_block, CandidateFate::Discovery_ResultReadingHead,
             BlockRefusal::ResultReadingHead, code_units);
      continue;
    }
    // A head is admitted as its unit: the whole node for a head that is a
    // whole node, and the block alone inside a node that is not taken whole.
    // Admitting that block with its whole node would let the node's hot blocks
    // veto it, and the cold interior would stay invisible.
    if (auto reason = units.admission(entry_block)) {
      const auto fate = seed_refusal_fate(*reason);
      always_assert_log(fate.has_value(), "seed %zu in %s is no candidate",
                        (size_t)entry_block->id(), SHOW(method));
      refuse(entry_block, *fate, reason, code_units);
      continue;
    }
    // How many closures this head gave. The head counted as one candidate
    // above; every further closure is a candidate of its own.
    size_t seed_closures = 0;
    auto add_closure = [&](UnorderedSet<cfg::Block*> members, RegionExits exits,
                           std::vector<reg_t> live_outs) {
      if (seed_closures++ > 0) {
        m_stats.region_fates.candidates++;
      }
      // `RegionMembers` keeps the blocks in id order, so consumers iterate
      // deterministically without re-sorting.
      RegionMembers ordered(unordered_to_ordered(members, block_id_less));
      auto srcs = region_srcs(entry_block, members);
      auto components = nodes_of(rcfg, members);
      closures.push_back(Closure{
          .reduced_block = reduced_block,
          .reduced_components = std::move(components),
          .cfg_blocks = std::move(members),
          .srcs = std::move(srcs),
          .target = entry_block,
          .region =
              RegionInfo{
                  .exits = std::move(exits),
                  .members = std::move(ordered),
                  .live_outs = std::move(live_outs),
              },
      });
    };
    // With `region_multiple_exits` on, the largest region that only the head
    // enters becomes a multi-exit region if it has several exits and
    // `select_multi_exit` accepts it. The single-exit regions, which may move
    // the continuation past a cold join and return the region's results, are
    // candidates too: the exit index, the branch on it and the arguments of
    // the blocks only the larger region takes can cost more than those blocks
    // save. Selection keeps the one that saves more.
    if (m_config.region_multiple_exits) {
      if (auto grown = grow_maximal_region(entry_block, units)) {
        std::optional<MultiExitRefusal> refused;
        if (auto targets =
                select_multi_exit(*grown, units, *liveness,
                                  m_config.max_region_exits, &refused)) {
          add_closure(std::move(grown->members),
                      MultiExit{.targets = std::move(*targets)}, {});
          m_stats.region_multi_exit_candidates++;
        } else if (refused) {
          m_stats.record_multi_exit_refusal(*refused);
        }
      }
    }
    GrowthRefusal why{};
    auto cuts = grow_to_rejoin(entry_block, units, *postdoms, liveness,
                               max_live_outs, &why);
    if (cuts.empty()) {
      if (seed_closures == 0) {
        refuse(entry_block, why.fate, why.reason, code_units);
      }
      continue;
    }
    // Whether a region can return its values is known only once evaluation
    // types them, and a nearer region can save more than a farther one, for
    // one because an array costs more than a direct return. So every
    // continuation that qualifies gives a region, and they compete: when
    // evaluation refuses a farther region, a nearer one still splits, and
    // selection keeps the one that saves more.
    for (auto& region_cut : cuts) {
      add_closure(std::move(region_cut.members),
                  SingleExit{.rejoin = region_cut.rejoin},
                  std::move(region_cut.live_outs));
    }
  }
  return closures;
}

std::shared_ptr<MethodClosures> discover_closures(
    DexMethod* method, std::shared_ptr<const ReducedControlFlowGraph> rcfg) {
  SuffixStrategy strategy;
  auto closures = strategy.discover(method, *rcfg);
  if (closures.empty()) {
    return nullptr;
  }
  return std::make_shared<MethodClosures>((MethodClosures){
      method, rcfg->code_size(), std::move(rcfg), std::move(closures)});
}

} // namespace method_splitting_impl
