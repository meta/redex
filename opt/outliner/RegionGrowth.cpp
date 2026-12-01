/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionGrowth.h"

#include <algorithm>
#include <deque>

#include "Debug.h"
#include "RegionReachingDefs.h"

namespace method_splitting_impl {

bool is_legal_boundary(const cfg::ControlFlowGraph& cfg, const cfg::Block* b) {
  return !is_ghost_exit_block(cfg, b) && can_be_region_boundary(b);
}

namespace {

// `members` is a region entered only at `entry`. For each of `exits`, the
// registers the region returns when control leaves for that exit: the
// registers live at the exit that a member's definition reaches, in register
// order. A wide value is named by its low register. One reaching-definitions
// fixpoint answers every exit. When it cannot answer for the region (see
// `RegionReachingDefs::make`), each exit gets every register live there that
// a member writes, which includes the ones a definition reaches. A single exit
// must post-dominate `entry`.
std::vector<std::vector<reg_t>> live_outs_at(
    const UnorderedSet<cfg::Block*>& members,
    cfg::Block* entry,
    const std::vector<cfg::Block*>& exits,
    LivenessFixpointIterator& liveness) {
  // The registers live at an exit that some member writes: liveness names a
  // wide value by its LOW register only, so a wide definition is asked about
  // by its `dest()`.
  UnorderedSet<reg_t> live_anywhere;
  for (auto* exit : exits) {
    for (auto r : liveness.get_live_in_vars_at(exit).elements()) {
      live_anywhere.insert(r);
    }
  }
  UnorderedSet<reg_t> written;
  for (auto* b : UnorderedIterable(members)) {
    for (auto& mie : InstructionIterable(b)) {
      if (mie.insn->has_dest() && live_anywhere.contains(mie.insn->dest())) {
        written.insert(mie.insn->dest());
      }
    }
  }
  if (written.empty()) {
    return std::vector<std::vector<reg_t>>(exits.size());
  }
  // With one exit, the region returns all of those. Every block reaches the
  // CFG's exit block, every member is reached from `entry` through members,
  // and every edge out of a member goes to a member or to this exit, which
  // post-dominates `entry`. So from any member definition of a register, a
  // path through members reaches the exit, and the last member definition of
  // that register on the path reaches it too.
  if (exits.size() == 1) {
    always_assert(unordered_all_of(members, [&](cfg::Block* b) {
      return std::all_of(
          b->succs().begin(), b->succs().end(), [&](const cfg::Edge* e) {
            return e->target() == exits[0] || members.contains(e->target());
          });
    }));
    return {unordered_to_ordered(written)};
  }
  // Of those, the ones a member's definition reaches the exit in: a register
  // the members write only on paths that leave elsewhere, or overwrite before
  // control gets there, still holds the host's value at the exit.
  auto rrd = RegionReachingDefs::make(
      unordered_to_ordered(members, block_id_less), entry, written);
  const auto regs = unordered_to_ordered(written);
  std::vector<std::vector<reg_t>> out;
  out.reserve(exits.size());
  for (auto* exit : exits) {
    // `get_live_in_vars_at` returns a reference into `liveness`, which outlives
    // this loop, so `live` (like the range-for above) never dangles.
    const auto& live = liveness.get_live_in_vars_at(exit).elements();
    auto& at_exit = out.emplace_back();
    for (auto r : regs) {
      if (live.contains(r) &&
          (!rrd || !rrd->defs_at(exit, r).writers.empty())) {
        at_exit.push_back(r);
      }
    }
  }
  return out;
}

// Whether `members` holds a cycle through two or more of its blocks, along
// edges between members. A self-loop is a single block's own business: it is
// an SCC of one block, never refused as cyclic.
bool has_multi_block_cycle(const UnorderedSet<cfg::Block*>& members) {
  // Kahn's algorithm over the members' own subgraph, self-edges left out:
  // whatever is never freed lies on, or behind, a cycle.
  UnorderedMap<const cfg::Block*, size_t> indegree;
  for (auto* b : UnorderedIterable(members)) {
    indegree[b];
    for (const auto* e : b->succs()) {
      if (e->target() != b && members.contains(e->target())) {
        indegree[e->target()]++;
      }
    }
  }
  std::vector<const cfg::Block*> ready;
  for (const auto& [b, n] : UnorderedIterable(indegree)) {
    if (n == 0) {
      ready.push_back(b);
    }
  }
  size_t freed = 0;
  while (!ready.empty()) {
    const auto* b = ready.back();
    ready.pop_back();
    ++freed;
    for (const auto* e : b->succs()) {
      if (e->target() == b || !members.contains(e->target())) {
        continue;
      }
      if (--indegree.at(e->target()) == 0) {
        ready.push_back(e->target());
      }
    }
  }
  return freed != members.size();
}

// Whether a throw edge connects `b` with a block outside `members`, in either
// direction. A throw out of a region would have the host's handler read
// registers the split wrote in its own frame; a throw into it would need the
// host to throw into the split.
bool throw_edge_crosses(const cfg::Block* b,
                        const UnorderedSet<cfg::Block*>& members) {
  for (const auto* e : b->succs()) {
    if (e->type() == cfg::EDGE_THROW && !members.contains(e->target())) {
      return true;
    }
  }
  for (const auto* e : b->preds()) {
    if (e->type() == cfg::EDGE_THROW && !members.contains(e->src())) {
      return true;
    }
  }
  return false;
}

} // namespace

std::vector<cfg::Block*> blocks_in_id_order(const ReducedBlock* rb) {
  auto blocks = unordered_to_ordered(rb->blocks, block_id_less);
  std::vector<cfg::Block*> out;
  out.reserve(blocks.size());
  for (const auto* b : blocks) {
    out.push_back(const_cast<cfg::Block*>(b));
  }
  return out;
}

bool has_single_entry(const UnorderedSet<cfg::Block*>& members,
                      const cfg::Block* entry) {
  return unordered_all_of(members, [&](cfg::Block* b) {
    if (b == entry) {
      return true;
    }
    for (const auto* e : b->preds()) {
      if (!members.contains(e->src())) {
        return false;
      }
    }
    return true;
  });
}

cfg::Block* scc_entry_block(const ReducedBlock* rb, bool* multi_entry) {
  *multi_entry = false;
  cfg::Block* entry = nullptr;
  for (const auto* b : UnorderedIterable(rb->blocks)) {
    auto* blk = const_cast<cfg::Block*>(b);
    for (const auto* e : blk->preds()) {
      if (rb->blocks.contains(e->src())) {
        continue;
      }
      if (entry != nullptr && entry != blk) {
        *multi_entry = true;
        return nullptr;
      }
      entry = blk;
    }
  }
  return entry;
}

RegionUnits::RegionUnits(const ReducedControlFlowGraph& rcfg,
                         const Config& config,
                         BlockAdmission admit_block)
    : m_rcfg(rcfg),
      m_cyclic(config.region_cyclic),
      m_hot_loop_interior(config.region_hot_loop_interior),
      m_admit_block(std::move(admit_block)) {}

std::optional<BlockRefusal> RegionUnits::node_admission(
    const ReducedBlock* rb) const {
  if (!m_cyclic && rb->blocks.size() != 1) {
    return BlockRefusal::Cycle;
  }
  // The singleton case is the overwhelmingly common one -- answer it without
  // building a vector.
  if (rb->blocks.size() == 1) {
    auto* blk = const_cast<cfg::Block*>(*unordered_any(rb->blocks));
    return m_admit_block(blk);
  }
  auto it = m_loop_admissions.find(rb);
  if (it != m_loop_admissions.end()) {
    return it->second;
  }
  std::optional<BlockRefusal> admission;
  for (auto* blk : blocks_in_id_order(rb)) {
    admission = m_admit_block(blk);
    if (admission) {
      break;
    }
  }
  m_loop_admissions.emplace(rb, admission);
  return admission;
}

bool RegionUnits::takes_whole_node(const ReducedBlock* rb) const {
  if (rb->blocks.size() == 1 || !m_hot_loop_interior) {
    return true;
  }
  auto it = m_takes_whole_node.find(rb);
  if (it != m_takes_whole_node.end()) {
    return it->second;
  }
  const bool whole = unordered_all_of(rb->blocks, [&](const cfg::Block* b) {
    return !m_admit_block(const_cast<cfg::Block*>(b)).has_value();
  });
  m_takes_whole_node.emplace(rb, whole);
  return whole;
}

std::vector<cfg::Block*> RegionUnits::unit_of(cfg::Block* b) const {
  const auto* rb = m_rcfg.get_reduced_block(b);
  if (rb->blocks.size() == 1 || !takes_whole_node(rb)) {
    return {b};
  }
  return blocks_in_id_order(rb);
}

std::optional<BlockRefusal> RegionUnits::admission(cfg::Block* b) const {
  const auto* rb = m_rcfg.get_reduced_block(b);
  return takes_whole_node(rb) ? node_admission(rb) : m_admit_block(b);
}

std::optional<GrownRegion> grow_maximal_region(cfg::Block* entry,
                                               const RegionUnits& units) {
  UnorderedSet<cfg::Block*> members;
  // The blocks growth reached and could not take, each asked about once.
  UnorderedSet<cfg::Block*> refused;
  std::deque<cfg::Block*> work;
  // A unit enters the region whole, its blocks in id order, so the worklist
  // order does not depend on hashing.
  auto absorb = [&](cfg::Block* b) {
    for (auto* blk : units.unit_of(b)) {
      if (!members.insert(blk).second) {
        continue;
      }
      for (const auto* e : blk->succs()) {
        if (!members.contains(e->target())) {
          work.push_back(e->target());
        }
      }
    }
  };
  absorb(entry);
  while (!work.empty()) {
    auto* b = work.front();
    work.pop_front();
    if (members.contains(b) || refused.contains(b)) {
      continue;
    }
    if (units.admission(b).has_value()) {
      refused.insert(b);
    } else {
      absorb(b);
    }
  }
  // Shrink to the largest subset that only the entry enters and that no throw
  // edge crosses. A block after a refused one is often also reached through it
  // (the join of a diamond with one refused arm), so evicting only such blocks
  // keeps the rest. It applies two rules, and each evicts a whole unit
  // (`RegionUnits`), never part of one:
  //
  //   1. if any non-entry member has a predecessor outside the region, its
  //      whole unit leaves (it would be a second way in);
  //   2. if any member has a throw edge that crosses the region boundary, its
  //      whole unit leaves.
  //
  // Rule 2 is checked before the entry exemption: an entry whose throw edge
  // crosses leaves, and no region remains.
  //
  // No separate reachability rule is needed. Growth reached every member
  // along a path from the entry. Once no non-entry member has a predecessor
  // outside the region, walking that path backward from any member stays
  // inside the region until it reaches the entry. Both rules are monotone: a
  // member that breaks one keeps breaking it as the region shrinks. So the
  // fixpoint is the maximal single-entry subgraph that no throw edge crosses
  // and that does not cut an SCC taken whole, whatever the eviction order. An
  // eviction can only make the members next to it break the rules, so only
  // those are checked again.
  auto must_leave = [&](cfg::Block* b) {
    if (throw_edge_crosses(b, members)) {
      return true;
    }
    if (b == entry) {
      return false;
    }
    return std::any_of(
        b->preds().begin(), b->preds().end(),
        [&](const cfg::Edge* e) { return !members.contains(e->src()); });
  };
  std::deque<cfg::Block*> recheck;
  for (auto* b : unordered_to_ordered(members, block_id_less)) {
    recheck.push_back(b);
  }
  while (!recheck.empty()) {
    auto* b = recheck.front();
    recheck.pop_front();
    if (!members.contains(b) || !must_leave(b)) {
      continue;
    }
    for (auto* member : units.unit_of(b)) {
      if (members.erase(member) == 0) {
        continue;
      }
      if (member == entry) {
        return std::nullopt;
      }
      for (const auto* e : member->succs()) {
        if (members.contains(e->target())) {
          recheck.push_back(e->target());
        }
      }
      for (const auto* e : member->preds()) {
        if (members.contains(e->src())) {
          recheck.push_back(e->src());
        }
      }
    }
  }
  // The frontier of the final region. An evicted member is an exit only when
  // a surviving member still reaches it.
  UnorderedSet<cfg::Block*> exits;
  for (auto* b : UnorderedIterable(members)) {
    for (const auto* e : b->succs()) {
      if (!members.contains(e->target())) {
        exits.insert(e->target());
      }
    }
  }
  // The head's own unit never breaks rule 1. The rule exempts the entry, and
  // the unit's other blocks have predecessors only inside the unit, because a
  // head's unit is entered only at the head.
  redex_assert(members.contains(entry));
  always_assert(has_single_entry(members, entry));
  always_assert(unordered_none_of(members, [&](const cfg::Block* b) {
    return throw_edge_crosses(b, members);
  }));
  return GrownRegion{.entry = entry,
                     .members = std::move(members),
                     .exits = unordered_to_ordered(exits, block_id_less)};
}

std::optional<std::vector<cfg::Block*>> select_multi_exit(
    const GrownRegion& grown,
    const RegionUnits& units,
    LivenessFixpointIterator& liveness,
    size_t max_exits,
    std::optional<MultiExitRefusal>* why) {
  const auto& exits = grown.exits;
  if (exits.size() < 2) {
    return std::nullopt;
  }
  if (exits.size() > max_exits) {
    *why = MultiExitRefusal::TooManyExits;
    return std::nullopt;
  }
  // Every exit must be a legal region boundary, the rule a single-exit
  // region's continuation is held to. An exit that starts with
  // `move-result`/`move-exception` would leave the instruction producing that
  // result in the split, while the call block's branch on the exit index
  // jumps straight to the orphaned result read. The synthetic exit block
  // cannot be one either: it does not survive a cfg rebuild.
  auto& cfg = grown.entry->cfg();
  if (!std::all_of(exits.begin(), exits.end(), [&](const cfg::Block* t) {
        return is_legal_boundary(cfg, t);
      })) {
    *why = MultiExitRefusal::IllegalExit;
    return std::nullopt;
  }
  if (!units.admits_cycles() && has_multi_block_cycle(grown.members)) {
    *why = MultiExitRefusal::Cycle;
    return std::nullopt;
  }
  // A multi-exit region's only result is the index of its exit, so it cannot
  // return a value it defines. A candidate that defines a value still live at
  // any exit is refused.
  const auto live_outs =
      live_outs_at(grown.members, grown.entry, exits, liveness);
  if (std::any_of(live_outs.begin(), live_outs.end(),
                  [](const auto& regs) { return !regs.empty(); })) {
    *why = MultiExitRefusal::LiveOut;
    return std::nullopt;
  }
  return exits;
}

namespace {

// The units reachable from `seed`, the region head, without passing `rejoin`,
// if they form a region that continues there: `units` admits each, none holds
// `rejoin`, only the head is entered from outside them, and no throw edge
// crosses their boundary.
std::optional<UnorderedSet<cfg::Block*>> walk_to(cfg::Block* seed,
                                                 cfg::Block* rejoin,
                                                 const RegionUnits& units,
                                                 GrowthRefusal* why) {
  UnorderedSet<cfg::Block*> members;
  // The edges by which control leaves the members found so far.
  std::deque<const cfg::Edge*> work;
  // A unit enters the region whole. A unit that holds the continuation cannot
  // enter: the region would end inside it.
  auto absorb = [&](cfg::Block* b) {
    auto unit = units.unit_of(b);
    if (std::find(unit.begin(), unit.end(), rejoin) != unit.end()) {
      return false;
    }
    for (auto* blk : unit) {
      if (!members.insert(blk).second) {
        continue;
      }
      for (const auto* e : blk->succs()) {
        if (e->target() != rejoin && !members.contains(e->target())) {
          work.push_back(e);
        }
      }
    }
    return true;
  };
  // No candidate continuation lies in the head's own node. The nearest is
  // outside it by construction (`nearest_postdom_outside`), and every farther
  // one post-dominates the nearest. A farther one inside the head's loop
  // would lie on a cycle through the nearest one, which would put the nearest
  // one in that loop too.
  const bool seed_absorbed = absorb(seed);
  redex_assert(seed_absorbed);
  while (!work.empty()) {
    const auto* e = work.front();
    work.pop_front();
    auto* b = e->target();
    if (members.contains(b)) {
      continue;
    }
    // Before the continuation, the region reaches a block it may not take.
    // Reaching it by a throw edge is a throw out of the region.
    if (auto reason = units.admission(b)) {
      *why = e->type() == cfg::EDGE_THROW
                 ? GrowthRefusal{CandidateFate::Discovery_ThrowEscapes,
                                 BlockRefusal::ThrowEdge}
                 : GrowthRefusal{CandidateFate::Discovery_LeavesBeforeRejoin,
                                 reason};
      return std::nullopt;
    }
    if (!absorb(b)) {
      *why = {CandidateFate::Discovery_RejoinInsideUnit, std::nullopt};
      return std::nullopt;
    }
  }
  // A member with a predecessor outside the region, such as one that a loop
  // from the continuation leads back to, is a second way in.
  if (!has_single_entry(members, seed)) {
    *why = {CandidateFate::Discovery_SecondEntry, std::nullopt};
    return std::nullopt;
  }
  if (!units.admits_cycles() && has_multi_block_cycle(members)) {
    *why = {CandidateFate::Discovery_Cycle, std::nullopt};
    return std::nullopt;
  }
  if (unordered_any_of(members, [&](const cfg::Block* b) {
        return throw_edge_crosses(b, members);
      })) {
    *why = {CandidateFate::Discovery_ThrowEscapes, BlockRefusal::ThrowEdge};
    return std::nullopt;
  }
  return members;
}

// Whether a region may end in front of `b`: when `b` is a legal boundary. A
// single block, or a block of a node that is not taken whole, is a unit of its
// own. A loop taken whole that the region takes is whole inside it, and the
// walk refuses an end inside a unit it takes (`Discovery_RejoinInsideUnit`).
// For a loop taken whole that the region does not take, `b` is the nearest
// post-dominator of some block X outside the loop, and the loop is entered
// only where the region's own exits already enter it. If that loop has one
// entry, every path from X reaches `b` through the entry, so the nearest
// post-dominator `b` is the entry itself.
bool is_legal_cut(const RegionUnits& units, const cfg::Block* b) {
  auto* blk = const_cast<cfg::Block*>(b);
  if (!is_legal_boundary(blk->cfg(), blk)) {
    return false;
  }
  // `get_reduced_block` aborts on a block it does not know, so `rb` is never
  // null.
  const auto* rb = units.rcfg().get_reduced_block(blk);
  if (rb->blocks.size() != 1 && units.takes_whole_node(rb)) {
    bool multi_entry = false;
    auto* entry = scc_entry_block(rb, &multi_entry);
    redex_assert(multi_entry || entry == blk);
  }
  return true;
}

// The nearest strict post-dominator of `from` that lies outside the unit
// `from` belongs to (see `RegionUnits`): the node of the reduced CFG that holds
// it when that node is taken whole, else `from` alone. nullptr when the
// post-dominator chain ends before reaching one: at a block without a
// post-dominator, or at a block that is its own post-dominator.
cfg::Block* nearest_postdom_outside(const RegionUnits& units,
                                    const PostDominators& postdoms,
                                    cfg::Block* from) {
  const auto* node = units.rcfg().get_reduced_block(from);
  const bool whole = units.takes_whole_node(node);
  cfg::Block* b = from;
  do {
    if (!postdoms.has_idom(b)) {
      return nullptr;
    }
    auto* next = const_cast<cfg::Block*>(postdoms.get_idom(b));
    if (next == nullptr || next == b) {
      return nullptr;
    }
    b = next;
  } while (whole && node->blocks.contains(b));
  return b;
}

} // namespace

std::vector<SingleExitRegion> grow_to_rejoin(
    cfg::Block* seed,
    const RegionUnits& units,
    const PostDominators& postdoms,
    Lazy<LivenessFixpointIterator>& liveness,
    size_t max_live_outs,
    GrowthRefusal* why) {
  // A head that is a whole node continues at the nearest post-dominator
  // outside the node. For a cyclic head the immediate post-dominator is
  // usually a block of the SCC itself: in a two-block loop, the loop header's
  // post-dominator is the latch. Continuing there would end the region in the
  // middle of the cycle it must contain whole. A head inside a hot loop is the
  // exception: its node is the whole loop, and advancing past it would send
  // the continuation beyond the loop and drag every hot block in between into
  // the region. A block that cannot reach the exit has no post-dominator. The
  // exit itself has none either: when a method has one exit block, such as a
  // `throw` that every path ends in, that block is the root of the
  // post-dominator tree and its own immediate post-dominator.
  auto* nearest = nearest_postdom_outside(units, postdoms, seed);
  if (nearest == nullptr || !is_legal_boundary(seed->cfg(), nearest)) {
    *why = {CandidateFate::Discovery_NoRejoin, std::nullopt};
    return {};
  }
  // Where the region may end. Start at the first block that every path from the
  // head reaches. While that block may join a region too, the next such block
  // is also a possible end. A step skips the rest of a loop node taken whole,
  // since a region may not end inside it; a block of a node that is not taken
  // whole, such as a cold block inside a hot loop, is a unit of its own and is
  // stepped over like straight-line code.
  std::vector<cfg::Block*> rejoins{nearest};
  for (cfg::Block* cur = nearest; !units.admission(cur).has_value();) {
    auto* next = nearest_postdom_outside(units, postdoms, cur);
    if (next == nullptr || !is_legal_cut(units, next)) {
      break;
    }
    // A post-dominator of the head is never the head itself.
    redex_assert(next != seed);
    rejoins.push_back(next);
    cur = next;
  }
  // Every end that works gives a region, farthest first. An end works when the
  // region leaves only through it, the end does not lie inside a loop the
  // region takes, the region has no second entry, and the region returns at
  // most `max_live_outs` values.
  std::vector<SingleExitRegion> regions;
  GrowthRefusal refused{};
  for (size_t idx = rejoins.size(); idx-- > 0;) {
    auto* rejoin = rejoins[idx];
    auto members = walk_to(seed, rejoin, units, &refused);
    if (!members) {
      continue;
    }
    auto live_outs =
        std::move(live_outs_at(*members, seed, {rejoin}, *liveness).front());
    if (live_outs.size() <= max_live_outs) {
      regions.push_back(SingleExitRegion{.rejoin = rejoin,
                                         .members = std::move(*members),
                                         .live_outs = std::move(live_outs)});
      continue;
    }
    refused = {CandidateFate::Discovery_TooManyLiveOuts, std::nullopt};
  }
  if (regions.empty()) {
    *why = refused;
  }
  return regions;
}

} // namespace method_splitting_impl
