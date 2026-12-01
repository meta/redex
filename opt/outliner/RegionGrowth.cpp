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

} // namespace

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

GrownRegion grow_maximal_region(cfg::Block* entry,
                                const BlockRefusalCheck& refusal) {
  UnorderedSet<cfg::Block*> members{entry};
  UnorderedSet<cfg::Block*> exits;
  std::deque<cfg::Block*> work{entry};
  while (!work.empty()) {
    auto* b = work.front();
    work.pop_front();
    for (const auto* e : b->succs()) {
      auto* next = e->target();
      if (members.contains(next) || exits.contains(next)) {
        continue;
      }
      if (refusal(next).has_value()) {
        exits.insert(next);
        continue;
      }
      members.insert(next);
      work.push_back(next);
    }
  }
  return GrownRegion{.entry = entry,
                     .members = std::move(members),
                     .exits = unordered_to_ordered(exits, block_id_less)};
}

std::optional<std::vector<cfg::Block*>> select_multi_exit(
    const GrownRegion& grown,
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
  if (!has_single_entry(grown.members, grown.entry)) {
    *why = MultiExitRefusal::SecondEntry;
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

// The blocks reachable from `seed` without passing `rejoin`, if they form a
// region that ends there: each passes `refusal`, and only `seed` is entered
// from outside them.
std::optional<UnorderedSet<cfg::Block*>> walk_to(
    cfg::Block* seed,
    cfg::Block* rejoin,
    const BlockRefusalCheck& refusal,
    GrowthRefusal* why) {
  UnorderedSet<cfg::Block*> members{seed};
  std::deque<cfg::Block*> work{seed};
  while (!work.empty()) {
    auto* b = work.front();
    work.pop_front();
    for (const auto* e : b->succs()) {
      auto* next = e->target();
      if (next == rejoin || members.contains(next)) {
        continue;
      }
      // Before the continuation, the region reaches a block it may not take.
      if (auto reason = refusal(next)) {
        *why = {CandidateFate::Discovery_LeavesBeforeRejoin, reason};
        return std::nullopt;
      }
      members.insert(next);
      work.push_back(next);
    }
  }
  // A member with a predecessor outside the region, such as one that a loop
  // from the continuation leads back to, is a second way in.
  if (!has_single_entry(members, seed)) {
    *why = {CandidateFate::Discovery_SecondEntry, std::nullopt};
    return std::nullopt;
  }
  return members;
}

// The immediate post-dominator of `b`, or null when it has none that is a
// distinct block control may land on.
cfg::Block* legal_ipdom(const PostDominators& postdoms, cfg::Block* b) {
  auto* ipdom = postdoms.has_idom(b)
                    ? const_cast<cfg::Block*>(postdoms.get_idom(b))
                    : nullptr;
  if (ipdom == nullptr || ipdom == b || !is_legal_boundary(b->cfg(), ipdom)) {
    return nullptr;
  }
  return ipdom;
}

} // namespace

std::vector<SingleExitRegion> grow_to_rejoin(
    cfg::Block* seed,
    const PostDominators& postdoms,
    const BlockRefusalCheck& refusal,
    Lazy<LivenessFixpointIterator>& liveness,
    size_t max_live_outs,
    GrowthRefusal* why) {
  // A block that cannot reach the exit has no post-dominator. The exit itself
  // has none either: when a method has one exit block, such as a `throw` that
  // every path ends in, that block is the root of the post-dominator tree and
  // its own immediate post-dominator.
  auto* ipdom = legal_ipdom(postdoms, seed);
  if (ipdom == nullptr) {
    *why = {CandidateFate::Discovery_NoRejoin, std::nullopt};
    return {};
  }
  // Where the region may end. Start at the first block that every path from the
  // head reaches. While that block may join a region too, the next such block
  // is also a possible end.
  std::vector<cfg::Block*> rejoins{ipdom};
  for (cfg::Block* cur = ipdom; !refusal(cur).has_value();) {
    auto* next = legal_ipdom(postdoms, cur);
    if (next == nullptr) {
      break;
    }
    // A post-dominator of the head is never the head itself.
    redex_assert(next != seed);
    rejoins.push_back(next);
    cur = next;
  }
  // Every end that works gives a region, farthest first. An end works when the
  // region leaves only through it, the region has no second entry, and the
  // region returns at most `max_live_outs` values.
  std::vector<SingleExitRegion> regions;
  GrowthRefusal refused{};
  for (size_t idx = rejoins.size(); idx-- > 0;) {
    auto* rejoin = rejoins[idx];
    auto members = walk_to(seed, rejoin, refusal, &refused);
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
