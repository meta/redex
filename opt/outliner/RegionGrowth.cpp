/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionGrowth.h"

#include <deque>

namespace method_splitting_impl {

bool is_legal_boundary(const cfg::ControlFlowGraph& cfg, const cfg::Block* b) {
  return !is_ghost_exit_block(cfg, b) && can_be_region_boundary(b);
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

namespace {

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

std::optional<SingleExitRegion> grow_to_rejoin(cfg::Block* seed,
                                               const PostDominators& postdoms,
                                               const BlockRefusalCheck& refusal,
                                               GrowthRefusal* why) {
  // The continuation is the immediate post-dominator: the first block every
  // path from the head `seed` passes through. A block that cannot reach the
  // exit has none. The exit itself has none either: when a method has one exit
  // block, such as a `throw` that every path ends in, that block is the root
  // of the post-dominator tree and its own immediate post-dominator.
  auto* rejoin = legal_ipdom(postdoms, seed);
  if (rejoin == nullptr) {
    *why = {CandidateFate::Discovery_NoRejoin, std::nullopt};
    return std::nullopt;
  }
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
  return SingleExitRegion{.rejoin = rejoin, .members = std::move(members)};
}

std::vector<reg_t> live_outs_at(const UnorderedSet<cfg::Block*>& members,
                                cfg::Block* rejoin,
                                LivenessFixpointIterator& liveness) {
  const auto& live_at_rejoin = liveness.get_live_in_vars_at(rejoin);
  const auto& live_set = live_at_rejoin.elements();
  UnorderedSet<reg_t> written;
  for (auto* b : UnorderedIterable(members)) {
    for (auto& mie : InstructionIterable(b)) {
      // Liveness names a wide value by its LOW register only, so testing
      // `dest()` catches wide and narrow definitions alike.
      if (mie.insn->has_dest() && live_set.contains(mie.insn->dest())) {
        written.insert(mie.insn->dest());
      }
    }
  }
  return unordered_to_ordered(written);
}

} // namespace method_splitting_impl
