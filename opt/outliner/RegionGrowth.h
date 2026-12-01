/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <optional>
#include <vector>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "Dominators.h"
#include "Liveness.h"
#include "MethodClosures.h"

/*
 * Region growth. From a cold head block, `grow_to_rejoin` takes every block
 * that control reaches before the head's immediate post-dominator, where the
 * host resumes.
 */
namespace method_splitting_impl {

using PostDominators =
    dominators::SimpleFastPostDominators<cfg::GraphInterface>;

// Whether control leaving a region may land on `b`. It must be a real block,
// not the synthetic exit block, which holds no code and does not survive a
// cfg rebuild. It must also not read the result of the instruction that ends
// its predecessor (see `can_be_region_boundary`).
bool is_legal_boundary(const cfg::ControlFlowGraph& cfg, const cfg::Block* b);

// Whether control can enter `members` only through `entry`, the block the
// split starts at: no member other than `entry` has a predecessor outside
// `members`.
bool has_single_entry(const UnorderedSet<cfg::Block*>& members,
                      const cfg::Block* entry);

// Why `b` may not be part of a region, or nullopt when it may. The caller
// decides which blocks are eligible (hotness, shape, monitors, construction).
using BlockRefusalCheck =
    std::function<std::optional<BlockRefusal>(cfg::Block* b)>;

// Why a region head yielded no region: its outcome and, when one block decided
// it, that block's refusal reason.
struct GrowthRefusal {
  CandidateFate fate;
  std::optional<BlockRefusal> reason;
};

struct SingleExitRegion {
  cfg::Block* rejoin;
  UnorderedSet<cfg::Block*> members;
};

// The region grown from the head `seed`, which discovery has already accepted
// as a region head. Its continuation is the head's immediate post-dominator,
// which must be a distinct block that control may land on. Its members are the
// blocks reachable from the head without passing the continuation. Each must
// pass `refusal`, and only the head may be entered from outside the members.
// The walk stops at the first block that does not pass. Returns nullopt and
// sets `*why` when no region qualifies.
std::optional<SingleExitRegion> grow_to_rejoin(cfg::Block* seed,
                                               const PostDominators& postdoms,
                                               const BlockRefusalCheck& refusal,
                                               GrowthRefusal* why);

// The registers a member of `members` writes that are live at `rejoin`, in
// register order.
std::vector<reg_t> live_outs_at(const UnorderedSet<cfg::Block*>& members,
                                cfg::Block* rejoin,
                                LivenessFixpointIterator& liveness);

} // namespace method_splitting_impl
