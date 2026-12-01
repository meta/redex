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
#include "Lazy.h"
#include "Liveness.h"
#include "MethodClosures.h"

/*
 * Region growth. From a cold head, `grow_to_rejoin` takes every block control
 * reaches before it goes back to the host at a post-dominator of the head.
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
  // The registers a member writes that are live at `rejoin`, the
  // continuation, in register order.
  std::vector<reg_t> live_outs;
};

// The region grown from `seed`, which is already admitted as a head: the blocks
// reachable from it without passing the continuation. Each must pass `refusal`,
// only `seed` may be entered from outside the region, and at most
// `max_live_outs` registers a member writes may be live at the continuation.
// The continuation is normally the head's immediate post-dominator, the first
// block every path from the head reaches. When that block passes `refusal` too,
// such as a cold `cleanup()` after a cold if/else, the region may take it and
// end at a farther post-dominator, looking no further than the first one that
// does not pass (usually hot code). Each continuation must be a distinct block
// that control may land on. Returns the region of every continuation that
// qualifies, farthest first, or none and sets `*why` when none does. `liveness`
// is computed only once a region reaches its continuation.
std::vector<SingleExitRegion> grow_to_rejoin(
    cfg::Block* seed,
    const PostDominators& postdoms,
    const BlockRefusalCheck& refusal,
    Lazy<LivenessFixpointIterator>& liveness,
    size_t max_live_outs,
    GrowthRefusal* why);

// The registers a member of `members` writes that are live at `rejoin`, in
// register order.
std::vector<reg_t> live_outs_at(const UnorderedSet<cfg::Block*>& members,
                                cfg::Block* rejoin,
                                LivenessFixpointIterator& liveness);

} // namespace method_splitting_impl
