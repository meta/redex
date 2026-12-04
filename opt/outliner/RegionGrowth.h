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
 * Region growth. From a region's head, `grow_to_rejoin` takes every block that
 * control reaches before it returns to the host at a post-dominator of the
 * head, the region's continuation. `grow_maximal_region` takes every block the
 * head reaches that may be part of a region, and `select_multi_exit` decides
 * whether that is a region with several exits.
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

// Every block reachable from `entry` through blocks that may be part of a
// region.
struct GrownRegion {
  cfg::Block* entry;
  UnorderedSet<cfg::Block*> members;
  // Every block outside `members` that a member branches or falls to, in id
  // order.
  std::vector<cfg::Block*> exits;
};

// Grows a region from `entry`, which is already admitted as a head. Every block
// it reaches that passes `refusal` joins the region; every block that does not
// is an exit.
GrownRegion grow_maximal_region(cfg::Block* entry,
                                const BlockRefusalCheck& refusal);

// The continuations of a region with several exits, for a selector-return
// split: nullopt unless the grown region has 2..`max_exits` exits, is entered
// only at its entry, has only legal boundaries as exits, and defines no value
// live at any of them, since the selector is the split's only result. Sets
// `*why` when it refuses a grown region with two or more exits.
std::optional<std::vector<cfg::Block*>> select_multi_exit(
    const GrownRegion& grown,
    LivenessFixpointIterator& liveness,
    size_t max_exits,
    std::optional<MultiExitRefusal>* why);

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

} // namespace method_splitting_impl
