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
#include "MethodSplittingConfig.h"
#include "ReducedControlFlow.h"

/*
 * Region growth. From a region's head, `grow_to_rejoin` takes every block that
 * control reaches before it returns to the host at a post-dominator of the
 * head, the region's continuation. `grow_maximal_region` takes every block the
 * head reaches that may be part of a region and shrinks that to the largest
 * part only the head enters; `select_multi_exit` decides whether the result is
 * a region with several exits.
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

// The blocks of a reduced node, in id order, so that the block a caller acts
// on or reports first does not vary between runs. (`unordered_to_ordered`
// refuses raw pointers without a comparator, since their address order is not
// deterministic; this keeps the comparator in one place.)
std::vector<cfg::Block*> blocks_in_id_order(const ReducedBlock* rb);

// The block the SCC `rb` is entered through: the one with a predecessor
// outside the node. Null in two cases, which `*multi_entry` tells apart:
// - true: more than one block is a way in (an irreducible cycle, with no
//   single block for the split to start at);
// - false: no block is a way in (the node holds the cfg entry, so nothing
//   outside reaches it).
//
// The min-id way in is deliberately not picked: choosing one entry of an
// irreducible cycle would silently drop the paths into the others. Either
// exactly one entry exists and every iteration order finds it, or several do
// and every order returns nullptr.
cfg::Block* scc_entry_block(const ReducedBlock* rb, bool* multi_entry);

/*
 * The units a region is grown and shrunk in, and that region heads are chosen
 * from, and whether each may join a region. A unit is a single block or a
 * whole loop, as follows.
 *
 * A node of the reduced CFG (which collapses each loop into one node) is one
 * unit iff it is taken whole: a single block, any node while
 * `region_hot_loop_interior` is off, or a node a region may take every block
 * of. Otherwise each of its blocks is a unit of its own. Whether a node is
 * taken whole depends on the node's blocks alone. Whether a loop may join a
 * region at all is `node_admission`'s question (refused while `region_cyclic`
 * is off), and the same rule holds for a cycle grown from single-block units
 * (`admits_cycles`).
 *
 * A loop taken whole enters a region as one unit: entering it piecemeal from
 * outside would be a second way in. A loop that is not taken whole is a hot
 * loop with cold blocks, or a cold loop with a block no region may take. A
 * region may take part of such a loop without cutting the cycle, because the
 * back edge stays with the host, which calls the split on each iteration. The
 * single-entry check is what makes that sound. Taking such a node whole would
 * pull in the blocks no region may take.
 *
 * The caller decides which blocks are eligible (hotness, shape, monitors,
 * final-field puts) and passes that check in as `admit_block`.
 */
class RegionUnits {
 public:
  // nullopt when `b` may join a region, else why not.
  using BlockAdmission =
      std::function<std::optional<BlockRefusal>(cfg::Block* b)>;

  RegionUnits(const ReducedControlFlowGraph& rcfg,
              const Config& config,
              BlockAdmission admit_block);

  const ReducedControlFlowGraph& rcfg() const { return m_rcfg; }

  // Whether a region may contain a cycle through two or more blocks
  // (`region_cyclic`).
  bool admits_cycles() const { return m_cyclic; }

  // Whether the node `rb` is one unit (see above). Memoized.
  bool takes_whole_node(const ReducedBlock* rb) const;

  // The blocks of the unit `b` belongs to, in id order, so the growth frontier,
  // and with it the ineligible block a grower reports, does not vary between
  // runs.
  std::vector<cfg::Block*> unit_of(cfg::Block* b) const;

  // Admission of the unit `b` belongs to.
  std::optional<BlockRefusal> admission(cfg::Block* b) const;

 private:
  // Admission of the node `rb` as a whole: every block of it is eligible.
  // The first offender's reason, in id order, is reported.
  std::optional<BlockRefusal> node_admission(const ReducedBlock* rb) const;

  const ReducedControlFlowGraph& m_rcfg;
  bool m_cyclic;
  bool m_hot_loop_interior;
  BlockAdmission m_admit_block;
  // The admission of each loop node asked about so far: every head whose
  // growth reaches a loop would otherwise check all of its blocks again. A
  // `RegionUnits` serves one method's discovery, on one thread.
  mutable UnorderedMap<const ReducedBlock*, std::optional<BlockRefusal>>
      m_loop_admissions;
  // Memoizes `takes_whole_node`, which asks about every block of a node and is
  // itself asked once per absorbed block per head.
  mutable UnorderedMap<const ReducedBlock*, bool> m_takes_whole_node;
};

// Why a region head yielded no region: its outcome and, when one block decided
// it, that block's refusal reason.
struct GrowthRefusal {
  CandidateFate fate;
  std::optional<BlockRefusal> reason;
};

// Every unit reachable from `entry` through units that may be part of a
// region, shrunk to the largest subset that only `entry` enters and that no
// throw edge crosses. `members` therefore has a single entry and no crossing
// throw edge by construction.
struct GrownRegion {
  cfg::Block* entry;
  UnorderedSet<cfg::Block*> members;
  // Every block outside `members` that a member branches or falls to, in id
  // order.
  std::vector<cfg::Block*> exits;
};

// Grows a region from `entry`, which is already admitted as a region head.
// Every unit it reaches that `units` admits joins the region. The region then
// shrinks to the largest subset that only `entry` enters and that no throw
// edge crosses, evicting whole units. A block outside it that a member
// branches or falls to is an exit. nullopt when a throw edge into or out of
// the unit of `entry` crosses the boundary, so that `entry` itself cannot stay.
std::optional<GrownRegion> grow_maximal_region(cfg::Block* entry,
                                               const RegionUnits& units);

// The continuations of a region with several exits, for a split that returns
// the index of the exit it left by: nullopt unless the grown region has
// 2..`max_exits` exits, all legal boundaries, holds a cycle only if `units`
// admits one, and defines no value live at any of them, since that index is
// its only result. Sets `*why` when it refuses a grown region with two or
// more exits.
std::optional<std::vector<cfg::Block*>> select_multi_exit(
    const GrownRegion& grown,
    const RegionUnits& units,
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

// The regions grown from `seed`, the region head, which is already admitted.
// Each is the units reachable from the head without passing its continuation
// (`rejoin`). `units` must admit each, no unit may hold the continuation, only
// the head may be entered from outside the region, no throw edge may cross
// its boundary, the region may hold a cycle only if `units` admits one, and
// at most `max_live_outs` registers a member writes may be live at the
// continuation. The continuation is normally the nearest post-dominator of
// the head outside its unit. When `units` admits that block too, such as a
// cold `cleanup()` after a cold if/else, the region may take it and end at a
// farther post-dominator, looking no further than the first one that `units`
// refuses (usually hot code). Each must be a block that control may land on,
// and a farther one may not lie inside a loop taken whole. Returns the region
// of every continuation that qualifies, farthest first, or none and sets
// `*why` when none does. `liveness` is computed only once a region reaches its
// continuation.
std::vector<SingleExitRegion> grow_to_rejoin(
    cfg::Block* seed,
    const RegionUnits& units,
    const PostDominators& postdoms,
    Lazy<LivenessFixpointIterator>& liveness,
    size_t max_live_outs,
    GrowthRefusal* why);

} // namespace method_splitting_impl
