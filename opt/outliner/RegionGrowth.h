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
 * The units a region starts from and grows in, and whether a region may take
 * each. Every unit is one node of the reduced CFG, which collapses each loop
 * into one node. A loop travels whole: entering it piecemeal from outside would
 * be a second way in, and taking part of it would cut a cycle the region has to
 * contain. So a region takes a loop only if it may take every block in it.
 *
 * The caller decides which blocks are eligible (hotness, shape, monitors,
 * final-field puts) and passes that check in as `admit_block`.
 */
class RegionUnits {
 public:
  // nullopt when `b` of node `rb` may join a region, else why not.
  using BlockAdmission = std::function<std::optional<BlockRefusal>(
      const ReducedBlock* rb, cfg::Block* b)>;

  RegionUnits(const ReducedControlFlowGraph& rcfg,
              const Config& config,
              BlockAdmission admit_block);

  const ReducedControlFlowGraph& rcfg() const { return m_rcfg; }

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
  BlockAdmission m_admit_block;
  // The admission of each loop node asked about so far: every head whose
  // growth reaches a loop would otherwise check all of its blocks again. A
  // `RegionUnits` serves one method's discovery, on one thread.
  mutable UnorderedMap<const ReducedBlock*, std::optional<BlockRefusal>>
      m_loop_admissions;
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

// The continuations of a region with several exits, for a selector-return
// split: nullopt unless the grown region has 2..`max_exits` exits, has only
// legal boundaries as exits, and defines no value live at any of them, since
// the selector is the split's only result. Sets `*why` when it refuses a
// grown region with two or more exits.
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

// The region grown from `seed`, which is already admitted as a head: the units
// reachable from it without passing the continuation. `units` must admit each,
// no unit may hold the continuation, only `seed` may be entered from outside
// the region, no throw edge may cross its boundary, and at most `max_live_outs`
// registers a member writes may be live at the continuation. The continuation
// is normally the nearest post-dominator of the head outside its unit. When
// `units` admits that block too, such as a cold `cleanup()` after a cold
// if/else, the region may take it and end at a farther post-dominator, looking
// no further than the first one that `units` refuses (usually hot code). Each
// must be a block that control may land on, and none may lie inside a loop the
// region takes. Returns the region of every continuation that qualifies,
// farthest first, or none and sets `*why` when none does. `liveness` is
// computed only once a region reaches its continuation.
std::vector<SingleExitRegion> grow_to_rejoin(
    cfg::Block* seed,
    const RegionUnits& units,
    const PostDominators& postdoms,
    Lazy<LivenessFixpointIterator>& liveness,
    size_t max_live_outs,
    GrowthRefusal* why);

} // namespace method_splitting_impl
