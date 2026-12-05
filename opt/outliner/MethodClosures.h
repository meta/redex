/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <variant>
#include <vector>

#include "Debug.h"
#include "DeterministicContainers.h"
#include "ReducedControlFlow.h"

namespace method_splitting_impl {

struct Config; // MethodSplittingConfig.h
struct Stats; // MethodSplittingStats.h

// What became of a split candidate, its outcome: the stage that decided it,
// and why. Every candidate is recorded exactly once, at its final outcome, so
// for each kind of candidate, the number a run considered equals the sum of
// its outcome counts.
//
// A region candidate is one of three things: a region head (a cold block with
// a hot predecessor, see `RegionStrategy`) that discovery refuses; one of the
// regions grown from a head that discovery admits; or a switch group, which
// scoring builds from the regions of several cold cases of one switch. A
// suffix candidate is one the overhead-ratio sweep scored. `Emitted` is the
// only outcome that is not a drop.
enum class CandidateFate : uint8_t {
  // Region discovery, refusing the head's own block or loop.
  Discovery_MethodEntry, // the head's block or loop holds the method's entry
  Discovery_IrreducibleCycle, // a cycle entered at more than one block
  Discovery_Cycle, // the region would hold a cycle; `region_cyclic` is off
  Discovery_Return, // ends in a return
  Discovery_ResultReadingHead, // starts with `move-result*`/`move-exception`
  Discovery_ThrowEdge, // a block with a throw edge
  Discovery_Monitor, // entered with a monitor held, or holds a monitor op
  Discovery_FinalFieldPut,
  // Region discovery, ending a single-exit region at its continuation.
  Discovery_NoRejoin, // no post-dominator of the head is a legal boundary
  // Before its continuation, the region reaches a block it may not take.
  Discovery_LeavesBeforeRejoin,
  Discovery_SecondEntry, // a member is entered from outside the region
  // The continuation lies inside a loop the region would take whole.
  Discovery_RejoinInsideUnit,
  Discovery_ThrowEscapes, // a throw edge crosses the region's boundary
  Discovery_TooManyLiveOuts, // returns more values than a split can return
  // Scoring.
  // The host is not compiled, and a region saves only compiled code.
  Scoring_HostUncompiled,
  Scoring_BelowSplitFloor,
  Scoring_BelowRemainingFloor,
  // Per-candidate evaluation.
  Evaluation_EmptyHead,
  Evaluation_TooManyLiveIns,
  Evaluation_LiveInUntypable,
  Evaluation_LiveInDemandUnmet,
  // A synthesized argument type is not loadable: external and above the
  // min-sdk floor, or cross-store illegal. A nonzero count on a run that also
  // reports `min_sdk_no_file` means the gate rejected external types for want
  // of an api model rather than on a real min-sdk violation.
  Evaluation_ArgTypeIllegal,
  Evaluation_LiveInUninitialized,
  // The call would pass the value of an `unreachable`, which only a `throw`
  // may use.
  Evaluation_LiveInUnreachable,
  Evaluation_ReceiverUninitialized,
  Evaluation_LiveOutUntypable,
  // A type the split returns or casts a result to is not loadable, as for an
  // argument (`Evaluation_ArgTypeIllegal`).
  Evaluation_LiveOutTypeIllegal,
  // A result may be an object whose constructor has not run.
  Evaluation_LiveOutUninitialized,
  // The split would return the value of an `unreachable`, which only a `throw`
  // may use.
  Evaluation_LiveOutUnreachable,
  Evaluation_LiveOutDemandUnmet,
  // An array element would be cast back to a class the host may not name.
  Evaluation_CastTargetInaccessible,
  Evaluation_NoReturnTier,
  Evaluation_RegisterClass,
  Evaluation_NetNotPositive,
  // Selection, emission.
  Selection_Displaced, // an overlapping candidate ranked ahead claimed it
  Emission_StaleContinuation,
  Emission_DexLimit,
  Emitted,
};

inline constexpr size_t kCandidateFateCount =
    static_cast<size_t>(CandidateFate::Emitted) + 1;

// The metric name of each fate. Each entry names its fate, so the table can be
// checked against the enum's order.
struct CandidateFateName {
  CandidateFate fate;
  std::string_view name;
};
inline constexpr std::array<CandidateFateName, kCandidateFateCount>
    kCandidateFateNames{{
        {CandidateFate::Discovery_MethodEntry, "discovery_method_entry"},
        {CandidateFate::Discovery_IrreducibleCycle,
         "discovery_irreducible_cycle"},
        {CandidateFate::Discovery_Cycle, "discovery_cycle"},
        {CandidateFate::Discovery_Return, "discovery_return"},
        {CandidateFate::Discovery_ResultReadingHead,
         "discovery_result_reading_head"},
        {CandidateFate::Discovery_ThrowEdge, "discovery_throw_edge"},
        {CandidateFate::Discovery_Monitor, "discovery_monitor"},
        {CandidateFate::Discovery_FinalFieldPut, "discovery_final_field_put"},
        {CandidateFate::Discovery_NoRejoin, "discovery_no_rejoin"},
        {CandidateFate::Discovery_LeavesBeforeRejoin,
         "discovery_leaves_before_rejoin"},
        {CandidateFate::Discovery_SecondEntry, "discovery_second_entry"},
        {CandidateFate::Discovery_RejoinInsideUnit,
         "discovery_rejoin_inside_unit"},
        {CandidateFate::Discovery_ThrowEscapes, "discovery_throw_escapes"},
        {CandidateFate::Discovery_TooManyLiveOuts,
         "discovery_too_many_live_outs"},
        {CandidateFate::Scoring_HostUncompiled, "scoring_host_uncompiled"},
        {CandidateFate::Scoring_BelowSplitFloor, "scoring_below_split_floor"},
        {CandidateFate::Scoring_BelowRemainingFloor,
         "scoring_below_remaining_floor"},
        {CandidateFate::Evaluation_EmptyHead, "evaluation_empty_head"},
        {CandidateFate::Evaluation_TooManyLiveIns,
         "evaluation_too_many_live_ins"},
        {CandidateFate::Evaluation_LiveInUntypable,
         "evaluation_live_in_untypable"},
        {CandidateFate::Evaluation_LiveInDemandUnmet,
         "evaluation_live_in_demand_unmet"},
        {CandidateFate::Evaluation_ArgTypeIllegal,
         "evaluation_arg_type_illegal"},
        {CandidateFate::Evaluation_LiveInUninitialized,
         "evaluation_live_in_uninitialized"},
        {CandidateFate::Evaluation_LiveInUnreachable,
         "evaluation_live_in_unreachable"},
        {CandidateFate::Evaluation_ReceiverUninitialized,
         "evaluation_receiver_uninitialized"},
        {CandidateFate::Evaluation_LiveOutUntypable,
         "evaluation_live_out_untypable"},
        {CandidateFate::Evaluation_LiveOutTypeIllegal,
         "evaluation_live_out_type_illegal"},
        {CandidateFate::Evaluation_LiveOutUninitialized,
         "evaluation_live_out_uninitialized"},
        {CandidateFate::Evaluation_LiveOutUnreachable,
         "evaluation_live_out_unreachable"},
        {CandidateFate::Evaluation_LiveOutDemandUnmet,
         "evaluation_live_out_demand_unmet"},
        {CandidateFate::Evaluation_CastTargetInaccessible,
         "evaluation_cast_target_inaccessible"},
        {CandidateFate::Evaluation_NoReturnTier, "evaluation_no_return_tier"},
        {CandidateFate::Evaluation_RegisterClass, "evaluation_register_class"},
        {CandidateFate::Evaluation_NetNotPositive,
         "evaluation_net_not_positive"},
        {CandidateFate::Selection_Displaced, "selection_displaced"},
        {CandidateFate::Emission_StaleContinuation,
         "emission_stale_continuation"},
        {CandidateFate::Emission_DexLimit, "emission_dex_limit"},
        {CandidateFate::Emitted, "emitted"},
    }};
static_assert(
    [] {
      for (size_t i = 0; i < kCandidateFateCount; ++i) {
        if (kCandidateFateNames[i].fate != static_cast<CandidateFate>(i) ||
            kCandidateFateNames[i].name.empty()) {
          return false;
        }
      }
      return true;
    }(),
    "one name per CandidateFate, in enum order");

inline std::string_view describe(CandidateFate fate) {
  return kCandidateFateNames[static_cast<size_t>(fate)].name;
}

// Whether `fate` refuses a region at discovery, before it is scored. The
// discovery outcomes open the enum, end with `Discovery_TooManyLiveOuts`, and
// are each named `discovery_...`.
constexpr bool is_discovery_fate(CandidateFate fate) {
  return fate <= CandidateFate::Discovery_TooManyLiveOuts;
}
static_assert(
    [] {
      for (size_t i = 0; i < kCandidateFateCount; ++i) {
        if (is_discovery_fate(static_cast<CandidateFate>(i)) !=
            kCandidateFateNames[i].name.starts_with("discovery_")) {
          return false;
        }
      }
      return true;
    }(),
    "the discovery fates are exactly the ones named discovery_...");

// Why a block may not be part of a region. Region discovery's per-block check
// returns it, or nullopt for a block that may be.
enum class BlockRefusal : uint8_t {
  Cycle, // a cycle while `region_cyclic` is off
  Hot, // a hot block, which stays in the host
  GhostExit, // the synthetic exit, which holds no code
  MethodEntry, // the method's entry block
  Return, // ends in a return
  ResultReadingHead, // starts with `move-result*` or `move-exception`
  ThrowEdge, // a throw edge enters or leaves it
  Monitor, // entered with a monitor held, or holds a monitor op
  FinalFieldPut, // in an initializer, writes a final field of its class
};

inline constexpr size_t kBlockRefusalCount =
    static_cast<size_t>(BlockRefusal::FinalFieldPut) + 1;

struct BlockRefusalName {
  BlockRefusal refusal;
  std::string_view name;
};
inline constexpr std::array<BlockRefusalName, kBlockRefusalCount>
    kBlockRefusalNames{{
        {BlockRefusal::Cycle, "cycle"},
        {BlockRefusal::Hot, "hot"},
        {BlockRefusal::GhostExit, "ghost_exit"},
        {BlockRefusal::MethodEntry, "method_entry"},
        {BlockRefusal::Return, "return"},
        {BlockRefusal::ResultReadingHead, "result_reading_head"},
        {BlockRefusal::ThrowEdge, "throw_edge"},
        {BlockRefusal::Monitor, "monitor"},
        {BlockRefusal::FinalFieldPut, "final_field_put"},
    }};
static_assert(
    [] {
      for (size_t i = 0; i < kBlockRefusalCount; ++i) {
        if (kBlockRefusalNames[i].refusal != static_cast<BlockRefusal>(i) ||
            kBlockRefusalNames[i].name.empty()) {
          return false;
        }
      }
      return true;
    }(),
    "one name per BlockRefusal, in enum order");

inline std::string_view describe(BlockRefusal refusal) {
  return kBlockRefusalNames[static_cast<size_t>(refusal)].name;
}

// Why `select_multi_exit` refuses a grown region with two or more exits.
enum class MultiExitRefusal : uint8_t {
  TooManyExits, // more than `max_exits`
  IllegalExit, // an exit that is not a legal boundary (`is_legal_boundary`)
  Cycle, // a cycle of two or more blocks while `region_cyclic` is off
  LiveOut, // a value the region defines is live at an exit
};

// The outcome of a region head whose own block or loop is refused for
// `refusal`. A hot block and the synthetic exit block are never heads, so
// neither has an outcome here. A region whose control reaches one of them
// before its continuation is refused as `Discovery_LeavesBeforeRejoin`.
constexpr std::optional<CandidateFate> seed_refusal_fate(BlockRefusal refusal) {
  switch (refusal) {
  case BlockRefusal::Cycle:
    return CandidateFate::Discovery_Cycle;
  case BlockRefusal::Hot:
  case BlockRefusal::GhostExit:
    return std::nullopt;
  case BlockRefusal::MethodEntry:
    return CandidateFate::Discovery_MethodEntry;
  case BlockRefusal::Return:
    return CandidateFate::Discovery_Return;
  case BlockRefusal::ResultReadingHead:
    return CandidateFate::Discovery_ResultReadingHead;
  case BlockRefusal::ThrowEdge:
    return CandidateFate::Discovery_ThrowEdge;
  case BlockRefusal::Monitor:
    return CandidateFate::Discovery_Monitor;
  case BlockRefusal::FinalFieldPut:
    return CandidateFate::Discovery_FinalFieldPut;
  }
  not_reached();
}

struct Closure;

// The order every region walk visits blocks in: by id, which does not vary
// between runs as pointer order does.
inline bool block_id_less(const cfg::Block* a, const cfg::Block* b) {
  return a->id() < b->id();
}

// The blocks one split takes: those of one region, or those of all the
// regions (the members) it takes from several cases of a switch. Each
// member's blocks are listed in id order, members in order, and no block is
// listed twice. Id order is not control-flow order: `blocks().front()` is the
// first member's lowest-id block, not necessarily the region head. The head is
// the closure's `target`.
class RegionMembers {
 public:
  // One region's blocks, sorted here by id.
  explicit RegionMembers(std::vector<cfg::Block*> blocks);
  // The union of the regions of the closures in `members`.
  explicit RegionMembers(const std::vector<const Closure*>& members);

  const std::vector<cfg::Block*>& blocks() const { return m_blocks; }
  const UnorderedSet<cfg::BlockId>& ids() const { return m_ids; }
  bool contains(cfg::BlockId id) const { return m_ids.contains(id); }

  // Every edge from a member block to a block outside the region: grouped by
  // member, in member order, and within a member sorted by target id, then by
  // edge type and case key.
  std::vector<cfg::Edge*> exit_edges() const;

  // `exit_edges`, grouped by return site: the edges from one member to one
  // block outside the region, in `exit_edges` order. A split gives each site
  // one return block, which all of the site's edges reach.
  std::vector<std::vector<cfg::Edge*>> exit_sites() const;

  // The same blocks, looked up by id in `cfg`, which must be a copy of the cfg
  // these blocks were collected from.
  RegionMembers in(cfg::ControlFlowGraph& cfg) const;

 private:
  RegionMembers() = default;

  std::vector<cfg::Block*> m_blocks;
  UnorderedSet<cfg::BlockId> m_ids;
};

// Where control leaves a region. A single-exit region has one continuation,
// `rejoin`: the host block where every path out of the region goes. It is a
// real block, never the synthetic exit block, and not always the head's
// immediate post-dominator (see `grow_to_rejoin`).
struct SingleExit {
  cfg::Block* rejoin;
};
// A multi-exit region leaves through two or more continuation blocks, kept
// here distinct and in block-id order. The split returns the index of the one
// it left by, and the call block branches on that index to that continuation.
struct MultiExit {
  std::vector<cfg::Block*> targets;
};
using RegionExits = std::variant<SingleExit, MultiExit>;

// Per-region metadata attached to a `Closure` when the closure was
// produced by region discovery rather than suffix discovery.
// Suffix closures have `closure.region == std::nullopt`.
struct RegionInfo {
  RegionExits exits;
  RegionMembers members;
  // The region's results: the registers it writes whose values the host
  // reads after it, so the split must return them; in register order. (Its
  // arguments, likewise, are the host values the split reads.) Throughout the
  // region splitter, `k` is the number of results. `k` decides how the split
  // returns them: k=0 returns void, k=1 returns the value directly, and k>=2
  // packs the values into an array. A wide value counts once and is named by
  // its low register.
  //
  // Always empty for a multi-exit region: its only result is the index of the
  // exit it left by, so a region that defines a value live after it cannot be
  // multi-exit.
  std::vector<reg_t> live_outs;

  bool is_multi_exit() const {
    return std::holds_alternative<MultiExit>(exits);
  }
  // The continuation of a single-exit region.
  cfg::Block* rejoin_block() const {
    const auto* single = std::get_if<SingleExit>(&exits);
    always_assert_log(single != nullptr,
                      "rejoin_block() of a multi-exit region");
    return single->rejoin;
  }
  // Every block that control can leave the region to: the one continuation of
  // a single-exit region, or those of a multi-exit region in block-id order.
  std::vector<cfg::Block*> continuations() const {
    if (const auto* single = std::get_if<SingleExit>(&exits)) {
      return {single->rejoin};
    }
    return std::get<MultiExit>(exits).targets;
  }
};

// Whether control leaving a region may land on `b`. A block that starts with
// `move-result*` or `move-exception` reads the result of the instruction that
// ends its predecessor: an invoke, another result-producing opcode, or a throw.
// The two must stay together. If a region ended in that producer, the producer
// would move into the split while the host still runs the `move-result*` or
// `move-exception`, with nothing left in front of it to read from.
inline bool can_be_region_boundary(const cfg::Block* b) {
  return !b->starts_with_move_result() && !b->starts_with_move_exception();
}

// Whether `b` is the synthetic exit `calculate_exit_block` creates for a method
// with several returns, wired to each of them by `EDGE_GHOST`. It holds no code
// and does not survive a cfg rebuild, so it is never part of a region. A
// single-return method's `exit_block()` is its real return block.
inline bool is_ghost_exit_block(const cfg::ControlFlowGraph& cfg,
                                const cfg::Block* b) {
  return b == cfg.exit_block() &&
         cfg.get_pred_edge_of_type(b, cfg::EDGE_GHOST) != nullptr;
}

// How emission edits the host's switch. `None` makes no switch edit: the
// split takes one block's predecessors. `DeleteGrouped` serves a split that
// takes several cases: it deletes the grouped case keys and, when the default
// edge is grouped too, points that edge at the call block (see
// `RegionStrategy`). `Retarget` serves such a split too: it points every
// grouped edge at the call block.
enum class HostSwitchEdit : uint8_t { None, Retarget, DeleteGrouped };

// What a host switch edit does to one of the switch's edges.
enum class SwitchEdgeEdit : uint8_t { Keep, Delete, ToLaunchpad };

// What `edit` does to one edge of the host switch. `into_taken_head` says
// whether the edge enters a head the split takes, and `is_default` whether it
// is the switch's default edge. The net saving and emission both ask this.
inline SwitchEdgeEdit host_switch_edge_edit(HostSwitchEdit edit,
                                            bool into_taken_head,
                                            bool is_default) {
  if (!into_taken_head) {
    return SwitchEdgeEdit::Keep;
  }
  switch (edit) {
  case HostSwitchEdit::None:
    return SwitchEdgeEdit::Keep;
  case HostSwitchEdit::Retarget:
    return SwitchEdgeEdit::ToLaunchpad;
  case HostSwitchEdit::DeleteGrouped:
    // A deleted case key falls through to the default edge.
    return is_default ? SwitchEdgeEdit::ToLaunchpad : SwitchEdgeEdit::Delete;
  }
  not_reached();
}

// A split candidate: for a suffix, every block reachable from a reduced block;
// for a region, the blocks `region->members` lists.
//
// Membership is a set of cfg blocks, `cfg_blocks`. For a suffix closure the
// set is the union of the blocks of `reduced_components`. For a region it
// holds the same blocks as `region->members`, the id-sorted view the emitter
// walks. A region can be a strict subset of a reduced node: a cold branch
// inside a hot loop takes some of the loop's blocks and leaves the rest in the
// host. So the reduced node cannot answer membership for such a region.
//
// `reduced_components` is the coarse node view: the reduced nodes the closure
// touches, for code that works on nodes, such as reduced-graph walks
// (`rcfg.reachable`). `srcs` are the predecessors of `target` from outside
// `cfg_blocks`.
struct Closure {
  const ReducedBlock* reduced_block;
  UnorderedSet<const ReducedBlock*> reduced_components;
  UnorderedSet<cfg::Block*> cfg_blocks;
  UnorderedSet<cfg::Block*> srcs;
  cfg::Block* target;
  // Set for region closures; nullopt for suffix closures.
  std::optional<RegionInfo> region;

  bool contains(const cfg::Block* b) const {
    return cfg_blocks.contains(const_cast<cfg::Block*>(b));
  }
};

// The switch a closure's case branches from, for grouping the cold cases of
// one switch into a switch group: the lowest-id `BRANCH_SWITCH` block among
// the closure's `srcs`, or nullptr when there is none (as for the cold arm of
// an `if`, which is never grouped). This block is part of the key that groups
// cases. `srcs` is an `UnorderedSet` whose iteration order varies between
// runs, so the first switch found would group cases differently from build to
// build; the lowest id does not.
inline cfg::Block* region_switch_pred(const UnorderedSet<cfg::Block*>& srcs) {
  cfg::Block* sw = nullptr;
  for (auto* s : UnorderedIterable(srcs)) {
    if (s->branchingness() == opcode::BRANCH_SWITCH &&
        (sw == nullptr || s->id() < sw->id())) {
      sw = s;
    }
  }
  return sw;
}

// A set of closures associated with a particular method.
struct MethodClosures {
  DexMethod* method;
  size_t original_size;
  std::shared_ptr<const ReducedControlFlowGraph> rcfg;
  std::vector<Closure> closures;
};

// Normalizes `method`'s CFG IN PLACE so it is ready to be split: merges every
// return-only successor block into its sole predecessor, and drops unreachable
// blocks. Optionally also splits oversized blocks.
//
// Merges every return-only successor into its sole predecessor, so a rejoin
// block whose only instruction is a `return` does not survive: its return is
// absorbed into the cold predecessor, which then reads as a return-shaped block
// and is rejected downstream with no useful error. A rejoin needs at least one
// non-return instruction (fixtures get one from `nonMergeableRejoin()`).
void normalize_cfg_for_splitting(
    DexMethod* method, std::optional<uint64_t> split_block_size = std::nullopt);

// Builds the reduced view of an already-normalized CFG. Does NOT modify the
// method -- the pointer is non-const only because `ReducedControlFlowGraph`
// takes a mutable `cfg&`.
//
// Precondition: `normalize_cfg_for_splitting` has run on `method`. Asserted,
// because a reduced graph built over an unnormalized CFG is silently wrong
// rather than obviously broken.
std::shared_ptr<const ReducedControlFlowGraph> reduce_cfg(DexMethod* method);

// Strategy that produces a set of `Closure` candidates for a single
// method. Callers may run more than one strategy and concatenate the
// candidates before scoring.
class ClosureDiscoveryStrategy {
 public:
  virtual ~ClosureDiscoveryStrategy() = default;
  virtual std::vector<Closure> discover(
      DexMethod* method, const ReducedControlFlowGraph& rcfg) const = 0;
};

class SuffixStrategy : public ClosureDiscoveryStrategy {
 public:
  std::vector<Closure> discover(
      DexMethod* method, const ReducedControlFlowGraph& rcfg) const override;
};

// Discovers cold regions: sets of cold blocks that a new static method, the
// split, can take out of the method they are in, the host. A region starts at
// its head, a cold block entered from hot code (for a loop taken whole, the
// loop's one entry block), and control enters the region only there. In the
// host, the edges into the head go instead to a new call block
// (`make_launchpad`). The call block calls the split, stores the results into
// the host's registers, and jumps to the region's continuation: the block
// where the host resumes after the call. (A suffix split's call block instead
// returns what the split returns.)
//
// A single-exit region has one continuation, a post-dominator of the head,
// and returns at most `max_marshalable_live_outs` values. One head may have
// several such continuations (`grow_to_rejoin`, farthest first), and each
// gives a region. A multi-exit region instead takes what the head reaches,
// shrunk to the largest part that only the head enters, and leaves for two or
// more continuations. It returns the index of the one it left by, and the
// call block branches on that index, so no value the region defines may be
// live at any of them. Every continuation is a block that control may land
// on. Returns one `Closure` per region. A head can give several: its
// multi-exit region and its single-exit regions all compete in selection.
// Eligibility includes these checks:
// - a loop joins a region whole, and only with `region_cyclic` on. Under
//   `region_hot_loop_interior`, a loop with a block no region may take is not
//   taken whole: its other blocks join one by one, and a region holds a cycle
//   of several blocks only with `region_cyclic` on;
// - no throw edge crosses the region's boundary;
// - each region block is entered with no monitor held;
// - no region block is in the final-field-put exclusion set.
//
// Choosing heads, growth, the shrink and the single-exit cut all work in the
// units `RegionUnits` defines: a single block, or a loop taken whole.
class RegionStrategy : public ClosureDiscoveryStrategy {
 public:
  // `stats` receives the outcome of every head discovery refuses, and counts
  // as a candidate each head it considers and each further region a head
  // yields.
  RegionStrategy(const Config& config, Stats& stats)
      : m_config(config), m_stats(stats) {}
  std::vector<Closure> discover(
      DexMethod* method, const ReducedControlFlowGraph& rcfg) const override;

 private:
  const Config& m_config;
  Stats& m_stats;
};

// Find potentially relevant closures for a method. Thin dispatcher
// over `SuffixStrategy` retained for callers that don't yet have a
// strategy registry; new code should construct a strategy directly.
std::shared_ptr<MethodClosures> discover_closures(
    DexMethod* method, std::shared_ptr<const ReducedControlFlowGraph> rcfg);

} // namespace method_splitting_impl
