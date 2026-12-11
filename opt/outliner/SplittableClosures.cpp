/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "SplittableClosures.h"

#include <algorithm>
#include <cinttypes>
#include <deque>
#include <functional>
#include <map>
#include <optional>
#include <tuple>
#include <vector>

#include <sparta/PatriciaTreeSet.h>

#include "BaselineProfile.h"
#include "ClosureAggregator.h"
#include "ConcurrentContainers.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "InstructionLowering.h"
#include "Lazy.h"
#include "Liveness.h"
#include "MethodUtil.h"
#include "OutlinerTypeAnalysis.h"
#include "RefChecker.h"
#include "RegionReachingDefs.h"
#include "RegisterType.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitNetSaving.h"
#include "Timer.h"
#include "Trace.h"
#include "UninitializedObjects.h"
#include "WorkQueue.h"

namespace {

using namespace method_splitting_impl;
using namespace outliner_impl;
using namespace uninitialized_objects;

// The ids of `closures`' head blocks.
UnorderedSet<cfg::BlockId> collect_head_ids(
    const std::vector<const Closure*>& closures) {
  UnorderedSet<cfg::BlockId> ids;
  for (const auto* c : closures) {
    ids.insert(c->target->id());
  }
  return ids;
}

// What a candidate's net saving is read for: nothing, ranking only, or
// deciding whether the candidate is split. With region splitting on, either
// use also ranks the candidate (`SelectionRank`).
enum class NetSavingUse : uint8_t { None, RankOnly, Gate };

struct ScoredClosure {
  cfg::Block* switch_block{nullptr};
  std::vector<const Closure*> closures;
  // The heads of `closures` (`collect_head_ids`). A split that takes several
  // cases of `switch_block` takes the switch's edges into these heads.
  UnorderedSet<cfg::BlockId> grouped_heads;
  // The reduced nodes of all `closures`, a coarse view used only for
  // reduced-graph walks and suffix tie-breaks. Ask membership of `cfg_blocks`.
  UnorderedSet<const ReducedBlock*> reduced_components;
  // The candidate's membership: the union of its closures' `cfg_blocks`. Its
  // code units (`covered_code_units`), the typing of its arguments and
  // results, the register-class scan, a switch group's duplicated code and
  // the phase-2 overlap checks are all computed over it.
  UnorderedSet<cfg::Block*> cfg_blocks;
  size_t split_size{};
  size_t remaining_size{};
  // The code units of the closures' blocks. The split copies these blocks, and
  // the candidate's fate counts these code units.
  size_t covered_code_units{0};
  // The code units the split takes out of the host: its blocks the host no
  // longer reaches once the split's edit is applied. A block the host can
  // still enter stays there too, so the split duplicates it rather than taking
  // it out. Set in `score()`; read by `net_saving_input`.
  size_t evicted_size{};
  // The part of `evicted_size` in hot blocks. This hot code leaves compiled
  // code too, but a split that is not hot is not compiled, so the hot code then
  // runs interpreted. The net saving therefore counts only cold code as saved.
  size_t evicted_hot_size{0};
  // The duplicated members' dex code units (`dex_code_units`).
  size_t duplicated_dex_code_units{0};
  // Whether only a net gate's lowered size floors admit the candidate.
  bool below_legacy_floors{false};
  std::optional<HotSplitKind> hot_split_kind{std::nullopt};
  bool is_large_packed_switch{false};
  bool creates_large_sparse_switch{false};
  bool destroys_large_packed_switch{false};
  std::vector<ClosureArgument> args;
  SplitKind kind{SplitKind::Suffix};
  // Whether the net saving is read, and what for; decided in `score`.
  NetSavingUse net_saving_use{NetSavingUse::None};
  // The region split's shape, built in phase 1 once its signature is typed.
  // nullopt for a suffix, and for a region before typing.
  std::optional<RegionPlan> region_plan{std::nullopt};
  // The net saving of a net-evaluated candidate (`split_net_saving`). It is
  // computed in phase 1, once the signature is typed and before phase-2
  // selection takes any blocks. So a candidate the net refuses is dropped
  // before selection and cannot displace the higher-net candidates it
  // overlaps. Every region is evaluated. A hot-cold suffix on a compiled host
  // is evaluated when its net gate applies, or when region splitting is on
  // (for ranking, `SelectionRank`). A sub-floor cold tail is evaluated when
  // its net gate applies.
  std::optional<ClosureNetTerms> net_terms{std::nullopt};
  // The compiled copies of the host its net saving counts (`split_net_saving`),
  // and those after the split where it changes them.
  size_t compiled_copies{1};
  std::optional<NetSavingInput::CopiesAfter> copies_after{std::nullopt};
  // The partition of `switch_block`'s edges by `grouped_heads`; set for a
  // candidate taking several cases of a switch.
  std::optional<SwitchPartition> dispatch{std::nullopt};
  // The return blocks a switch group's split is emitted with.
  size_t fan_return_sites{0};
  // Set once phase 1 has evaluated the candidate.
  SelectionRank rank{};

  bool is_region() const { return kind == SplitKind::Region; }

  bool contains(const cfg::Block* b) const {
    return cfg_blocks.contains(const_cast<cfg::Block*>(b));
  }

  const Closure& representative_region_closure() const {
    always_assert(is_region());
    always_assert(!closures.empty());
    const auto* representative = closures.front();
    always_assert(representative != nullptr);
    always_assert(representative->region.has_value());
    return *representative;
  }

  const RegionInfo& representative_region() const {
    return *representative_region_closure().region;
  }

  int is_switch() const { return switch_block != nullptr ? 1 : 0; }

  // Not unique: for a switch-group candidate this is the switch block's id,
  // and every group off one switch predecessor shares it; the regions grown
  // from one head share their head's id. Comparators must add further
  // tie-breaks -- see `head_ids()` and `region_block_count()`.
  size_t id() const {
    if (switch_block != nullptr) {
      return switch_block->id();
    }
    return only(closures)->target->id();
  }

  // See `SplittableClosure::head_ids`.
  std::vector<cfg::BlockId> head_ids() const {
    return SplittableClosure::head_ids(closures);
  }

  size_t region_block_count() const {
    return SplittableClosure::region_block_count(closures);
  }
};

// For a given switch-block/closures, find all incoming preds which will be
// eliminated by splitting them out.
UnorderedSet<const ReducedEdge*> get_except_preds(
    cfg::Block* switch_block,
    const std::vector<const Closure*>& closures,
    const UnorderedSet<const ReducedBlock*>& reduced_components,
    UnorderedSet<int32_t>* except_case_keys) {
  UnorderedSet<const ReducedEdge*> except_preds;
  for (const auto* c : closures) {
    insert_unordered_iterable(except_preds, c->reduced_block->preds);
  }
  if (switch_block != nullptr) {
    for (const auto* c : closures) {
      for (const auto* pred : UnorderedIterable(c->reduced_block->preds)) {
        if (reduced_components.count(pred->src) != 0u) {
          continue;
        }
        // Decide first, then collect. The two questions are independent, and
        // interleaving them made the answer depend on hash order: the old loop
        // broke out on the first non-switch edge, so a pred that was going to
        // be erased anyway still contributed the case keys of whichever of its
        // edges happened to be visited before that one.
        //
        // An erased pred contributes no keys. It keeps a way into the host that
        // does not come from the switch, so its cases are not eliminated by
        // splitting and must not be counted as if they were.
        if (unordered_any_of(pred->edges, [switch_block](const cfg::Edge* e) {
              return e->src() != switch_block;
            })) {
          except_preds.erase(pred);
          continue;
        }
        for (const auto* e : UnorderedIterable(pred->edges)) {
          if (e->type() == cfg::EDGE_BRANCH) {
            except_case_keys->insert(*e->case_key());
          }
        }
      }
    }
  }
  return except_preds;
}

// The blocks reachable from `roots` along the edges `cut` keeps.
UnorderedSet<cfg::Block*> reachable_blocks(
    const std::vector<cfg::Block*>& roots,
    const std::function<bool(const cfg::Edge*)>& cut) {
  UnorderedSet<cfg::Block*> reached;
  std::deque<cfg::Block*> work;
  for (auto* r : roots) {
    if (reached.insert(r).second) {
      work.push_back(r);
    }
  }
  while (!work.empty()) {
    auto* b = work.front();
    work.pop_front();
    for (const auto* e : b->succs()) {
      if (!cut(e) && reached.insert(e->target()).second) {
        work.push_back(e->target());
      }
    }
  }
  return reached;
}

// The code units of `blocks`.
size_t code_units_of(const UnorderedSet<cfg::Block*>& blocks) {
  return unordered_accumulate(blocks, size_t{0}, [](size_t acc, const auto* b) {
    return acc + b->estimate_code_units();
  });
}

bool is_large(const Config& config,
              cfg::Block* switch_block,
              const UnorderedSet<int32_t>* except_case_keys = nullptr) {
  // ">" and not ">=" because the succs include the default edge.
  return switch_block->succs().size() -
             (except_case_keys != nullptr ? except_case_keys->size() : 0) >
         config.min_large_switch_size;
}

bool is_packed(cfg::Block* switch_block,
               const UnorderedSet<int32_t>* except_case_keys = nullptr) {
  instruction_lowering::CaseKeysExtentBuilder ckeb;
  for (auto* e : switch_block->succs()) {
    if (e->type() != cfg::EDGE_BRANCH) {
      continue;
    }
    auto case_key = *e->case_key();
    if ((except_case_keys != nullptr) &&
        (except_case_keys->count(case_key) != 0u)) {
      continue;
    }
    ckeb.insert(case_key);
  }
  return !ckeb->sufficiently_sparse();
}

// The two size floors of a candidate: what it must take (a suffix's estimated
// split size; the code units a region evicts) and what the host must keep.
struct SizeFloors {
  uint64_t split;
  uint64_t remaining;
};

// The size floors of a candidate of `kind`. A suffix uses its kind's floors,
// except that the host of a hot-cold suffix must keep the hot floor. A region
// has a pair of floors of its own. A net gate that applies to the candidate
// (`gate`) lowers both floors to `min_suffix_sub_floor_split_size` where that
// is lower, so that its net saving can admit a candidate below its kind's
// floors.
SizeFloors floors_for(const Config& config,
                      HotSplitKind kind,
                      bool is_region,
                      bool gate) {
  // Every region's head is a cold block entered from hot code.
  always_assert(!is_region || kind == HotSplitKind::HotCold);
  SizeFloors floors{};
  switch (kind) {
  case HotSplitKind::Hot:
    floors = {config.min_hot_split_size, config.min_hot_split_size};
    break;
  case HotSplitKind::HotCold:
    floors = is_region ? SizeFloors{config.min_region_evicted_code_units,
                                    config.min_region_remaining_code_units}
                       : SizeFloors{config.min_hot_cold_split_size,
                                    config.min_hot_split_size};
    break;
  case HotSplitKind::Cold:
    floors = {config.min_cold_split_size, config.min_cold_split_size};
    break;
  }
  if (gate) {
    always_assert(!is_region && kind != HotSplitKind::Hot);
    floors.split =
        std::min(floors.split, config.min_suffix_sub_floor_split_size);
    floors.remaining =
        std::min(floors.remaining, config.min_suffix_sub_floor_split_size);
  }
  return floors;
}

// What the host keeps, block by block, once a split of `sc` is applied: what
// the method entry still reaches and, for a region, what the continuations its
// call block jumps to reach. Emission sends to the call block the switch's
// edges into the grouped heads (for a group), or every edge into the head (for
// one closure). It leaves every other edge in place. That includes an edge
// from a closure block the host still reaches, so the block that edge enters
// stays in the host too. A region's call block then jumps to the region's
// continuation (`region_continuations`), which the entry alone may reach only
// through the region: a walk from the entry alone would understate what the
// host keeps, and the remaining floor could refuse a region it should admit.
UnorderedSet<cfg::Block*> host_blocks_kept(cfg::ControlFlowGraph& cfg,
                                           const ScoredClosure& sc) {
  always_assert(!sc.closures.empty());
  const auto* head = sc.closures.front()->target;
  std::vector<cfg::Block*> roots{cfg.entry_block()};
  if (sc.is_region()) {
    const auto continuations = region_continuations(sc.closures);
    roots.insert(roots.end(), continuations.begin(), continuations.end());
  }
  return reachable_blocks(roots, [&](const cfg::Edge* e) {
    return sc.switch_block != nullptr
               ? e->src() == sc.switch_block &&
                     sc.grouped_heads.contains(e->target()->id())
               : e->target() == head;
  });
}

// Sizes what a split of `sc` evicts from the host and what it duplicates,
// given the blocks the host keeps (`host_blocks_kept`).
void size_eviction(const UnorderedSet<cfg::Block*>& remaining_cfg_blocks,
                   ScoredClosure* sc) {
  // A block of the split that the host still reaches exists in both methods;
  // every other block leaves the host.
  size_t duplicated_size = 0;
  for (auto* b : UnorderedIterable(sc->cfg_blocks)) {
    const auto units = b->estimate_code_units();
    if (remaining_cfg_blocks.contains(b)) {
      duplicated_size += units;
      sc->duplicated_dex_code_units += dex_code_units(b);
    } else if (is_hot(b)) {
      sc->evicted_hot_size += units;
    }
  }
  sc->evicted_size = sc->covered_code_units - duplicated_size;
}

// How hot a region split of `closures` is. As for a suffix
// (`classify_hot_split_kind`), the predecessors of the target from outside the
// membership (`srcs`) decide, each judged by its reduced node's hotness. For a
// closure that is a union of whole nodes, these are exactly the nodes feeding
// its head node. A src inside a loop node is judged by the loop's hotness
// rather than its own. The verdict is unaffected: every region head has a hot
// predecessor, which is a src because no region holds a hot block, and the
// node holding that predecessor is hot too.
//
// A region's own hotness is that of its own blocks, not of its reduced node. A
// loop node is hot if any of its blocks is, so a cold region that is a strict
// part of it would be classified `Hot`. That is more than a wrong label: a
// `Hot` split takes the root's profile stats and stays compiled. For a region
// that is a union of whole nodes, the two answers agree.
HotSplitKind classify_region_hot_split_kind(
    const ReducedControlFlowGraph& rcfg,
    const std::vector<const Closure*>& closures) {
  bool any_src_hot{false};
  bool any_target_hot{false};
  for (const auto* c : closures) {
    always_assert(c->region.has_value());
    for (auto* src : UnorderedIterable(c->srcs)) {
      any_src_hot |= rcfg.get_reduced_block(src)->is_hot;
    }
    for (auto* b : c->region->members.blocks()) {
      any_target_hot |= is_hot(b);
    }
  }
  return !any_src_hot     ? HotSplitKind::Cold
         : any_target_hot ? HotSplitKind::Hot
                          : HotSplitKind::HotCold;
}

// The size floor `score()` refused a candidate at.
enum class SizeFloor : uint8_t { Split, Remaining };

// Measures one candidate: its sizes, its hot-split kind and the code it moves
// out of the host. Returns nullopt for a candidate below a size floor, and then
// names that floor in `refused_at` when `refused_at` is not null.
std::optional<ScoredClosure> score(const Config& config,
                                   const MethodClosures& mcs,
                                   bool host_compiled,
                                   cfg::Block* switch_block,
                                   bool is_large_packed_switch,
                                   const std::vector<const Closure*>& closures,
                                   SizeFloor* refused_at) {
  auto refuse = [refused_at](SizeFloor floor) {
    if (refused_at != nullptr) {
      *refused_at = floor;
    }
    return std::nullopt;
  };
  // Every closure of a candidate is of one kind, so the first closure tells
  // whether this is a region.
  const bool is_region =
      !closures.empty() && closures.front()->region.has_value();
  ScoredClosure sc{
      .switch_block = switch_block,
      .closures = closures,
      .grouped_heads = collect_head_ids(closures),
      .reduced_components = {},
      .cfg_blocks = {},
      .args = {},
      .kind = is_region ? SplitKind::Region : SplitKind::Suffix,
  };
  for (const auto* c : closures) {
    insert_unordered_iterable(sc.reduced_components, c->reduced_components);
    insert_unordered_iterable(sc.cfg_blocks, c->cfg_blocks);
  }
  // Count what actually MOVES: the membership's own blocks. For a suffix,
  // which is a union of whole nodes, this equals
  // `code_size(reduced_components)`. A node's size is exact only for a union
  // of whole nodes.
  const size_t covered_code_size = code_units_of(sc.cfg_blocks);
  sc.covered_code_units = covered_code_size;
  sc.split_size = config.cost_split_method + covered_code_size;
  if (closures.size() > 1) {
    sc.split_size += config.cost_split_switch +
                     config.cost_split_switch_case * closures.size();
  }
  const auto kind = is_region
                        ? classify_region_hot_split_kind(*mcs.rcfg, closures)
                        : classify_hot_split_kind(closures);
  sc.hot_split_kind = kind;
  // A net gate applies to the suffixes of its kind on a compiled host, the
  // only host whose evicted cold code leaves compiled code.
  const bool gate =
      !is_region && host_compiled &&
      ((kind == HotSplitKind::HotCold && config.suffix_net_gate) ||
       (kind == HotSplitKind::Cold && config.suffix_net_gate_cold));
  const auto floors = floors_for(config, kind, is_region, gate);
  // A region's split floor applies to the code units it evicts, which
  // `size_eviction` sizes below, so that floor is checked there.
  if (!is_region && sc.split_size < floors.split) {
    return refuse(SizeFloor::Split);
  }
  always_assert(covered_code_size <= mcs.original_size);
  if (switch_block != nullptr) {
    sc.dispatch = partition_switch(switch_block, sc.grouped_heads);
  }
  // The host's switch loses the cases after the first only where emission
  // deletes their keys. A region switch group that retargets its edges to the
  // call block leaves the switch as it was.
  const bool deletes_keys =
      closures.size() > 1 && (!is_region || RegionPlan::host_switch_edit_for(
                                                closures, &*sc.dispatch) ==
                                                HostSwitchEdit::DeleteGrouped);
  const size_t remaining_size_reduction =
      deletes_keys ? config.cost_split_switch_case * (closures.size() - 1) : 0;

  UnorderedSet<int32_t> except_case_keys;
  get_except_preds(switch_block, closures, sc.reduced_components,
                   &except_case_keys);
  if (is_large_packed_switch) {
    sc.is_large_packed_switch = true;
    sc.destroys_large_packed_switch =
        is_large(config, switch_block, &except_case_keys) &&
        !is_packed(switch_block, &except_case_keys);
    if (except_case_keys.size() >= config.min_large_switch_size) {
      instruction_lowering::CaseKeysExtentBuilder ckeb;
      for (auto case_key : UnorderedIterable(except_case_keys)) {
        ckeb.insert(case_key);
      }
      sc.creates_large_sparse_switch = ckeb->sufficiently_sparse();
    }
  }

  const auto remaining_cfg_blocks =
      host_blocks_kept(mcs.method->get_code()->cfg(), sc);
  const size_t raw_remaining = code_units_of(remaining_cfg_blocks);
  // `always_assert`, not `redex_assert`: what stays reachable must be part of
  // the input method, which this function does not establish, so the check
  // must survive an opt build, like the one on `covered_code_size`
  // above. Without it, a violation would wrap the subtraction below into a
  // huge `evicted_size`, which the net saving would count as saved.
  always_assert_log(raw_remaining <= mcs.original_size,
                    "remaining %zu exceeds original %zu in %s", raw_remaining,
                    mcs.original_size, SHOW(mcs.method));
  sc.remaining_size = raw_remaining < remaining_size_reduction
                          ? 0
                          : raw_remaining - remaining_size_reduction;
  // The host's floor counts what the host keeps, including a block the split
  // copies that the host still reaches.
  if (sc.remaining_size < floors.remaining) {
    return refuse(SizeFloor::Remaining);
  }
  if (gate) {
    const auto legacy = floors_for(config, kind, is_region, /*gate=*/false);
    sc.below_legacy_floors =
        sc.split_size < legacy.split || sc.remaining_size < legacy.remaining;
  }
  // The net saving decides whether a region is split. It also decides for a
  // suffix on a compiled host where a net gate applies: every hot-cold suffix
  // under `suffix_net_gate`, and a cold tail that only the cold gate's lowered
  // floors admit. With region splitting on, every other hot-cold suffix is
  // evaluated for ranking only (`SelectionRank`). On an uncompiled host no
  // suffix split saves compiled code, so none is evaluated.
  if (is_region || sc.below_legacy_floors ||
      (host_compiled && kind == HotSplitKind::HotCold &&
       config.suffix_net_gate)) {
    sc.net_saving_use = NetSavingUse::Gate;
  } else if (host_compiled && kind == HotSplitKind::HotCold &&
             config.enable_region_splitting) {
    sc.net_saving_use = NetSavingUse::RankOnly;
  }
  // `size_eviction` sizes from `covered_code_units`, which is this size.
  always_assert(sc.covered_code_units == covered_code_size);
  size_eviction(remaining_cfg_blocks, &sc);
  if (is_region && sc.evicted_size < floors.split) {
    return refuse(SizeFloor::Split);
  }
  if (is_region && switch_block != nullptr) {
    // The split gets a return block for each member that leaves the switch
    // group (`RegionMembers::exit_sites`), and one more for the copied
    // switch's default edge when no member takes it, which returns
    // `return-void` or a dummy value.
    sc.fan_return_sites = RegionMembers(closures).exit_sites().size() +
                          (sc.dispatch->default_grouped ? 0 : 1);
  }
  return std::optional<ScoredClosure>(std::move(sc));
};

// Whether a suffix candidate's estimated growth of the method, (split + what
// remains) / original - 1, is within `max_overhead_ratio`. Regions are not held
// to this ratio: the net cost model evaluates them.
bool fits_overhead_ratio(const ScoredClosure& sc,
                         const MethodClosures& mcs,
                         float max_overhead_ratio) {
  always_assert(!sc.is_region());
  auto overhead_ratio = static_cast<double>(sc.split_size + sc.remaining_size) /
                            static_cast<double>(mcs.original_size) -
                        1.0;
  return overhead_ratio <= max_overhead_ratio;
}

UnorderedSet<const ReducedBlock*> get_critical_components(
    const std::vector<std::pair<int32_t, const Closure*>>& keyed,
    const Closure* fallthrough) {
  UnorderedMap<const ReducedBlock*, size_t> counts;
  auto add_to_counts = [&counts](const Closure* c) {
    for (const auto* component : UnorderedIterable(c->reduced_components)) {
      counts[component]++;
    }
  };
  for (auto [_, c] : keyed) {
    add_to_counts(c);
  }
  UnorderedSet<const ReducedBlock*> critical_components;
  for (auto [c, count] : UnorderedIterable(counts)) {
    if (count < keyed.size() &&
        (fallthrough->reduced_components.count(c) == 0u)) {
      critical_components.insert(c);
    }
  }
  return critical_components;
};

std::optional<ScoredClosure> select_prefix(
    const Config& config,
    const MethodClosures& mcs,
    bool host_compiled,
    float max_overhead_ratio,
    cfg::Block* switch_block,
    bool is_large_packed_switch,
    std::vector<const Closure*> aggregated) {
  while (aggregated.size() > 1) {
    auto opt_sc = score(config, mcs, host_compiled, switch_block,
                        is_large_packed_switch, aggregated,
                        /*refused_at=*/nullptr);
    if (opt_sc && fits_overhead_ratio(*opt_sc, mcs, max_overhead_ratio)) {
      return opt_sc;
    }
    aggregated.pop_back();
  }
  return std::nullopt;
}

std::vector<const Closure*> aggregate_half_packed(
    const Closure* fallthrough,
    const std::vector<std::pair<int32_t, const Closure*>>& keyed,
    size_t switched_size) {
  std::vector<const Closure*> aggregated{fallthrough};
  size_t i = 0;
  // Add up to half of all cases
  while (i < keyed.size() && aggregated.size() * 2 <= switched_size) {
    aggregated.push_back(keyed.at(i++).second);
  }
  return aggregated;
}

std::vector<const Closure*> aggregate_half_sparse(
    const Closure* fallthrough,
    const std::vector<std::pair<int32_t, const Closure*>>& keyed,
    size_t switched_size) {
  ClosureAggregator aggregator(get_critical_components(keyed, fallthrough));
  for (auto [_, c] : keyed) {
    aggregator.insert(c);
  }
  std::vector<const Closure*> aggregated{fallthrough};
  // Select the seed case, which will influence all following cases.
  // We start with the largest key, preferring aggregating a suffix.
  const auto* seed = keyed.front().second;
  aggregator.erase(seed);
  aggregated.push_back(seed);

  // Add up to half of all cases
  while (!aggregator.empty() && aggregated.size() * 2 <= switched_size) {
    const auto* c = aggregator.front();
    aggregator.erase(c);
    aggregated.push_back(c);
  }
  return aggregated;
}

// Find a set of switch cases that are worthwhile to split off
std::optional<ScoredClosure> aggregate(
    const Config& config,
    const MethodClosures& mcs,
    bool host_compiled,
    float max_overhead_ratio,
    cfg::Block* switch_block,
    bool is_large_packed_switch,
    const std::vector<const Closure*>& switched,
    const std::function<bool(const Closure*)>& predicate) {
  always_assert(!switched.empty());
  if (switched.size() == 1) {
    return std::nullopt;
  }
  std::vector<std::pair<int32_t, const Closure*>> keyed; // only considering
                                                         // min-case-key
                                                         // except fallthrough
  const Closure* fallthrough = nullptr; // may include case-keys
  for (const auto* c : switched) {
    auto expanded_preds = c->reduced_block->expand_preds(switch_block);
    always_assert(!expanded_preds.empty());
    // Any minimum will do: ties compare equal on `case_key()`, which is the
    // only thing read off the winner.
    const auto* min_edge =
        *unordered_min_element(expanded_preds, [](auto* e, auto* f) {
          return e->case_key() < f->case_key();
        });
    if (min_edge->case_key()) {
      if (predicate(c)) {
        keyed.emplace_back(*min_edge->case_key(), c);
      }
    } else {
      fallthrough = c;
    }
  }
  if (keyed.empty() || (fallthrough == nullptr)) {
    return std::nullopt;
  }
  // Sort to have smallest case keys last, to prefer aggregating a suffix
  // of the (sorted) case keys.
  std::sort(keyed.begin(), keyed.end(),
            [&](auto& p, auto& q) { return p.first > q.first; });
  if (is_large_packed_switch) {
    auto aggregate_half_packed_and_select_prefix = [&]() {
      auto aggregated =
          aggregate_half_packed(fallthrough, keyed, switched.size());
      return select_prefix(config, mcs, host_compiled, max_overhead_ratio,
                           switch_block, is_large_packed_switch,
                           std::move(aggregated));
    };

    // First, consider suffix. Note that smallest keys are already last.
    auto sc_opt = aggregate_half_packed_and_select_prefix();
    if (sc_opt) {
      return sc_opt;
    }

    // Second, consider prefix. For this, we reserve the order to put smallest
    // case keys first.
    std::reverse(keyed.begin(), keyed.end());
    sc_opt = aggregate_half_packed_and_select_prefix();
    if (sc_opt) {
      return sc_opt;
    }

    // Otherwise, fall back to aggregation of arbitrarily switch cases
    // Restore original order (smallest case keys last).
    std::reverse(keyed.begin(), keyed.end());
  }

  auto aggregated = aggregate_half_sparse(fallthrough, keyed, switched.size());
  return select_prefix(config, mcs, host_compiled, max_overhead_ratio,
                       switch_block, is_large_packed_switch,
                       std::move(aggregated));
};

// Select the suffix closures that meet the configured size thresholds, and
// score them.
std::vector<ScoredClosure> get_scored_closures(const Config& config,
                                               const MethodClosures& mcs,
                                               bool host_compiled,
                                               float max_overhead_ratio) {
  // For all possible closures, do some quick filtering, and score the
  // surviving ones
  std::vector<ScoredClosure> scored_closures;
  UnorderedMap<cfg::Block*, std::vector<const Closure*>>
      remaining_switch_case_closures;
  for (const auto& c : mcs.closures) {
    if (c.region.has_value()) {
      continue;
    }
    auto opt_sc =
        score(config, mcs, host_compiled, /* switch_block */ nullptr,
              /* is_large_packed_switch */ false, {&c}, /*refused_at=*/nullptr);
    if (opt_sc && fits_overhead_ratio(*opt_sc, mcs, max_overhead_ratio)) {
      scored_closures.push_back(std::move(*opt_sc));
    }
    for (auto* src : UnorderedIterable(c.srcs)) {
      if (src->branchingness() == opcode::BRANCH_SWITCH) {
        remaining_switch_case_closures[src].push_back(&c);
      }
    }
  }

  // Next, try to aggregate switch case closures. We prefer splitting off cases
  // that are all cold, or all hot. Only when we don't find such a set of switch
  // cases, then we'll take anything.
  static std::array<std::function<bool(const Closure*)>, 3> predicates = {
      [](const auto* c) { return !c->reduced_block->is_hot; },
      [](const auto* c) { return c->reduced_block->is_hot; },
      [](const auto*) { return true; }};
  // Visit switch blocks in id order. Each iteration can append to
  // `scored_closures`, and that vector's order survives into emission, so
  // iterating the map in hash order would let the addresses of the switch
  // blocks decide the order candidates are considered in.
  for (auto* switch_block : unordered_to_ordered_keys(
           remaining_switch_case_closures,
           [](cfg::Block* a, cfg::Block* b) { return a->id() < b->id(); })) {
    const auto& switched = remaining_switch_case_closures.at(switch_block);
    auto is_large_packed_switch =
        is_large(config, switch_block) && is_packed(switch_block);
    for (const auto& predicate : predicates) {
      auto opt_sc =
          aggregate(config, mcs, host_compiled, max_overhead_ratio,
                    switch_block, is_large_packed_switch, switched, predicate);
      if (opt_sc) {
        scored_closures.push_back(std::move(*opt_sc));
        break;
      }
    }
  }
  return scored_closures;
};

// The region candidates of `mcs`: every region closure on its own, and the
// switch groups of those that share a switch and a continuation. With
// `region_aggregation_different_rejoin`, the cases of a switch that return no
// value also form switch groups across their continuations. Each is scored
// once, against the size floors only. The overhead-ratio sweep that selects
// suffixes does not apply, because the net cost model evaluates regions. A
// region pays only by moving code out of a compiled host; on any other host
// its net is `-dex_added`. So on an uncompiled host no region is scored,
// typed or evaluated.
std::vector<ScoredClosure> score_region_candidates(const Config& config,
                                                   const MethodClosures& mcs,
                                                   bool host_compiled,
                                                   Stats& stats) {
  std::vector<ScoredClosure> scored_closures;
  for (const auto& c : mcs.closures) {
    if (!c.region.has_value()) {
      continue;
    }
    if (!host_compiled) {
      stats.record(
          SplitKind::Region,
          [&] { return std::vector<cfg::BlockId>{c.target->id()}; },
          std::nullopt, CandidateFate::Scoring_HostUncompiled,
          code_units_of(c.cfg_blocks), /* split */ nullptr,
          /* reason */ std::nullopt, c.region->members.blocks().size());
      continue;
    }
    SizeFloor refused_at{};
    auto opt_sc = score(config, mcs, host_compiled, /* switch_block */ nullptr,
                        /* is_large_packed_switch */ false, {&c}, &refused_at);
    if (opt_sc) {
      scored_closures.push_back(std::move(*opt_sc));
      continue;
    }
    stats.record(
        SplitKind::Region,
        [&] { return std::vector<cfg::BlockId>{c.target->id()}; }, std::nullopt,
        refused_at == SizeFloor::Split
            ? CandidateFate::Scoring_BelowSplitFloor
            : CandidateFate::Scoring_BelowRemainingFloor,
        code_units_of(c.cfg_blocks), /* split */ nullptr,
        /* reason */ std::nullopt, c.region->members.blocks().size());
  }
  if (!host_compiled) {
    return scored_closures;
  }

  // Switch group aggregation. Cold region closures that share a switch and a
  // continuation are each a candidate on their own, above. They ALSO form one
  // switch group candidate, whose split dispatches on a copy of the switch.
  // With `region_aggregation_different_rejoin`, the cases of a switch that
  // return no value also form one switch group across their continuations. At
  // selection the group competes with the single regions by net, and
  // whichever pays more takes the blocks they share. Only switches form
  // groups. The cold arms of an `if` share no switch predecessor and would
  // need a synthetic dispatcher, so they stay single regions.
  if (config.region_aggregation) {
    // Group region closures into switch groups (`RegionFan`) by (switch-pred
    // id, continuation id, result register, if any). With this key, regions
    // with and without a result never mix: their splits return different
    // types. The cases of a group with a result all return the same register,
    // which is the split's one return value. std::map and id keys keep the
    // grouping deterministic.
    struct RegionFan {
      cfg::Block* switch_pred{nullptr};
      std::vector<const Closure*> closures;
    };
    std::map<std::tuple<size_t, size_t, std::optional<reg_t>>, RegionFan>
        region_fans;
    // With `region_aggregation_different_rejoin`, the cases of a switch that
    // return no value also form one group by switch predecessor alone, whose
    // cases may continue at different blocks, with a call block each. These
    // groups come in addition to the continuation-keyed ones, which still
    // compete: cases that share a continuation need not be a prefix of the
    // switch's cases.
    std::map<size_t, RegionFan> rejoins_apart_fans;
    for (const auto& c : mcs.closures) {
      if (!c.region.has_value()) {
        continue;
      }
      if (c.region->is_multi_exit()) {
        continue; // a multi-exit region never joins a switch group
      }
      bool has_live_out = !c.region->live_outs.empty();
      // A switch group is keyed on ONE result register and returns it as its
      // one return value, so it takes only regions with at most one result. A
      // region with several results stays a single region; it is not reduced
      // to `live_outs[0]`.
      if (c.region->live_outs.size() > 1) {
        continue;
      }
      auto* switch_pred = region_switch_pred(c.srcs);
      if (switch_pred == nullptr) {
        continue; // no switch pred (an `if` arm): stays a single region
      }
      auto live_out =
          has_live_out ? std::optional(c.region->live_outs[0]) : std::nullopt;
      auto& fan = region_fans[{switch_pred->id(),
                               c.region->rejoin_block()->id(), live_out}];
      fan.switch_pred = switch_pred;
      fan.closures.push_back(&c);
      // A case that returns a value is never grouped across continuations:
      // the cases of a group return through one register, joined at one
      // continuation.
      if (config.region_aggregation_different_rejoin && !has_live_out) {
        auto& apart = rejoins_apart_fans[switch_pred->id()];
        apart.switch_pred = switch_pred;
        // A case can give several regions that return no value, one per
        // continuation (`RegionStrategy`), and they nest. The group takes each
        // case once, by its farthest region, the one with the most blocks.
        auto same_case = std::find_if(
            apart.closures.begin(), apart.closures.end(),
            [&c](const Closure* other) { return other->target == c.target; });
        if (same_case == apart.closures.end()) {
          apart.closures.push_back(&c);
        } else if (c.region->members.blocks().size() >
                   (*same_case)->region->members.blocks().size()) {
          *same_case = &c;
        }
      }
    }
    // Scores `fan`, a switch group, as a candidate of its own, beside its
    // members': the longest prefix of its id-sorted cases, at least two, that
    // scoring admits as a switch group (as in `select_prefix`). A group of
    // `rejoins_apart_fans` scores only prefixes whose cases continue at
    // different blocks: a prefix whose cases share one continuation is a
    // continuation-keyed group, scored as one.
    const auto score_fan = [&](RegionFan& fan, bool rejoins_apart) {
      if (fan.closures.size() < 2) {
        return;
      }
      std::sort(fan.closures.begin(), fan.closures.end(),
                [](const Closure* a, const Closure* b) {
                  return a->target->id() < b->target->id();
                });
      // A group keyed by switch predecessor alone can hold a case `a` that
      // falls through into another grouped case `b`, so that `a`'s
      // continuation is `b`'s head. The split runs `a` on into `b`, and `a`'s
      // call block jumps to where `b` continues (`fan_continuations`).
      std::vector<const Closure*> agg(fan.closures);
      const auto continue_apart = [](const std::vector<const Closure*>& cs) {
        return std::any_of(cs.begin(), cs.end(), [&](const Closure* c) {
          return c->region->rejoin_block() !=
                 cs.front()->region->rejoin_block();
        });
      };
      while (agg.size() >= 2 && (!rejoins_apart || continue_apart(agg))) {
        auto opt_sc = score(config, mcs, host_compiled, fan.switch_pred,
                            /* is_large_packed_switch */ false, agg,
                            /*refused_at=*/nullptr);
        if (opt_sc) {
          // A switch group is a candidate of its own, beside its members'.
          stats.region_fates.candidates++;
          scored_closures.push_back(std::move(*opt_sc));
          break;
        }
        agg.pop_back();
      }
    };
    for (auto& [key, fan] : region_fans) {
      score_fan(fan, /*rejoins_apart=*/false);
    }
    for (auto& [key, fan] : rejoins_apart_fans) {
      score_fan(fan, /*rejoins_apart=*/true);
    }
  }
  return scored_closures;
}

// The return blocks the split of the region `closure` gets: one for each
// member that leaves the region, shared by that member's exit edges
// (`RegionMembers::exit_sites`). Later passes may fold some of them or copy one
// into a block that jumps to it; the count does not predict them.
size_t count_region_return_sites(const Closure& closure) {
  return closure.region->members.exit_sites().size();
}

// For a multi-exit region, the exit index that each of its split's return
// blocks returns, in `exit_sites` order: the index of the block's continuation
// among the region's exits. Empty for any other region.
std::vector<size_t> region_return_selectors(const Closure& closure) {
  const auto* multi = std::get_if<MultiExit>(&closure.region->exits);
  if (multi == nullptr) {
    return {};
  }
  UnorderedMap<cfg::BlockId, size_t> index;
  for (size_t i = 0; i < multi->targets.size(); i++) {
    index.emplace(multi->targets[i]->id(), i);
  }
  std::vector<size_t> selectors;
  for (const auto& site : closure.region->members.exit_sites()) {
    selectors.push_back(index.at(site.front()->target()->id()));
  }
  return selectors;
}

// What `split_net_saving` needs to know about `sc`, once `evaluate_candidate`
// has resolved its arguments and built a region's plan.
//
// A split takes its blocks out of the host except those the host still
// reaches, which it duplicates (`score()`): emission redirects only the edges
// into the heads and copies every block, so a block the host can still enter
// exists in both methods. Hot code taken out earns nothing: the saving is in
// compiled cold code, and a net-gated split is never hot, so it is not compiled
// and the hot code it takes runs interpreted.
NetSavingInput net_saving_input(const ScoredClosure& sc,
                                const DexMethod* method,
                                const LivenessFixpointIterator& liveness) {
  // The launchpad passes the typed arguments; the split recreates each
  // constant argument at its entry.
  size_t passed_args = 0;
  size_t passed_arg_registers = 0;
  size_t recreated_defs = 0;
  for (const auto& a : sc.args) {
    if (a.type != nullptr) {
      passed_args++;
      passed_arg_registers += type::is_wide_type(a.type) ? 2 : 1;
    } else {
      recreated_defs += dex_code_units(a.def);
    }
  }
  std::optional<NetSavingInput::Dispatch> dispatch;
  if (sc.dispatch) {
    // In the split, the copied switch leads only to the members.
    std::vector<cfg::Block*> heads;
    heads.reserve(sc.closures.size());
    for (const auto* c : sc.closures) {
      heads.push_back(c->target);
    }
    const auto selector = sc.switch_block->get_last_insn()->insn->src(0);
    // In the host, the edited switch keeps its edges into blocks the split
    // does not take. Each other edge is deleted or sent to the call block, and
    // the call block reads the selector if it passes it to the split.
    const auto edit = sc.is_region() ? sc.region_plan->host_switch_edit()
                                     : HostSwitchEdit::DeleteGrouped;
    std::vector<cfg::Block*> targets;
    std::vector<cfg::Block*> kept_targets;
    bool to_launchpad = false;
    for (const auto* e : sc.switch_block->succs()) {
      if (e->type() == cfg::EDGE_THROW) {
        continue;
      }
      targets.push_back(e->target());
      switch (host_switch_edge_edit(
          edit, sc.grouped_heads.contains(e->target()->id()),
          e->type() == cfg::EDGE_GOTO)) {
      case SwitchEdgeEdit::Keep:
        kept_targets.push_back(e->target());
        break;
      case SwitchEdgeEdit::ToLaunchpad:
        to_launchpad = true;
        break;
      case SwitchEdgeEdit::Delete:
        break;
      }
    }
    const bool passes_selector =
        std::any_of(sc.args.begin(), sc.args.end(), [&](const auto& a) {
          return a.reg == selector && a.type != nullptr;
        });
    const auto live_at_any = [&liveness,
                              selector](const std::vector<cfg::Block*>& bs) {
      return std::any_of(bs.begin(), bs.end(), [&](cfg::Block* b) {
        return liveness.get_live_in_vars_at(b).contains(selector);
      });
    };
    const bool live_before = live_at_any(targets);
    const bool live_after =
        (to_launchpad && passes_selector) || live_at_any(kept_targets);
    // `selector_live_in_split` asks the host's liveness at the heads. That is
    // exact for a suffix, whose split takes everything its heads reach. For a
    // region switch group it also counts a read of the selector after the
    // region's exits, in code the host runs after the split returns. Such a
    // read makes the model cost the copied switch in its full form.
    dispatch.emplace(
        NetSavingInput::Dispatch{.partition = *sc.dispatch,
                                 .selector_live_in_split = live_at_any(heads),
                                 .selector_live_in_host_before = live_before,
                                 .selector_live_in_host_after = live_after});
  }
  const auto split =
      sc.is_region()
          ? decltype(NetSavingInput::split){NetSavingInput::Region{
                .plan = *sc.region_plan,
                .selectors = sc.switch_block != nullptr
                                 ? std::vector<size_t>{}
                                 : region_return_selectors(
                                       sc.representative_region_closure())}}
          : decltype(NetSavingInput::split){NetSavingInput::Suffix{
                .returns_value =
                    !type::is_void(method->get_proto()->get_rtype())}};
  size_t return_sites = 0;
  if (sc.is_region()) {
    always_assert(sc.switch_block != nullptr || sc.closures.size() == 1);
    return_sites =
        sc.switch_block != nullptr
            ? sc.fan_return_sites
            : count_region_return_sites(sc.representative_region_closure());
    always_assert(return_sites > 0);
  }
  return NetSavingInput{
      .split = split,
      .dispatch = dispatch,
      // A Hot split is compiled, so its hot code counts like the rest of what
      // it evicts.
      .evicted = sc.hot_split_kind == HotSplitKind::Hot
                     ? sc.evicted_size
                     : sc.evicted_size - sc.evicted_hot_size,
      .duplicated = sc.duplicated_dex_code_units,
      .return_sites = return_sites,
      .passed_args = passed_args,
      .passed_arg_registers = passed_arg_registers,
      .recreated_defs = recreated_defs,
      .compiled_copies = sc.compiled_copies,
      .copies_after = sc.copies_after,
      .split_compiled = sc.hot_split_kind == HotSplitKind::Hot,
  };
}

// The registers that hold the value the call block stores into `reg`, at the
// entry of each block outside the region that the value reaches. This traces
// the host as it is after the split, where the region's member blocks become
// the call block, so it does not depend on what produced the value: a value the
// region copied from a parameter is traced like one it computed. The call block
// writes `reg` and leaves every other register as it found it. A move copies
// the value into another register, and any other write of a register ends it
// there, as in `reaching_defs::MoveAwareFixpointIterator`. An exception edge
// carries every register that holds the value anywhere in its block.
UnorderedMap<cfg::Block*, UnorderedSet<reg_t>> registers_holding_write_back(
    const UnorderedSet<cfg::Block*>& members, reg_t reg) {
  UnorderedMap<cfg::Block*, UnorderedSet<reg_t>> at_entry;
  // The registers that hold the value where control enters the call block.
  UnorderedSet<reg_t> into_call;
  bool call_changed = true;
  std::vector<cfg::Block*> todo;
  auto flow = [&](cfg::Block* target, const UnorderedSet<reg_t>& regs) {
    if (members.contains(target)) {
      for (auto r : UnorderedIterable(regs)) {
        call_changed |= into_call.insert(r).second;
      }
      return;
    }
    auto [it, added] = at_entry.try_emplace(target);
    bool changed = added;
    for (auto r : UnorderedIterable(regs)) {
      changed |= it->second.insert(r).second;
    }
    if (changed) {
      todo.push_back(target);
    }
  };
  while (call_changed || !todo.empty()) {
    if (call_changed) {
      call_changed = false;
      auto out = into_call;
      out.insert(reg);
      for (auto* b : UnorderedIterable(members)) {
        for (auto* e : b->succs()) {
          if (!members.contains(e->target())) {
            flow(e->target(), out);
          }
        }
      }
      continue;
    }
    auto* b = todo.back();
    todo.pop_back();
    auto regs = at_entry.at(b);
    auto anywhere = regs;
    for (const auto& mie : InstructionIterable(b)) {
      const auto* insn = mie.insn;
      if (!insn->has_dest()) {
        continue;
      }
      if (opcode::is_a_move(insn->opcode()) && regs.contains(insn->src(0))) {
        regs.insert(insn->dest());
        anywhere.insert(insn->dest());
      } else {
        regs.erase(insn->dest());
      }
    }
    for (auto* e : b->succs()) {
      flow(e->target(), e->type() == cfg::EDGE_THROW ? anywhere : regs);
    }
  }
  return at_entry;
}

// Whether `insn` is in the candidate whose cfg blocks are `blocks`. Block
// membership is exact; a reduced node answers it only for a union of whole
// nodes.
bool in_blocks(const UnorderedMap<IRInstruction*, cfg::Block*>& insn_blocks,
               const UnorderedSet<cfg::Block*>& blocks,
               IRInstruction* insn) {
  auto it = insn_blocks.find(insn);
  return it != insn_blocks.end() && blocks.contains(it->second);
}

// Whether object register `reg` may hold, at `anchor`, a value whose
// constructor has not run: a `new-instance` result before its `<init>`, or a
// value the analysis cannot classify (TOP). Such a value must never cross a
// split boundary, as an argument or as a returned result, because the split
// method cannot reconstruct the uninitialized state. Both the argument check
// and the result check use this.
bool is_unsafe_uninitialized_object(
    const UninitializedObjectEnvironments& uninitialized_objects,
    IRInstruction* anchor,
    reg_t reg) {
  auto opt_uninitialized =
      uninitialized_objects.at(anchor).get(reg).get_constant();
  return !opt_uninitialized || *opt_uninitialized;
}

// A parameter of the split that a returned result comes back to on the next
// iteration of a host loop: the call block stores the result into its host
// register, the loop carries that value back to the region's head, and the
// call block passes it to this parameter (see `PassedDefs::write_back`).
struct Reentry {
  // The parameter's declared type.
  const DexType* parameter;
  // What reaches the parameter's register at the region's entry in the
  // original method (`OutlinerTypeAnalysis::supply_at`). The value the call
  // block stores takes the place of the region's own values in it, which it
  // holds anyway.
  art::Value beside;
};

// The types the call block may give an integral result when it stores it
// into its host register, the one a `move-result` writes first; empty to
// refuse the result.
//
// That store must not make any register wider, in ART's types, than it is in
// the original method. Every region of a method is typed against the original
// method (`OutlinerTypeAnalysis::supply_at`), so a region further down may
// declare a parameter with the type the register has at its entry. A wider
// value in that register would not fit that parameter.
//
// The store replaces the region's own definitions of the register with one
// value of the stored type. Wherever that value reaches outside the region,
// whether the region computed it or copied it from a parameter, the register
// must stay within its original type. Where only constants reach, ART types
// the register by their range instead, so there the bound is what the
// continuation's uses need.
//
// A `move-result` stores `supply`, the join of the types the value can have,
// when that widens no register. Otherwise a constant the region writes may
// still be stored as another type that holds it. For example, where the
// constant 65 merges downstream with a `char`, storing it as `char` leaves
// that register a `char`; the narrowest such type comes first. An `aget` from
// an `int[]` stores `int`, so that array may carry the result only when `int`
// is among the types. When there is none, the result is refused: for example,
// a constant in [128, 32767] that merges with a `short` on one path and with
// a `char` on another.
//
// Inside a hot loop the stored value also reaches the region's own entry on
// the next iteration. There the call block passes it to the split's
// parameter, merged with whatever else the host brings to the entry, in an
// order ART chooses, so the parameter must hold that merge
// (`art::accepts_argument`). A parameter that is not integral holds no
// stored type, as when a zero the region writes also reaches a reference
// parameter.
// Keeps L23: each type returned holds every value the split stores into `reg`.
std::vector<const DexType*> integral_write_back_type(
    OutlinerTypeAnalysis& ota,
    // The blocks that move into the split: the region's, or every case's.
    const UnorderedSet<cfg::Block*>& members,
    // The register the call block stores the result into.
    reg_t reg,
    // The region's producers whose values the result register may hold.
    const UnorderedSet<const IRInstruction*>& in_region,
    const DexType* supply,
    const DexType* supply_extra,
    const std::optional<IntegralType>& supply_extra_value,
    // The register's value at the continuation in the original method, where
    // the call block stores it; nullopt when it is not integral.
    const std::optional<IntegralType>& at_rejoin,
    const art::Demand& demand,
    // The split's parameters the call block's store comes back to.
    const std::vector<Reentry>& reentries) {
  // What the split returns: the region's own values, and the parameter's.
  std::optional<IntegralType> value;
  if (!in_region.empty()) {
    value = ota.value_of_producers(in_region).integral();
    if (!value) {
      return {};
    }
  }
  if (supply_extra != nullptr) {
    // A passed-in value the split returns: a parameter's declared type, or a
    // rematerialized constant itself.
    if (!supply_extra_value) {
      return {};
    }
    value = IntegralType::join(value, *supply_extra_value);
  }
  if (!value) {
    return {};
  }
  // For each block outside the region, and each register that the stored value
  // reaches at that block's entry: the register's original type there, and the
  // type of its other definitions.
  struct Reached {
    IntegralType original;
    std::optional<IntegralType> others;
  };
  std::vector<Reached> reached;
  // The register itself at the continuation, which the call block stores into,
  // as `supply_at` types it there.
  if (!at_rejoin) {
    return {};
  }
  reached.push_back(Reached{*at_rejoin, std::nullopt});
  const auto holding = registers_holding_write_back(members, reg);
  for (auto* b : (*unordered_any(members))->cfg().blocks()) {
    if (members.contains(b)) {
      continue;
    }
    auto it = b->get_first_insn();
    if (it == b->end()) {
      continue;
    }
    const auto& env = ota.reaching_defs_at(it->insn);
    if (env.is_bottom() || env.is_top()) {
      continue;
    }
    const auto holding_it = holding.find(b);
    for (const auto& [r, defs] : env.bindings()) {
      if (defs.is_bottom() || defs.is_top() || holding_it == holding.end() ||
          !holding_it->second.contains(r)) {
        continue;
      }
      // The other definitions may include a value passed into the region that
      // the stored value replaces. That value fits the split's parameter, which
      // the stored type holds, so it adds nothing to the join below.
      UnorderedSet<const IRInstruction*> all;
      UnorderedSet<const IRInstruction*> others;
      for (const auto* def : defs.elements()) {
        all.insert(def);
        if (!in_region.contains(def)) {
          others.insert(def);
        }
      }
      auto original = ota.value_of_producers(all).integral();
      if (!original) {
        // Not an integral register here: nothing reads it as one.
        continue;
      }
      Reached here{*original, std::nullopt};
      if (!others.empty()) {
        here.others = ota.value_of_producers(others).integral();
        if (!here.others) {
          return {};
        }
      }
      reached.push_back(here);
    }
  }
  auto preserves = [&](const DexType* t) {
    const auto written = IntegralType::of(t);
    if (!value->leq(written)) {
      return false;
    }
    // A use whose needed type is unknown accepts nothing: it may not accept the
    // type `written`.
    if (!demand.accepts(written)) {
      return false;
    }
    for (const auto& r : reentries) {
      auto passed = r.beside;
      passed.join_with(art::Value::of_type(t));
      if (!art::accepts_argument(r.parameter, passed)) {
        return false;
      }
    }
    return std::all_of(reached.begin(), reached.end(), [&](const Reached& r) {
      auto after = IntegralType::join(r.others, written);
      // Where only constants reached, ART typed the register by their values,
      // so the continuation's uses are the only bound. A use whose needed type
      // is unknown accepts nothing, so such a register then refuses every type.
      return r.original.is_constant() ? demand.accepts(after)
                                      : after.leq(r.original);
    });
  };
  std::vector<const DexType*> admitted;
  if (preserves(supply)) {
    admitted.push_back(supply);
  }
  for (const auto* t : {type::_boolean(), type::_byte(), type::_short(),
                        type::_char(), type::_int()}) {
    if (t != supply && preserves(t)) {
      admitted.push_back(t);
    }
  }
  return admitted;
}

// Whether the call block can write a value of type `t` into `reg`: whether
// the live range of that write in the host keeps one register class, and, for
// a wide value, keeps its pair together.
//
// Register allocation gives one class to each live range: a definition, the
// uses it reaches, the other definitions that reach those uses, and so on. The
// write's live range is found in the host as it is after the split. The
// region's member blocks become the call block, which reads the split's
// arguments and then writes each register the split returns. So a path into a
// member block ends at the call block, which reads `reg` if the split takes
// it, and a path out of one starts at the call block's write. Every other block
// stays in the host, including the host blocks of a loop the region sits
// inside. A host definition whose value dies, or is overwritten, before
// reaching a use the write reaches belongs to another live range: an object
// written to a register that the region then fills with an int, say, does not
// constrain the write.
//
// The write is refused when its live range holds:
// - a definition or use of another class, such as an object written on a path
//   that bypasses the region and meets the write at a use, or an
//   `iput-object` that reads the int the region writes. ZERO (`const 0`)
//   suits an int or an object but not a wide pair, and UNKNOWN (`if-eqz`
//   accepts an int or a reference) suits any class;
// - a use by an `invoke-custom` or `invoke-polymorphic`, whose argument class
//   comes from its call site's signature, not from the method proto that
//   `src_reg_type` reads;
// - `reg` as the high half of a wide pair at `reg - 1`;
// - for a wide value, a use that reads `reg` alone, a separate read of its high
//   half `reg + 1`, or a write of `reg + 1` between a definition and a use of
//   the pair.
bool reg_class_sound(cfg::ControlFlowGraph& cfg,
                     const UnorderedSet<cfg::Block*>& members,
                     const std::vector<ClosureArgument>& args,
                     const DexType* t,
                     reg_t reg) {
  using regalloc::RegisterType;
  auto class_of = [](const DexType* type) {
    return type::is_object(type)      ? RegisterType::OBJECT
           : type::is_wide_type(type) ? RegisterType::WIDE
                                      : RegisterType::NORMAL;
  };
  const auto region_rt = class_of(t);
  const bool is_wide = region_rt == RegisterType::WIDE;
  // Whether a definition or use of class `rt` can share the live range with
  // the write: the two classes meet above CONFLICT in the allocator's lattice.
  auto compatible = [region_rt](RegisterType rt) {
    auto meet = regalloc::RegisterTypeDomain(rt);
    meet.meet_with(regalloc::RegisterTypeDomain(region_rt));
    return !meet.is_bottom();
  };
  // The class the call block reads `reg` with, when the split takes it.
  std::optional<RegisterType> launchpad_read;
  for (const auto& a : args) {
    if (a.reg == reg && a.type != nullptr) {
      launchpad_read = class_of(a.type);
    }
  }
  // The host's instructions, block by block.
  UnorderedMap<cfg::Block*, std::vector<IRInstruction*>> insns_of;
  UnorderedMap<const IRInstruction*, std::pair<cfg::Block*, size_t>> position;
  for (cfg::Block* b : cfg.blocks()) {
    if (members.contains(b)) {
      continue;
    }
    auto& insns = insns_of[b];
    for (const auto& mie : InstructionIterable(b)) {
      position.emplace(mie.insn, std::make_pair(b, insns.size()));
      insns.push_back(mie.insn);
    }
  }
  auto defines = [reg](const IRInstruction* insn) {
    return insn->has_dest() && insn->dest() == reg;
  };
  auto defines_as_high_half = [reg](const IRInstruction* insn) {
    return insn->has_dest() && insn->dest_is_wide() && insn->dest() + 1 == reg;
  };
  auto defines_high_half = [reg, is_wide](const IRInstruction* insn) {
    return is_wide && insn->has_dest() && insn->dest() == reg + 1;
  };

  // Exception edges need no special case. No throw edge joins a member to a
  // block outside the region, so the call block has none either: an exception
  // from the split leaves the method without reaching a handler of the host.
  // No instruction both throws and writes a register: in a `try`, an
  // instruction that may throw ends its block, and its result is written by
  // the `move-result*` that starts the next block. So a throw edge carries the
  // registers as they are at the end of its block, and the walks below follow
  // it like any other edge: the handler of a throwing definition sees the
  // value from before it.
  auto crosses_boundary = [&members](const cfg::Edge* e) {
    return e->type() == cfg::EDGE_THROW &&
           members.contains(e->src()) != members.contains(e->target());
  };
  always_assert_log(unordered_none_of(members,
                                      [&](cfg::Block* b) {
                                        return std::any_of(b->succs().begin(),
                                                           b->succs().end(),
                                                           crosses_boundary) ||
                                               std::any_of(b->preds().begin(),
                                                           b->preds().end(),
                                                           crosses_boundary);
                                      }),
                    "a throw edge crosses the boundary of a region");

  // The live range's definitions still to walk forward from, and its uses
  // still to walk back from. nullptr stands for the call block.
  std::vector<const IRInstruction*> defs_todo{nullptr};
  UnorderedSet<const IRInstruction*> defs_seen{nullptr};
  std::vector<const IRInstruction*> uses_todo;
  UnorderedSet<const IRInstruction*> uses_seen;
  bool launchpad_use_seen = false;
  // Records the use `insn`; false when the use conflicts with the write.
  auto add_use = [&](const IRInstruction* insn) {
    if (insn == nullptr) {
      if (!launchpad_use_seen) {
        launchpad_use_seen = true;
        uses_todo.push_back(nullptr);
      }
      return compatible(*launchpad_read);
    }
    if (!uses_seen.insert(insn).second) {
      return true;
    }
    uses_todo.push_back(insn);
    for (size_t i = 0; i < insn->srcs_size(); i++) {
      if (insn->src(i) == reg &&
          (insn->src_is_wide(i) != is_wide ||
           insn->opcode() == OPCODE_INVOKE_CUSTOM ||
           insn->opcode() == OPCODE_INVOKE_POLYMORPHIC ||
           !compatible(regalloc::src_reg_type(insn, i)))) {
        return false;
      }
    }
    return true;
  };
  // Records the definition `insn`; false when it conflicts with the write.
  auto add_def = [&](const IRInstruction* insn) {
    if (defs_seen.insert(insn).second) {
      defs_todo.push_back(insn);
    }
    return compatible(regalloc::dest_reg_type(insn));
  };

  // Walks forward from the definition `def` to the uses its value reaches.
  // `broken` tells that the path wrote `reg + 1` after the definition.
  auto walk_forward = [&](const IRInstruction* def) {
    struct Step {
      cfg::Block* block;
      size_t index;
      bool broken;
    };
    std::vector<Step> todo;
    if (def == nullptr) {
      for (auto* b : UnorderedIterable(members)) {
        for (const auto* e : b->succs()) {
          if (!members.contains(e->target())) {
            todo.push_back({e->target(), 0, false});
          }
        }
      }
    } else {
      const auto& [b, i] = position.at(def);
      todo.push_back({b, i + 1, false});
    }
    // The blocks entered so far, without and with `broken`.
    UnorderedSet<cfg::Block*> entered;
    UnorderedSet<cfg::Block*> entered_broken;
    while (!todo.empty()) {
      auto [b, i, broken] = todo.back();
      todo.pop_back();
      const auto& insns = insns_of.at(b);
      bool killed = false;
      for (; i < insns.size() && !killed; i++) {
        auto* insn = insns[i];
        for (size_t k = 0; k < insn->srcs_size(); k++) {
          const auto src = insn->src(k);
          if (src == reg) {
            if ((broken && insn->src_is_wide(k)) || !add_use(insn)) {
              return false;
            }
          } else if ((insn->src_is_wide(k) && src + 1 == reg) ||
                     (is_wide && !broken && src == reg + 1)) {
            return false; // reads a half of a pair apart from the pair
          }
        }
        if (defines(insn) || defines_as_high_half(insn)) {
          killed = true;
        } else if (defines_high_half(insn)) {
          broken = true;
        }
      }
      if (killed) {
        continue;
      }
      for (const auto* e : b->succs()) {
        auto* next = e->target();
        if (members.contains(next)) {
          if (launchpad_read && !add_use(nullptr)) {
            return false;
          }
        } else if ((broken ? entered_broken : entered).insert(next).second) {
          todo.push_back({next, 0, broken});
        }
      }
    }
    return true;
  };

  // Walks back from the use `use` to the definitions that reach it.
  auto walk_back = [&](const IRInstruction* use) {
    std::vector<std::pair<cfg::Block*, size_t>> todo;
    if (use == nullptr) {
      for (auto* b : UnorderedIterable(members)) {
        for (const auto* e : b->preds()) {
          if (!members.contains(e->src())) {
            todo.emplace_back(e->src(), insns_of.at(e->src()).size());
          }
        }
      }
    } else {
      const auto& [b, i] = position.at(use);
      todo.emplace_back(b, i);
    }
    UnorderedSet<cfg::Block*> entered;
    while (!todo.empty()) {
      auto [b, i] = todo.back();
      todo.pop_back();
      const auto& insns = insns_of.at(b);
      bool reached = false;
      while (i > 0 && !reached) {
        auto* insn = insns[--i];
        if (defines(insn)) {
          if (!add_def(insn)) {
            return false;
          }
          reached = true;
        } else if (defines_as_high_half(insn) || defines_high_half(insn)) {
          return false; // the use reads a half of another pair
        }
      }
      if (reached) {
        continue;
      }
      for (const auto* e : b->preds()) {
        auto* prev = e->src();
        // A path from a member block starts at the call block's write, which
        // is in the live range already.
        if (!members.contains(prev) && entered.insert(prev).second) {
          todo.emplace_back(prev, insns_of.at(prev).size());
        }
      }
    }
    return true;
  };

  while (!defs_todo.empty() || !uses_todo.empty()) {
    if (!defs_todo.empty()) {
      const auto* def = defs_todo.back();
      defs_todo.pop_back();
      if (!walk_forward(def)) {
        return false;
      }
    } else {
      const auto* use = uses_todo.back();
      uses_todo.pop_back();
      if (!walk_back(use)) {
        return false;
      }
    }
  }
  return true;
}

// What a region's result register may hold when control reaches the
// continuation: every value that can reach the host in it.
//
// The split returns the value its region leaves in the register. Either one of
// the region's own instructions wrote that value, or the split was PASSED it
// in: a path to the continuation did not write the register, or copied a
// parameter into it. Inside the split, a passed-in value has the declared
// PARAMETER type. A constant argument, which the split rematerializes, has the
// constant's own type instead. A return type taken from the writers alone can
// therefore be too narrow for the value `return` presents.
struct LiveOutSupply {
  // The region's instructions that last wrote the register on some path to
  // the continuation.
  UnorderedSet<const IRInstruction*> writers;
  // The region's instructions that produce what the register may hold there,
  // looking through moves and move-results: the region's own values that the
  // split may return.
  UnorderedSet<const IRInstruction*> producers;
  // The join of the types of the passed-in values (the "extra" values beside
  // the writers'), or nullptr when none can be in the register.
  const DexType* extra{nullptr};
  // Their ART type, when every one of them is integral.
  std::optional<IntegralType> extra_value;
};

// What each result register in `lo_regs` may hold when control reaches the
// continuation of `cases`: one region closure, or the cases of a switch group,
// which share their continuation and their result registers. The split
// returns from every case, so what it may return is what any case may leave,
// joined the way the arms of one branched region join. It takes one
// reaching-definitions pass over each case. When that cannot be established
// for some result, or a result may hold the value of an `unreachable`, returns
// nullopt and sets `*why`; the caller must then DROP the candidate.
std::optional<UnorderedMap<reg_t, LiveOutSupply>> region_live_out_supply(
    OutlinerTypeAnalysis& ota,
    const std::vector<const Closure*>& cases,
    const std::vector<ClosureArgument>& args,
    const std::vector<reg_t>& lo_regs,
    CandidateFate* why) {
  UnorderedSet<reg_t> regs(lo_regs.begin(), lo_regs.end());
  for (const auto& a : args) {
    regs.insert(a.reg);
  }
  auto* rejoin = cases.front()->region->rejoin_block();
  UnorderedMap<reg_t, LiveOutSupply> supplies;
  // The passed-in values the split may return in a result register, over
  // every case: their types, and the join of their ART types when every one
  // of them is integral.
  struct HandedIn {
    UnorderedSet<const DexType*> types;
    std::optional<IntegralType> value;
    bool all_integral{true};
  };
  UnorderedMap<reg_t, HandedIn> handed_in_of;
  for (const auto* c : cases) {
    always_assert(c->region->rejoin_block() == rejoin);
    auto rrd =
        RegionReachingDefs::make(c->region->members.blocks(), c->target, regs);
    if (!rrd) {
      *why = CandidateFate::Evaluation_LiveOutUntypable;
      return std::nullopt;
    }
    for (auto lo_reg : lo_regs) {
      auto& supply = supplies[lo_reg];
      auto& [types, value, all_integral] = handed_in_of[lo_reg];
      auto defs = rrd->defs_at(rejoin, lo_reg);
      // Only a `throw` may use the value of an `unreachable`
      // (`UnreachableLoweringPass` asserts it), so the split may not return
      // it.
      if (unordered_any_of(defs.producers, [](const IRInstruction* insn) {
            return opcode::is_unreachable(insn->opcode());
          })) {
        *why = CandidateFate::Evaluation_LiveOutUnreachable;
        return std::nullopt;
      }
      insert_unordered_iterable(supply.writers, defs.writers);
      insert_unordered_iterable(supply.producers, defs.producers);
      for (const auto& a : args) {
        if (!defs.handed_in.contains(a.reg)) {
          continue;
        }
        const DexType* t = a.type;
        std::optional<IntegralType> v;
        if (t == nullptr) {
          // A constant argument is rematerialized inside the split rather than
          // passed, so the value it gives the result is the constant itself.
          always_assert(a.def != nullptr);
          // A literal const is width- and type-polymorphic (`const v, 0` is
          // int, float or null depending on its uses), so it is typed by its
          // uses; a reference const (`const-string`, `const-class`) by its
          // opcode.
          t = art::declare_result(
              ota.value_of_assignments({a.def}, /* incoming */ std::nullopt));
          if (t == nullptr) {
            *why = CandidateFate::Evaluation_LiveOutUntypable;
            return std::nullopt;
          }
          if (a.def->opcode() == OPCODE_CONST && type::is_integral(t)) {
            v = IntegralType::constant(a.def->get_literal());
          }
        } else if (type::is_integral(t)) {
          v = IntegralType::of(t);
        }
        types.insert(t);
        if (v) {
          value = IntegralType::join(value, *v);
        } else {
          all_integral = false;
        }
      }
    }
  }
  for (auto lo_reg : lo_regs) {
    auto& supply = supplies[lo_reg];
    const auto& [types, value, all_integral] = handed_in_of[lo_reg];
    if (!types.empty()) {
      // Each type is what one path may return in the register: the declared
      // type of a parameter whose value is still there, or the type of a
      // rematerialized constant. ART's verifier merges them where paths meet.
      // An integral value is checked below against every merge order
      // (`extra_value`). Any other needs a type every order ends at: an `A[]`
      // and a `B[]` whose classes share only an interface merge to `Object[]`.
      art::Value handed_in;
      for (const auto* type : UnorderedIterable(types)) {
        handed_in.join_with(art::Value::of_type(type));
      }
      supply.extra = all_integral ? handed_in.upper() : handed_in.exact();
      if (supply.extra == nullptr) {
        // Several values flow there, and Redex's join of them does not hold
        // them in every merge order; no wider type is substituted.
        *why = CandidateFate::Evaluation_LiveOutUntypable;
        return std::nullopt;
      }
      if (all_integral) {
        supply.extra_value = value;
      }
    }
  }
  return supplies;
}

// The type of the result `lo_reg` of a region, computed with the same
// `OutlinerTypeAnalysis` functions that type arguments and the instruction
// outliner's arguments. Returns nullptr, and the region is dropped, when no
// value for it reaches the continuation or it is untypable (for example an
// object on one path out of the region and an int on another). Called once
// for each of the region's `live_outs`. Whether a WIDE (long/double) result
// may be returned is `plan_region_return`'s decision. The register-class
// scan, including a wide pair's high half, is `reg_class_sound`, run on the
// registers the planned call block stores into.
//
// An object result is stored into its register no wider than `t`, the join of
// the types the region can leave in it. It is refused in four more cases:
//   - Its type provably fails a class that a use after the region requires.
//   - Its type fails `ref_checker->check_type`.
//   - It may hold an object whose constructor has not run (defensive).
//   - Its type is wider than the register's type at the continuation in the
//     original method.
// An array return is also refused when the call block would cast an element
// to a class `host` may not name (`type::can_name_type`).
// `ref_checker` is not null.
// Primitives need no ref check: every primitive type loads.
const DexType* type_region_live_out(
    OutlinerTypeAnalysis& ota,
    Lazy<UnorderedMap<IRInstruction*, cfg::Block*>>& insn_blocks,
    const UninitializedObjectEnvironments& uninitialized_objects,
    const RefChecker* ref_checker,
    // The method being split, where the call block runs.
    const DexMethod* host,
    const UnorderedSet<cfg::Block*>& members,
    const RegionInfo& region,
    reg_t lo_reg,
    // Whether the call block `check-cast`s a reference back to the type, as it
    // does for an element of an array return.
    bool object_cast_target,
    // What the region may leave in `lo_reg` at the continuation.
    const LiveOutSupply& supply,
    // The split's parameters the call block's write comes back to on the next
    // iteration of a host loop (see `integral_write_back_type`).
    const std::vector<Reentry>& reentries,
    // Set to every type the call block may give the result when it stores it
    // into its register, the returned one first.
    std::vector<const DexType*>* write_backs,
    CandidateFate* why) {
  // Precondition: callers only reach here for a region that has a result.
  always_assert(!region.live_outs.empty());
  auto it = region.rejoin_block()->get_first_insn();
  if (it == region.rejoin_block()->end()) {
    return nullptr; // empty continuation: no anchor to type against
  }
  IRInstruction* exit_anchor = it->insn;
  auto in_region = [&insn_blocks, &members](IRInstruction* insn) {
    return in_blocks(*insn_blocks, members, insn);
  };
  // The split method returns the values the region's own producers leave in
  // lo_reg at the continuation, and the values passed into it
  // (`supply.extra`).
  // Values written to lo_reg outside the region are not among them, so they
  // do not join into the return type. They still matter for register-class
  // soundness, which `reg_class_sound` checks over the write's live range.
  const auto& defs = supply.writers;
  if (defs.empty() && supply.extra == nullptr) {
    return nullptr; // no value reaches the continuation in this register
  }
  // A region that mixes type families across arms (e.g. object on one arm,
  // int on another), or widths (a narrow `const 0` on one arm, a `long` on
  // another), has no single return type: the region is dropped.
  std::optional<art::Value> handed_in;
  if (supply.extra != nullptr) {
    handed_in = art::Value::of_type(supply.extra);
  }
  const auto returned =
      ota.value_of_assignments(supply.producers, handed_in, in_region);
  // An integral value starts from the least type above every order in which
  // ART may merge what the split returns, as a parameter does, and
  // `integral_write_back_type` below checks the type against every order.
  // Any other value needs a type that every merge order ends at.
  const DexType* t =
      returned.integral() ? returned.upper() : art::declare_result(returned);
  if (t == nullptr) {
    return nullptr;
  }
  // What the continuation's uses need of the value the split returns. Only the
  // region's writers start the walk: a writer of the same register on a path
  // that bypasses the region does not constrain what the split returns.
  std::optional<art::Demand> continuation;
  auto continuation_demand = [&]() -> const art::Demand& {
    if (!continuation) {
      // Every definition the walk starts from must write lo_reg. A writer of
      // another register would add what its own, unrelated uses need, which
      // gives a wrong type rather than a crash.
      always_assert_log(unordered_all_of(defs,
                                         [lo_reg](const IRInstruction* def) {
                                           return def->has_dest() &&
                                                  def->dest() == lo_reg;
                                         }),
                        "a live-out writer writes another register");
      sparta::PatriciaTreeSet<IRInstruction*> seeds;
      for (const auto* def : UnorderedIterable(defs)) {
        seeds.insert(const_cast<IRInstruction*>(def));
      }
      continuation = ota.demand_of_uses(
          seeds, [&](IRInstruction* insn) { return !in_region(insn); });
    }
    return *continuation;
  };
  if (type::is_object(t)) {
    // The call block writes `t`, the join of what the region can leave in the
    // register, never a wider type. Another region split, judged against the
    // original method, may take this register as a parameter of the type the
    // original method holds there. A demanded interface or superclass of `t`
    // is already met, so it does not widen `t`.
    //
    // Refuse a provable mismatch with the uses after the region, since
    // `art::declare_result` can join the in-region writers up to a type those
    // uses reject: `Object` for a value from before a `check-cast`, say. A
    // `check-cast` in the region already defines a narrower value (see
    // `RegionReachingDefs`), so this check does not read the flow type at the
    // continuation; the bound below does.
    // The walk to the uses starts at the region's own producers: a write on a
    // path that bypasses the region places no requirement on this value.
    if (art::provably_unassignable(t, continuation_demand().widest())) {
      *why = CandidateFate::Evaluation_LiveOutDemandUnmet;
      return nullptr;
    }
    // The join of what the region can leave in the register counts a value
    // passed into the region at its parameter's declared type, which can be
    // wider than the value the host held. So the register's type at the
    // continuation in the original method also bounds the call block's store,
    // and a wider type refuses the region. ART treats an interface type like
    // `Object` where it assigns and merges, so an `Object` or interface
    // original bounds nothing.
    // The bound also applies to a parameter the store comes back to on the
    // next iteration of a host loop: that parameter holds what reached the
    // region's entry, which includes this original type. Even so, the
    // candidate checks that parameter against everything that comes back to
    // it, because ART merges arrays of interfaces in an order-dependent way
    // (see `art::accepts_argument`). With an `Object` or interface original,
    // that parameter accepts any reference.
    // Type inference gives the register no type where it cannot join the
    // classes that reach it, such as a class Redex has no definition for. ART's
    // merge is still at or above every value that reaches the register, so a
    // type that one of those values' types holds is not wider; otherwise the
    // region is refused.
    const auto* original = ota.value_at(exit_anchor, lo_reg).upper();
    const bool within_original =
        original != nullptr
            ? !art::is_narrower_than_object(original) ||
                  type::check_cast(t, original)
            : ota.supply_at(exit_anchor, lo_reg).some_reference_holds(t);
    if (!within_original) {
      *why = CandidateFate::Evaluation_LiveOutDemandUnmet;
      return nullptr;
    }
    // ART checks the class of the call block's `check-cast` to `t` for access,
    // and a cast the host may not name throws IllegalAccessError when it runs.
    if (object_cast_target && t != type::java_lang_Object() &&
        !type::can_name_type(host, t,
                             /* app_classes_made_public_later */ false)) {
      *why = CandidateFate::Evaluation_CastTargetInaccessible;
      return nullptr;
    }
    // The joined type loads in this store by construction. But a common
    // supertype can be an external type above min-sdk, so it must pass the
    // min-sdk and cross-store checker.
    if (!ref_checker->check_type(t)) {
      *why = CandidateFate::Evaluation_LiveOutTypeIllegal;
      return nullptr;
    }
    // Defensive: drop an object whose constructor has not run, since the split
    // cannot return it. The argument check refuses such a value passed into
    // the region.
    if (is_unsafe_uninitialized_object(uninitialized_objects, exit_anchor,
                                       lo_reg)) {
      *why = CandidateFate::Evaluation_LiveOutUninitialized;
      return nullptr;
    }
  }
  if (type::is_integral(t)) {
    // The call block's `move-result`, its `aget` from an `int[]`, or its unbox
    // of the written type's own box makes ART type the register as exactly the
    // type it writes. So it may write only a type that widens no register
    // outside the region.
    *write_backs = integral_write_back_type(
        ota, members, lo_reg, supply.producers, t, supply.extra,
        supply.extra_value, ota.supply_at(exit_anchor, lo_reg).integral(),
        continuation_demand(), reentries);
    return write_backs->empty() ? nullptr : write_backs->front();
  }
  *write_backs = {t};
  return t;
}

// The type a region split declares for its argument `reg` at the region's entry
// `entry`; nullopt refuses the candidate. `uses` is what the in-region uses of
// `reg` need, and `passed` the values the call passes.
//
// `art::declare_parameter_preferring_supply` decides the type, with one extra
// case for objects: when the type the host holds at the entry is a class or
// array narrower than the widest type the uses accept, the parameter takes that
// type, provided it holds every value the call passes and it loads. ART treats
// an interface type like `Object`, so the widest type stays for one.
//
// The narrower type matters because a result the split may return unchanged is
// returned at its parameter's type (see `type_region_live_out`). An `Object`
// parameter where the host holds a `String` makes the split return `Object`. If
// a use after the region needs the `String`, or the register is a `String` in
// the original method, the region is refused.
//
// The type the host holds is the join of every value that reaches the entry, so
// it also holds what a host loop brings back from the call block's store of the
// split's result. The call block passes the host register to the invoke without
// a cast, so the parameter must hold each value the host passes, in every order
// in which ART may merge them (`art::accepts_argument`); each of them is at or
// below the join, as that rule requires.
//
// `type::check_cast` is a proof procedure: false can also mean an unresolved
// external hierarchy. So a false answer keeps the widest type.
std::optional<const DexType*> region_parameter_type(
    OutlinerTypeAnalysis& ota,
    const art::Demand& uses,
    const IRInstruction* entry,
    reg_t reg,
    // The values the call passes (`PassedDefs::value`).
    const art::Value& passed,
    const RefChecker* ref_checker) {
  // From everything that reaches the entry, not only what the call passes
  // (`PassedDefs::value`): in the split, the parameter also merges with what
  // the candidate's own back edges bring to its first block.
  const auto declared = art::declare_parameter_preferring_supply(
      uses, [&]() { return ota.supply_at(entry, reg); });
  if (!declared || !type::is_object(*declared) || uses.is_none()) {
    return declared;
  }
  const auto* widest = *declared;
  const auto* value = ota.value_at(entry, reg).upper();
  if (value == nullptr || value == widest ||
      !art::is_narrower_than_object(value) ||
      !type::check_cast(value, widest) || ref_checker == nullptr ||
      !ref_checker->check_type(value)) {
    return widest;
  }
  if (!art::accepts_argument(value, passed)) {
    return widest;
  }
  return value;
}

// What a split's call block passes for one of the split's arguments, `reg`:
// the definitions whose values the call carries into the split. An outlined
// parameter must hold every value its call passes.
//
// The call block takes the place of the code where the host enters the
// candidate's blocks (`in_cover`), so it passes what reaches their entry from
// the host: just before `entry` when the host holds `entry` (`entry_block` is
// nullptr), as for the switch of split cases, else at the end of each
// predecessor of `entry_block` outside the candidate's blocks, looking
// through blocks without instructions. A definition inside the candidate's
// blocks that reaches the entry only along their own back edges, as in a
// suffix whose head is a loop, is not passed: the split carries it to the
// entry itself.
struct PassedDefs {
  // The host's definitions that reach the entry; a host copy is one of them.
  // The call passes their values as the host holds them.
  sparta::PatriciaTreeSet<IRInstruction*> host;
  // The definitions in the candidate's blocks that come back to the entry
  // through the host, directly or through host copies, as when a host loop
  // runs through those blocks. Once split, the call passes what the split
  // returned in their place, so the type the split returns must suit the
  // parameter.
  UnorderedSet<const IRInstruction*> write_back;
  // What `host` gives the register in the original method, as ART types it
  // (`value_of_producers`). It looks through every copy, so for a host copy of
  // a definition in `write_back` it holds that definition's value; what the
  // split returns in its place is checked separately.
  art::Value value;
  // Whether `host`, directly or through host copies, holds the value of an
  // `unreachable`. Only a `throw` may use that value (`UnreachableLoweringPass`
  // asserts it), so the call may not pass it.
  bool unreachable{false};
};

PassedDefs passed_defs(OutlinerTypeAnalysis& ota,
                       const std::function<bool(cfg::Block*)>& block_in_cover,
                       const Membership& in_cover,
                       cfg::Block* entry_block,
                       IRInstruction* entry,
                       reg_t reg) {
  // The instructions after which the host enters the candidate's blocks;
  // nullptr stands for just before `entry`.
  std::vector<IRInstruction*> handoffs;
  if (entry_block == nullptr) {
    handoffs.push_back(nullptr);
  } else {
    std::vector<cfg::Block*> blocks;
    for (const auto* e : entry_block->preds()) {
      if (!block_in_cover(e->src())) {
        blocks.push_back(e->src());
      }
    }
    UnorderedSet<cfg::Block*> seen;
    while (!blocks.empty()) {
      auto* b = blocks.back();
      blocks.pop_back();
      if (!seen.insert(b).second) {
        continue;
      }
      auto last = b->get_last_insn();
      if (last != b->end()) {
        handoffs.push_back(last->insn);
        continue;
      }
      for (const auto* e : b->preds()) {
        blocks.push_back(e->src());
      }
    }
  }
  PassedDefs passed;
  // Host copies to follow back, each with the register it copies.
  std::vector<std::pair<IRInstruction*, reg_t>> copies;
  UnorderedSet<const IRInstruction*> followed;
  // `def` reaches one of `handoffs` (where the host enters the candidate's
  // blocks) directly (`direct`), or through host copies.
  auto visit = [&](IRInstruction* def, bool direct) {
    if (in_cover(def)) {
      passed.write_back.insert(def);
      return;
    }
    if (direct) {
      passed.host.insert(def);
    }
    if (opcode::is_unreachable(def->opcode())) {
      passed.unreachable = true;
    }
    if (opcode::is_a_move(def->opcode()) && followed.insert(def).second) {
      copies.emplace_back(def, def->src(0));
    }
  };
  for (auto* handoff : handoffs) {
    if (handoff != nullptr && handoff->has_dest() && handoff->dest() == reg) {
      visit(handoff, /* direct */ true);
      continue;
    }
    for (auto* def :
         ota.immediate_defs_at(handoff != nullptr ? handoff : entry, reg)) {
      visit(def, /* direct */ true);
    }
  }
  // Copies are followed here, not through the copy rule of
  // `OutlinerTypeAnalysis::value_of_producers`, which looks through every copy
  // in the method: a copy inside the candidate's blocks must stop the walk,
  // because once split its value comes back from the split even when it only
  // copies a host value.
  while (!copies.empty()) {
    auto [copy, src] = copies.back();
    copies.pop_back();
    for (auto* def : ota.immediate_defs_at(copy, src)) {
      visit(def, /* direct */ false);
    }
  }
  passed.value = ota.value_of_producers(UnorderedSet<const IRInstruction*>(
      passed.host.begin(), passed.host.end()));
  return passed;
}

// The inputs of `evaluate_candidate`: the per-method Lazy analyses, built once
// in `to_splittable_closures`, and that function's other per-method inputs.
// They are bundled so that the `std::erase_if` predicate that calls
// `evaluate_candidate` captures one reference.
struct CandidateEvalContext {
  Lazy<OutlinerTypeAnalysis>& ota;
  Lazy<LivenessFixpointIterator>& liveness_fp_iter;
  Lazy<UninitializedObjectEnvironments>& uninitialized_objects;
  Lazy<UnorderedMap<IRInstruction*, cfg::Block*>>& insn_blocks;
  Lazy<std::optional<reg_t>>& receiver;
  const RefChecker* ref_checker;
  const Config& config;
  bool host_compiled;
  DexMethod* method;
};

// Evaluates one candidate on its own: resolves its live-in arguments into
// `sc.args` and checks every rule a candidate must pass by itself. Returns the
// fate of a candidate that must be dropped, nullopt for one that stays.
// Overlap between candidates is resolved by the caller, not here.
std::optional<CandidateFate> evaluate_candidate(ScoredClosure& sc,
                                                CandidateEvalContext& ctx) {
  sparta::PatriciaTreeSet<reg_t> live_in;
  for (const auto* c : sc.closures) {
    live_in.union_with(
        ctx.liveness_fp_iter->get_live_in_vars_at(c->target).elements());
  }
  IRInstruction* first_insn;
  // The candidate's first block, or nullptr when the host holds
  // `first_insn`.
  cfg::Block* entry_block{nullptr};
  if (sc.switch_block != nullptr) {
    always_assert(sc.closures.size() > 1);
    first_insn = sc.switch_block->get_last_insn()->insn;
    live_in.insert(first_insn->src(0));
  } else {
    const auto* c = only(sc.closures);
    auto it = c->target->get_first_insn();
    if (it == c->target->end()) {
      return CandidateFate::Evaluation_EmptyHead;
    }
    first_insn = it->insn;
    entry_block = c->target;
  }
  // A suffix's call block returns where the closure started. In a constructor
  // whose receiver may not be initialized there yet, that is a return ART's
  // verifier rejects, e.g. when a check that throws runs before the call of
  // the superclass constructor. A region's call block returns nowhere: it
  // jumps back into the host, which calls the superclass constructor itself.
  // A region that reads the uninitialized receiver takes it as an argument,
  // which the argument check below refuses like any other uninitialized
  // object.
  if (!sc.is_region() && method::is_init(ctx.method)) {
    if (!ctx.receiver->has_value()) {
      return CandidateFate::Evaluation_ReceiverUninitialized;
    }
    auto opt_uninitialized = ctx.uninitialized_objects->at(first_insn)
                                 .get(**ctx.receiver)
                                 .get_constant();
    if (!opt_uninitialized || *opt_uninitialized) {
      return CandidateFate::Evaluation_ReceiverUninitialized;
    }
  }
  std::vector<reg_t> ordered_live_in(live_in.begin(), live_in.end());
  // At a region's entry, the registers live there also include every register
  // that the code after the continuation reads and the region does not
  // redefine. The split never reads those, so keep only the registers it can
  // reference:
  // - the srcs of the copied region blocks (`members` is exactly the set
  //   `create_region_split` copies);
  // - the results it returns;
  // - for a split taking several cases of a switch, the switch's selector.
  // A result that some path through the region does not define must come in
  // as an argument, so that this path returns its old value. Keeping every
  // `live_outs[i]` does that: a result defined on every path is not live at
  // the entry, so the intersection drops it. Liveness names a wide value by
  // its low register only, so wide values need no special case. A suffix
  // keeps every register live at its target: liveness there is exact for a
  // tail.
  if (sc.is_region()) {
    UnorderedSet<reg_t> needed;
    for (const auto* c : sc.closures) {
      for (auto* b : c->region->members.blocks()) {
        for (const auto& mie : InstructionIterable(b)) {
          for (size_t i = 0; i < mie.insn->srcs_size(); i++) {
            needed.insert(mie.insn->src(i));
          }
        }
      }
      for (auto lo : c->region->live_outs) {
        needed.insert(lo);
      }
    }
    if (sc.switch_block != nullptr) {
      needed.insert(first_insn->src(0));
    }
    std::erase_if(ordered_live_in,
                  [&needed](reg_t r) { return !needed.contains(r); });
  }
  if (ordered_live_in.size() > static_cast<size_t>(ctx.config.max_live_in)) {
    return CandidateFate::Evaluation_TooManyLiveIns;
  }
  std::sort(ordered_live_in.begin(), ordered_live_in.end());

  auto in_cover = [&ctx, &sc](IRInstruction* insn) {
    return in_blocks(*ctx.insn_blocks, sc.cfg_blocks, insn);
  };

  // Whether a block is one of the candidate's blocks, for `passed_defs`.
  auto in_cover_block = [&sc](cfg::Block* b) {
    return sc.cfg_blocks.contains(b);
  };
  // The instructions the split runs. For a switch group, they include a copy
  // of the switch, which is outside the candidate's blocks and reads the
  // selector as an `int`.
  auto in_split = [&in_cover, &sc, first_insn](IRInstruction* insn) {
    return (sc.switch_block != nullptr && insn == first_insn) || in_cover(insn);
  };
  // What the call passes for each argument it passes in a register.
  UnorderedMap<reg_t, PassedDefs> passed_of;
  for (auto reg : ordered_live_in) {
    auto defs = ctx.ota->defs_at(first_insn, reg);
    if (defs.size() == 1 && opcode::is_a_const((*defs.begin())->opcode())) {
      sc.args.push_back((ClosureArgument){reg, nullptr, *defs.begin()});
      continue;
    }
    // Typed by the uses of what the call passes. The uses of a definition the
    // call does not pass could declare the parameter narrower than the value
    // the host passes. Like the rest of Redex, this assumes that no use relies
    // on the type ART's verifier gives a register after an `instance-of`.
    const auto passed = passed_defs(*ctx.ota, in_cover_block, in_cover,
                                    entry_block, first_insn, reg);
    if (passed.unreachable) {
      return CandidateFate::Evaluation_LiveInUnreachable;
    }
    passed_of.emplace(reg, passed);
    const auto uses = ctx.ota->demand_of_uses(passed.host, in_split);
    // A suffix declares a parameter at the widest type its uses accept, or else
    // at the type of the value passed. A region never declares an integral
    // parameter wider than the value passed (see
    // `declare_parameter_preferring_supply`). The region declares an object
    // parameter at the type the host holds if that type provably fits the
    // uses, holds every value the call passes, and can be referenced (see
    // `region_parameter_type`).
    const DexType* type{nullptr};
    if (sc.is_region()) {
      auto parameter = region_parameter_type(*ctx.ota, uses, first_insn, reg,
                                             passed.value, ctx.ref_checker);
      if (!parameter) {
        return CandidateFate::Evaluation_LiveInDemandUnmet;
      }
      type = *parameter;
    } else {
      type = art::declare_parameter(
          uses, [&]() { return ctx.ota->value_at(first_insn, reg); });
    }
    if (type == nullptr) {
      return CandidateFate::Evaluation_LiveInUntypable;
    }
    // The declared type must hold every value the call passes. The uses do not
    // guarantee that. ART accepts some values at a use that the use's type does
    // not hold, such as an `int` at the `return` of a `char` method. And when
    // the call passes only some of the definitions that reach the entry, as at
    // a loop header whose back edge is among the candidate's blocks, ART
    // merges what it passes differently from what the uses were verified
    // with. `region_parameter_type` checks a region's parameter against what
    // the call passes.
    if (!sc.is_region() && !art::accepts_argument(type, passed.value)) {
      return CandidateFate::Evaluation_LiveInUntypable;
    }
    // The type demand is a meet over the uses, so it can name a type that no
    // individual use named -- possibly an external one above the min-sdk
    // floor, which type-checks at build time and fails to resolve on an old
    // device.
    if (ctx.ref_checker != nullptr && !ctx.ref_checker->check_type(type)) {
      return CandidateFate::Evaluation_ArgTypeIllegal;
    }
    sc.args.push_back((ClosureArgument){reg, type, nullptr});
    if (type::is_object(type) &&
        is_unsafe_uninitialized_object(*ctx.uninitialized_objects, first_insn,
                                       reg)) {
      return CandidateFate::Evaluation_LiveInUninitialized;
    }
  }

  // Type the region's results, then build its plan. Both run before the net
  // gate, because the gate costs the plan.
  if (sc.is_region()) {
    const auto& representative = sc.representative_region();
    std::vector<TypedLiveOut> typed;
    // For each result, every type the call block may store it as.
    UnorderedMap<reg_t, std::vector<const DexType*>> write_backs;
    if (!representative.live_outs.empty()) {
      // The outcome if result typing fails. Typing sets a more specific one
      // when it has one; otherwise it stays untypable.
      CandidateFate why = CandidateFate::Evaluation_LiveOutUntypable;
      // `type_region_live_out` needs a ref checker to type an OBJECT result.
      // The only caller that passes no checker is the top-level-switch path,
      // which produces no regions at all. So a region candidate reaching here
      // without one is a wiring bug, which this names instead of letting it
      // surface as a null dereference.
      always_assert_log(ctx.ref_checker != nullptr,
                        "region candidate with a live-out but no ref "
                        "checker, in %s",
                        SHOW(ctx.method));
      // A result is typed against the continuation it is returned to. A
      // multi-exit region returns only its exit index and has no results, so
      // a region with a result has one continuation.
      always_assert(!representative.is_multi_exit());
      // Whether the call block's store of a result comes back to the split's
      // parameter for `arg` on the next iteration of a host loop (see
      // `PassedDefs::write_back`).
      auto comes_back = [&](const ClosureArgument& arg,
                            const LiveOutSupply& supply) {
        return arg.type != nullptr &&
               unordered_any_of(passed_of.at(arg.reg).write_back,
                                [&](const IRInstruction* def) {
                                  return supply.writers.contains(def);
                                });
      };
      auto reentries = [&](const LiveOutSupply& supply) {
        std::vector<Reentry> res;
        for (const auto& arg : sc.args) {
          if (comes_back(arg, supply)) {
            res.push_back(
                Reentry{.parameter = arg.type,
                        .beside = ctx.ota->supply_at(first_insn, arg.reg)});
          }
        }
        return res;
      };
      // Whether each parameter that the call block's writes of `lives` come
      // back to holds them all at once, merged with what else reaches the
      // entry. An integral write was typed to fit alone, but several can come
      // back to one parameter, and a write of another kind is checked only
      // here.
      // TODO: This check is safe but over-strict and refuses some correct
      // hot-loop regions; the fix needs a region-aware producer query.
      auto parameters_hold_write_backs =
          [&](const auto& supplies, const std::vector<TypedLiveOut>& lives) {
            for (const auto& arg : sc.args) {
              auto reaching = ctx.ota->supply_at(first_insn, arg.reg);
              bool any_comes_back = false;
              for (const auto& lo : lives) {
                if (comes_back(arg, supplies.at(lo.reg))) {
                  reaching.join_with(art::Value::of_type(lo.type));
                  any_comes_back = true;
                }
              }
              if (any_comes_back &&
                  !art::accepts_argument(arg.type, reaching)) {
                return false;
              }
            }
            return true;
          };
      if (representative.live_outs.size() == 1) {
        // Type the single result once, over every case, the way the arms of
        // one branched region are typed: the split returns from each case, so
        // its return type must hold what any case leaves, and the call block
        // stores that one type. A single region has one case. The cases of a
        // switch group share the result register and the continuation, by how
        // groups are formed.
        const auto lo_reg = representative.live_outs[0];
        auto supply = region_live_out_supply(*ctx.ota, sc.closures, sc.args,
                                             {lo_reg}, &why);
        if (!supply) {
          return why;
        }
        const auto* lo_type = type_region_live_out(
            *ctx.ota, ctx.insn_blocks, *ctx.uninitialized_objects,
            ctx.ref_checker, ctx.method, sc.cfg_blocks, representative, lo_reg,
            /* object_cast_target */ false, supply->at(lo_reg),
            reentries(supply->at(lo_reg)), &write_backs[lo_reg], &why);
        if (lo_type == nullptr) {
          return why;
        }
        if (!parameters_hold_write_backs(
                *supply, {TypedLiveOut{.reg = lo_reg, .type = lo_type}})) {
          return CandidateFate::Evaluation_LiveOutDemandUnmet;
        }
        typed.push_back(TypedLiveOut{.reg = lo_reg, .type = lo_type});
      } else {
        // Several results. Only a single region has them; a switch group
        // never does. Each is typed here, and `plan_region_return` then picks
        // the array their types call for, if that array's flag is on. The type
        // kept per result is the precise one: the primitive to box, or the
        // reference to cast back to.
        always_assert(sc.closures.size() == 1);
        // One reaching-definitions pass for every result of this
        // candidate.
        auto supply = region_live_out_supply(*ctx.ota, sc.closures, sc.args,
                                             representative.live_outs, &why);
        if (!supply) {
          return why;
        }
        for (auto lo : representative.live_outs) {
          // The result goes into the array rather than being returned, but
          // its type still matters: a boxed `Object[]` picks the box from it.
          // Suppose the in-region writers alone type a result as `Z`, but it
          // can still hold a passed-in `int` parameter, say 42. Boxed with
          // `Boolean.valueOf`, it would come back as 1 rather than 42. So the
          // values passed into the region count here, as they do for a single
          // result; refusing such a result instead would drop every region
          // whose result is a copy of a parameter.
          //
          // References count the passed-in values too: the call block casts
          // the element back to `t`, so `t` must hold every value the region
          // can leave in the register.
          const auto* t = type_region_live_out(
              *ctx.ota, ctx.insn_blocks, *ctx.uninitialized_objects,
              ctx.ref_checker, ctx.method, sc.cfg_blocks, representative, lo,
              /* object_cast_target */ true, supply->at(lo),
              reentries(supply->at(lo)), &write_backs[lo], &why);
          if (t == nullptr) {
            return why;
          }
          // For a reference, `t` is the join of what the region can leave in
          // the register, which the call block casts the element back to.
          typed.push_back(TypedLiveOut{.reg = lo, .type = t});
        }
        if (!parameters_hold_write_backs(*supply, typed)) {
          return CandidateFate::Evaluation_LiveOutDemandUnmet;
        }
      }
    }
    auto ret = plan_region_return(
        ctx.config, typed, [&](const TypedLiveOut& lo, const DexType* t) {
          const auto& types = write_backs.at(lo.reg);
          return std::find(types.begin(), types.end(), t) != types.end();
        });
    if (!ret) {
      return CandidateFate::Evaluation_NoReturnTier;
    }
    sc.region_plan = RegionPlan::make(sc.closures, std::move(*ret),
                                      sc.dispatch ? &*sc.dispatch : nullptr);
    // The call block stays in the host and writes each returned register, so
    // the live range of each write in the host must keep one register class.
    for (const auto& written : sc.region_plan->written_registers()) {
      if (!reg_class_sound(ctx.method->get_code()->cfg(), sc.cfg_blocks,
                           sc.args, written.type, written.reg)) {
        return CandidateFate::Evaluation_RegisterClass;
      }
    }
  }

  // Once the signature is typed, evaluate the candidate here, in phase 1, and
  // drop it if the net model refuses it (net <= 0) before phase-2 selection
  // runs. A refused candidate must never take blocks in phase 2, where it would
  // displace a higher-net candidate it overlaps. If the net were checked only
  // during selection, a large refused candidate could do that, and raising a
  // cost could then admit more splits instead of fewer. Among the surviving
  // regions, phase 2 takes blocks in descending net order, so the higher-net
  // region always wins an overlap.
  //
  // Without a net gate, a suffix is decided by the size floors and the
  // overhead ratio alone. A candidate its gate covers (see `score()`) is kept
  // only when its net saving (`split_net_saving`, weighted by
  // `net_oat_weight`) is positive, so a tail that only the gate's lowered
  // floors admit is split only when it pays. The cold gate is additive: a Cold
  // split the legacy floors admit is not evaluated, because
  // `min_cold_split_size` guards constraints the net saving does not model.
  // Any other evaluated suffix keeps its net saving for ranking only.
  // A region is always decided by its net saving.
  if (sc.net_saving_use == NetSavingUse::None) {
    return std::nullopt;
  }
  // `score` evaluates no candidate on an uncompiled host: it scores no region
  // there, and every suffix net saving it reads needs a compiled host.
  redex_assert(ctx.host_compiled);
  const auto& terms = sc.net_terms.emplace(
      split_net_saving(net_saving_input(sc, ctx.method, *ctx.liveness_fp_iter),
                       ctx.config, ctx.host_compiled));
  if (sc.net_saving_use == NetSavingUse::Gate && terms.net <= 0) {
    TRACE(MS, 3,
          "net refused %s %s at B%zu: saved %" PRId64 " added_ccuc %" PRId64
          " dex_added %" PRId64 " net %f",
          sc.is_region() ? "region" : "suffix", SHOW(ctx.method),
          (size_t)sc.closures.front()->target->id(), terms.saved,
          terms.added_ccuc, terms.dex_added, terms.net);
    return CandidateFate::Evaluation_NetNotPositive;
  }
  return std::nullopt;
}

// Filter out overlapping closures, unsplittable closures (when we cannot
// determine what type we can use as parameter type of a split method), and
// filter out closures which don't meet the configured liveness threshold.
std::vector<SplittableClosure> to_splittable_closures(
    const std::shared_ptr<MethodClosures>& mcs,
    std::vector<ScoredClosure> scored_closures,
    const Config& config,
    Stats& stats,
    bool host_compiled,
    // Null on the top-level-switch path, which has no store context.
    const RefChecker* ref_checker) {
  std::vector<SplittableClosure> splittable_closures;
  auto* method = mcs->method;
  Lazy<OutlinerTypeAnalysis> ota(
      [method] { return std::make_unique<OutlinerTypeAnalysis>(method); });
  const auto& rcfg = *mcs->rcfg;
  auto& cfg = method->get_code()->cfg();
  Lazy<LivenessFixpointIterator> liveness_fp_iter([&cfg] {
    auto res = std::make_unique<LivenessFixpointIterator>(cfg);
    res->run({});
    return res;
  });
  Lazy<UninitializedObjectEnvironments> uninitialized_objects([method] {
    return std::make_unique<UninitializedObjectEnvironments>(
        get_uninitialized_object_environments(method));
  });
  // Maps every instruction to its block, so that `in_blocks` can tell from a
  // candidate's cfg blocks whether an instruction is in the candidate.
  Lazy<UnorderedMap<IRInstruction*, cfg::Block*>> insn_blocks([&cfg] {
    auto res = std::make_unique<UnorderedMap<IRInstruction*, cfg::Block*>>();
    for (auto* block : cfg.blocks()) {
      for (const auto& mie : InstructionIterable(block)) {
        res->emplace(mie.insn, block);
      }
    }
    return res;
  });
  // A constructor's receiver register, or none if the constructor redefines
  // it, in which case its initialization cannot be tracked.
  Lazy<std::optional<reg_t>> receiver([&cfg]() {
    // Read only in an instance constructor, whose first parameter is its
    // receiver.
    auto* receiver = cfg.get_first_param_instruction();
    always_assert(receiver != nullptr);
    auto receiver_reg = receiver->dest();
    for (const auto& mie : cfg::ConstInstructionIterable(cfg)) {
      if (!opcode::is_a_load_param(mie.insn->opcode()) &&
          mie.insn->has_dest() && mie.insn->dest() == receiver_reg) {
        return std::make_unique<std::optional<reg_t>>(std::nullopt);
      }
    }
    return std::make_unique<std::optional<reg_t>>(receiver_reg);
  });

  // Every scored suffix is a candidate from here on; the regions were counted
  // when discovery and scoring formed them.
  for (const auto& sc : scored_closures) {
    if (!sc.is_region()) {
      stats.suffix_fates.candidates++;
    }
  }
  auto record = [&stats](const ScoredClosure& sc, CandidateFate fate) {
    stats.record(
        sc.kind, [&sc] { return SplittableClosure::head_ids(sc.closures); },
        sc.net_terms, fate, sc.covered_code_units, /* split */ nullptr,
        /* reason */ std::nullopt, sc.region_block_count());
  };

  CandidateEvalContext ctx{ota,         liveness_fp_iter, uninitialized_objects,
                           insn_blocks, receiver,         ref_checker,
                           config,      host_compiled,    method};
  // Selection runs in two phases. Phase 1 evaluates each candidate on its own
  // and drops the ones that fail, without looking at overlaps. It checks the
  // arguments and results, the dex references and the net-saving gates. Phase
  // 2 then keeps, best `SelectionRank` first, each candidate whose entries lie
  // outside every kept candidate's blocks and whose own blocks hold no kept
  // net-ranked candidate's entry. Overlaps can only be resolved after phase 1,
  // because phase 1 computes a candidate's net saving, which its rank may
  // depend on.
  std::erase_if(scored_closures, [&ctx, &record](auto& sc) {
    auto fate = evaluate_candidate(sc, ctx);
    if (fate) {
      record(sc, *fate);
    }
    return fate.has_value();
  });

  // Phase 2: order the candidates by `CandidateOrder::Selection` (ranks as
  // `SelectionRank` describes), then keep, in that order, each candidate no
  // kept candidate displaces. Between two size-ranked suffixes, selection
  // follows its overlap rule rather than their size keys, so this is not the
  // order their dex emits them in (`CandidateOrder::Emission`). `--trace MS:3`
  // names each displaced Hot suffix.
  for (auto& sc : scored_closures) {
    const bool net_tier = config.enable_region_splitting &&
                          sc.net_terms.has_value() && sc.net_terms->net > 0;
    // A region is discovered only with region splitting on, and phase 1 keeps
    // a region only if its net saving is positive.
    redex_assert(net_tier || !sc.is_region());
    sc.rank = SelectionRank{
        .net_tier = net_tier,
        .key = net_tier
                   ? sc.net_terms->net
                   : static_cast<double>(sc.split_size) *
                         static_cast<double>(mcs->original_size) /
                         static_cast<double>(sc.split_size + sc.remaining_size),
        .kind = sc.kind,
        .suffix_nodes = sc.is_region() ? 0 : sc.reduced_components.size(),
    };
  }
  std::sort(scored_closures.begin(), scored_closures.end(),
            [](const ScoredClosure& a, const ScoredClosure& b) {
              return precedes<CandidateOrder::Selection>(a, b);
            });
  // Overlap alone is fine and is costed: two suffixes sharing a tail each keep
  // their own entries, and the tail is copied into both. A candidate whose
  // blocks hold the entry of a kept net-ranked candidate is displaced, because
  // it would redirect that entry's predecessors into its own call block and
  // leave that split with no caller. Among size-ranked suffixes the entry test
  // alone suffices: they sort by how many reduced nodes they span
  // (`suffix_nodes`), most first, and a suffix that holds another's entry
  // contains it.
  //
  // Both sets hold cfg blocks: `covered` is the union of the selected
  // candidates' memberships, and `claimed_net_entries` the targets of the
  // selected net-ranked ones. Blocks, not reduced nodes, because two regions
  // inside one loop node are disjoint even though they share it.
  // For candidates that are unions of whole nodes, the block and node answers
  // coincide, because a target lies in its own node.
  UnorderedSet<cfg::Block*> covered;
  // The entries of the kept net-ranked candidates.
  UnorderedSet<cfg::Block*> claimed_net_entries;
  // A region and a split of several cases of a switch, a suffix or region
  // switch group, are never both kept when the switch's block is in the
  // region. The region copies that block into its split, and its call block
  // takes over the host's way into the region, while the switch split edits
  // the block in the host. Kept together, whichever is emitted second would
  // edit a switch the region's call block bypasses, leaving its split without
  // the caller it was costed for, or find the region's exits redirected. The
  // rules above already keep such a split away from a region with one exit,
  // because every case of a member's switch leads to a member or to the
  // continuation, so one of the split's entries is a member. A region with
  // several exits can hold a switch whose cases all leave it.
  UnorderedSet<cfg::Block*> region_covered;
  // The switch blocks the kept switch splits edit.
  UnorderedSet<cfg::Block*> edited_switches;
  // Greedy: the predicate reads these sets and then inserts into them, so
  // which candidates survive depends on the order the sort above left them in.
  // That sort must be a total order: a tie would make the kept set
  // nondeterministic.
  std::erase_if(scored_closures, [&](auto& sc) {
    auto displaced = [&]() {
      // A Hot split is the only kind that gets compiled. The net model counts
      // code units and does not see the loss of a Hot split, so trace each one
      // displaced.
      if (!sc.is_region() && sc.hot_split_kind == HotSplitKind::Hot) {
        TRACE(MS, 3, "hot suffix of %s at B%zu displaced: %zu code units",
              SHOW(method), (size_t)sc.closures.front()->target->id(),
              sc.evicted_size);
      }
      record(sc, CandidateFate::Selection_Displaced);
      return true;
    };
    for (const auto* c : sc.closures) {
      if (covered.contains(c->target)) {
        // We already have this contained closure covered by a valid
        // containing closure
        return displaced();
      }
    }
    if (unordered_any_of(sc.cfg_blocks, [&claimed_net_entries](auto* b) {
          return claimed_net_entries.contains(b);
        })) {
      return displaced();
    }
    if (sc.switch_block != nullptr &&
        region_covered.contains(sc.switch_block)) {
      return displaced();
    }
    if (sc.is_region() &&
        unordered_any_of(sc.cfg_blocks, [&edited_switches](auto* b) {
          return edited_switches.contains(b);
        })) {
      return displaced();
    }
    if (sc.rank.net_tier) {
      for (const auto* c : sc.closures) {
        claimed_net_entries.insert(c->target);
      }
    }
    insert_unordered_iterable(covered, sc.cfg_blocks);
    if (sc.switch_block != nullptr) {
      edited_switches.insert(sc.switch_block);
    }
    if (sc.is_region()) {
      insert_unordered_iterable(region_covered, sc.cfg_blocks);
    }
    return false;
  });
  // remaining scored closures should be all non-overlapping now
  for (auto& sc : scored_closures) {
    if (traceEnabled(MS, 2)) {
      std::ostringstream oss;
      oss << "=== selected " << show(method) << ": " << sc.split_size << " + "
          << sc.remaining_size << " >= " << mcs->original_size << ", "
          << describe(sc.hot_split_kind) << "\n";
      oss << "   args: ";
      for (auto [reg, type, def] : sc.args) {
        oss << "v" << reg << ":"
            << (type == nullptr ? show(def->opcode()) : show(type)) << ", ";
      }
      oss << "\n";
      oss << "   - ";
      std::vector<const cfg::Block*> blocks;
      UnorderedSet<const ReducedBlock*> reachable;
      for (const auto* c : sc.closures) {
        insert_unordered_iterable(blocks, blocks.end(),
                                  c->reduced_block->blocks);
        oss << "R" << c->reduced_block->id << ",";
        auto c_reachable = rcfg.reachable(c->reduced_block);
        insert_unordered_iterable(reachable, c_reachable);
      }
      oss << ": ";
      std::sort(blocks.begin(), blocks.end(),
                [](auto* b, auto* c) { return b->id() < c->id(); });
      for (const auto* b : blocks) {
        oss << "B" << b->id() << ", ";
      }
      oss << "reaches ";
      for (const auto* other : unordered_to_ordered(
               reachable, [](const ReducedBlock* x, const ReducedBlock* y) {
                 return x->id < y->id;
               })) {
        oss << "R" << other->id << ", ";
      }
      oss << "\n";
      oss << ::show(method->get_code()->cfg());
      TRACE(MS, 2, "%s", oss.str().c_str());
    }
    auto added_code_size =
        sc.split_size + sc.remaining_size - mcs->original_size;

    if (sc.is_region()) {
      // Net was computed and gated in phase 1, before phase-2 selection took
      // any blocks, so every region reaching phase 2 has a positive net.
      redex_assert(sc.net_terms->net > 0);
    }

    splittable_closures.push_back((SplittableClosure){
        .method_closures = mcs,
        .switch_block = sc.switch_block,
        .closures = std::move(sc.closures),
        .grouped_heads = std::move(sc.grouped_heads),
        .args = std::move(sc.args),
        .rank = sc.rank,
        .kind = sc.kind,
        .added_code_size = added_code_size,
        .hot_split_kind = sc.hot_split_kind,
        .is_large_packed_switch = sc.is_large_packed_switch,
        .creates_large_sparse_switch = sc.creates_large_sparse_switch,
        .destroys_large_packed_switch = sc.destroys_large_packed_switch,
        .region_plan = std::move(sc.region_plan),
        .net_terms = sc.net_terms,
        .covered_code_units = sc.covered_code_units,
        .duplicated_dex_code_units = sc.duplicated_dex_code_units,
        .below_legacy_floors = sc.below_legacy_floors});
  }
  return splittable_closures;
};
} // namespace

namespace method_splitting_impl {

HotSplitKind classify_hot_split_kind(
    const std::vector<const Closure*>& closures) {
  bool any_src_hot{false};
  bool any_target_hot{false};
  for (const auto* c : closures) {
    for (const auto* pred : UnorderedIterable(c->reduced_block->preds)) {
      any_src_hot |= pred->src->is_hot;
    }
    any_target_hot |= c->reduced_block->is_hot;
  }
  if (!any_src_hot) {
    return HotSplitKind::Cold;
  }
  return any_target_hot ? HotSplitKind::Hot : HotSplitKind::HotCold;
}

StoreRefCheckers::StoreRefCheckers(const DexStoresVector& stores,
                                   bool normal_primary_dex,
                                   const api::AndroidSDK* min_sdk_api)
    : m_xstores(stores, normal_primary_dex) {
  m_ref_checkers.reserve(m_xstores.store_count());
  for (size_t store_idx = 0; store_idx < m_xstores.store_count(); store_idx++) {
    m_ref_checkers.push_back(
        std::make_unique<RefChecker>(&m_xstores, store_idx, min_sdk_api));
  }
}

std::vector<const DexType*> SplittableClosure::get_arg_types() const {
  std::vector<const DexType*> arg_types;
  for (auto arg : args) {
    if (arg.type != nullptr) {
      arg_types.push_back(arg.type);
    }
  }
  return arg_types;
}

ConcurrentMap<DexType*, std::vector<SplittableClosure>>
select_splittable_closures_based_on_costs(
    const ConcurrentSet<DexMethod*>& methods,
    const Config& config,
    const StoreRefCheckers& store_ref_checkers,
    InsertOnlyConcurrentSet<const DexMethod*>* concurrent_hot_methods,
    InsertOnlyConcurrentMap<DexMethod*, size_t>*
        concurrent_splittable_no_optimizations_methods,
    Stats& stats) {
  Timer t("select_splittable_closures_based_on_costs");
  ConcurrentMap<DexType*, std::vector<SplittableClosure>>
      concurrent_splittable_closures;
  auto concurrent_process_method = [&](DexMethod* method) {
    if (method->rstate.should_not_outline()) {
      return;
    }
    // One probe of the shared hot set per method: nothing inserts into it
    // during selection, so all three uses below see the same answer.
    const bool baseline_hot = (concurrent_hot_methods != nullptr) &&
                              (concurrent_hot_methods->count(method) != 0u);
    auto is_sufficiently_large = [&](size_t code_size) {
      if (code_size >= config.min_original_size) {
        return true;
      }
      if (baseline_hot && code_size >= config.min_original_size_hot_method) {
        return true;
      }
      if (method->rstate.too_large_for_inlining_into() &&
          code_size >= config.min_original_size_too_large_for_inlining) {
        return true;
      }
      return false;
    };
    if (method->rstate.no_optimizations()) {
      // The pass leaves such a method unchanged, and normalizing its CFG for
      // splitting would already rewrite it: only report how large it is.
      auto code_size = method->get_code()->cfg().estimate_code_units();
      if (concurrent_splittable_no_optimizations_methods != nullptr &&
          is_sufficiently_large(code_size)) {
        concurrent_splittable_no_optimizations_methods->emplace(method,
                                                                code_size);
      }
      return;
    }
    normalize_cfg_for_splitting(method, config.split_block_size);
    auto rcfg = reduce_cfg(method);
    if (!is_sufficiently_large(rcfg->code_size())) {
      return;
    }

    auto mcs = discover_closures(method, rcfg);
    // Region discovery runs alongside suffix discovery and adds its own
    // `Closure` candidates. `score_region_candidates` scores them, and phase 2
    // selects them together with the suffixes (see `SelectionRank`).
    if (config.enable_region_splitting) {
      RegionStrategy region_strategy(config, stats);
      auto region_closures = region_strategy.discover(method, *rcfg);
      if (!region_closures.empty()) {
        if (!mcs) {
          mcs = std::make_shared<MethodClosures>(MethodClosures{
              .method = method,
              .original_size = rcfg->code_size(),
              .rcfg = rcfg,
              .closures = {},
          });
        }
        mcs->closures.insert(mcs->closures.end(),
                             std::make_move_iterator(region_closures.begin()),
                             std::make_move_iterator(region_closures.end()));
      }
    }
    if (!mcs) {
      return;
    }
    auto& cfg = method->get_code()->cfg();

    auto adjustment = cfg.get_size_adjustment(
        /* assume_no_unreachable_blocks */ true);
    bool is_hot = baseline_hot &&
                  mcs->original_size >= config.min_original_size_hot_method;
    bool is_huge =
        mcs->original_size + adjustment > config.huge_threshold ||
        (method->rstate.too_large_for_inlining_into() &&
         mcs->original_size >= config.min_original_size_too_large_for_inlining);
    auto begin = config.max_overhead_ratio;
    auto end = is_huge  ? config.max_huge_overhead_ratio
               : is_hot ? config.max_hot_overhead_ratio
                        : config.max_overhead_ratio;
    // Suffix candidates come from the tightest overhead ratio that yields any,
    // trying ratios that double up to the method's cap. Region candidates take
    // no part in this search.
    std::vector<ScoredClosure> suffixes;
    for (auto r = begin; suffixes.empty() && r <= end; r *= 2) {
      suffixes = get_scored_closures(config, *mcs, baseline_hot, r);
    }
    auto scored_closures =
        score_region_candidates(config, *mcs, baseline_hot, stats);
    scored_closures.insert(scored_closures.end(),
                           std::make_move_iterator(suffixes.begin()),
                           std::make_move_iterator(suffixes.end()));
    if (scored_closures.empty()) {
      return;
    }
    // A host compiled from the baseline profile is the only one whose cold
    // code a split takes out of compiled code: only there does the net saving
    // count anything as saved.
    auto splittable_closures =
        to_splittable_closures(mcs, std::move(scored_closures), config, stats,
                               /*host_compiled=*/baseline_hot,
                               &store_ref_checkers.get(method->get_class()));
    concurrent_splittable_closures.update(
        method->get_class(), [&](auto, auto& v, bool) {
          v.insert(v.end(),
                   std::make_move_iterator(splittable_closures.begin()),
                   std::make_move_iterator(splittable_closures.end()));
        });
  };
  workqueue_run<DexMethod*>(concurrent_process_method, methods);
  return concurrent_splittable_closures;
}

InsertOnlyConcurrentMap<DexMethod*, std::vector<SplittableClosure>>
select_splittable_closures_from_top_level_switch_cases(
    const std::vector<DexMethod*>& methods, size_t max_live_in) {
  Timer t("select_splittable_closures_from_top_level_switch_cases");
  InsertOnlyConcurrentMap<DexMethod*, std::vector<SplittableClosure>>
      concurrent_splittable_closures;
  // Unscored suffix candidates: no size floor, no net saving, no region.
  Config config;
  config.max_live_in = static_cast<int64_t>(max_live_in);
  // The fates of these unscored candidates are not reported.
  Stats stats;
  auto concurrent_process_method = [&](DexMethod* method) {
    if (method->rstate.no_optimizations() ||
        method->rstate.should_not_outline()) {
      TRACE(SWOL, 2, "%s is marked as do-not-optimize or no-outlining",
            SHOW(method));
      return;
    }

    auto& cfg = method->get_code()->cfg();
    normalize_cfg_for_splitting(method);
    auto rcfg = reduce_cfg(method);

    auto mcs = discover_closures(method, std::move(rcfg));
    if (!mcs) {
      TRACE(SWOL, 2, "%s doesn't have closures:\n%s", SHOW(method), SHOW(cfg));
      return;
    }

    auto* entry_block = cfg.entry_block();
    if (entry_block->branchingness() != opcode::BRANCH_SWITCH) {
      TRACE(SWOL, 2, "%s doesn't have top-level switch:\n%s", SHOW(method),
            SHOW(cfg));
      return;
    }
    auto* default_block = entry_block->goes_to();

    std::vector<ScoredClosure> scored_closures;
    for (auto& c : mcs->closures) {
      if (c.srcs.size() != 1 || *unordered_any(c.srcs) != entry_block) {
        continue;
      }
      if (c.reduced_block->blocks.count(default_block) != 0u) {
        // We don't bother with the fall-through case that typically throws an
        // exception.
        continue;
      }
      ScoredClosure sc{
          .switch_block = nullptr,
          .closures = {&c},
          .grouped_heads = collect_head_ids({&c}),
          .reduced_components = {},
          .cfg_blocks = {},
          .args = {},
      };
      insert_unordered_iterable(sc.reduced_components, c.reduced_components);
      insert_unordered_iterable(sc.cfg_blocks, c.cfg_blocks);
      scored_closures.emplace_back(std::move(sc));
    }
    auto splittable_closures =
        to_splittable_closures(mcs, std::move(scored_closures), config, stats,
                               /*host_compiled=*/false,
                               /*ref_checker=*/nullptr);
    if (!splittable_closures.empty()) {
      concurrent_splittable_closures.emplace(method,
                                             std::move(splittable_closures));
    }
  };
  workqueue_run<DexMethod*>(concurrent_process_method, methods);
  return concurrent_splittable_closures;
}

// Exclude methods containing loadLibrary/loadLibraryUnsafe calls from
// splitting. Splitting these methods separates the const-string (library
// name) from the invoke, which causes ReachableNativesPass to crash.
bool has_load_library_call(const DexMethod* method) {
  const auto* code = method->get_code();
  if (code == nullptr || !code->cfg_built()) {
    return false;
  }
  for (auto* block : code->cfg().blocks()) {
    for (auto& mie : *block) {
      if (mie.type != MFLOW_OPCODE) {
        continue;
      }
      auto* insn = mie.insn;
      if (!insn->has_method() || !opcode::is_invoke_static(insn->opcode())) {
        continue;
      }
      auto callee_name = insn->get_method()->get_name()->str();
      if (callee_name != "loadLibrary" && callee_name != "loadLibraryUnsafe") {
        continue;
      }
      auto cls_name = insn->get_method()->get_class()->str();
      if (cls_name == "Lcom/facebook/soloader/SoLoader;" ||
          cls_name == "Lcom/facebook/soloader/nativeloader/NativeLoader;") {
        return true;
      }
    }
  }
  return false;
}

namespace {

// Instructions that compile to a call out of the method: invokes, allocations
// (runtime entry points) and `unreachable`, which is lowered to a call of
// `UnreachableException.createAndThrow`.
bool is_runtime_call(IROpcode op) {
  return opcode::is_a_method_invoke(op) || op == OPCODE_NEW_INSTANCE ||
         op == OPCODE_NEW_ARRAY || op == OPCODE_FILLED_NEW_ARRAY ||
         op == IOPCODE_UNREACHABLE;
}

} // namespace

void RareSuffixSelection::finish(const ConcurrentSet<DexMethod*>& split) && {
  for (auto&& [method, code] : UnorderedIterable(m_original_code)) {
    if (split.count(method) == 0) {
      method->set_code(std::move(code));
    }
  }
  m_original_code.clear();
  m_splittable_closures.clear();
}

RareSuffixSelection::~RareSuffixSelection() {
  std::move(*this).finish(/* split */ {});
}

namespace {

// The count of the first source block of `b` in each interaction, none where
// it has no count; empty if `b` has no source block.
std::vector<std::optional<float>> interaction_counts(const cfg::Block* b) {
  std::vector<std::optional<float>> counts;
  const auto* sb = source_blocks::get_first_source_block(b);
  if (sb != nullptr) {
    counts.reserve(sb->vals_size);
    for (size_t i = 0; i < sb->vals_size; i++) {
      counts.push_back(sb->get_val(i));
    }
  }
  return counts;
}

// Whether `head` runs at most `ratio` times as often as the method in each
// interaction where the method's entry, counted by `entry_counts`, has a count.
// A missing count at `head` is not evidence that it runs rarely.
bool runs_rarely(const std::vector<std::optional<float>>& entry_counts,
                 const cfg::Block* head,
                 float ratio) {
  const auto head_counts = interaction_counts(head);
  for (size_t i = 0; i < entry_counts.size(); i++) {
    if (!entry_counts[i]) {
      continue;
    }
    if (i >= head_counts.size() || !head_counts[i] ||
        *head_counts[i] > ratio * *entry_counts[i]) {
      return false;
    }
  }
  return true;
}

// What ArtProfileWriterPass measures of a body, which it reads once each
// `unreachable` is lowered to a call and its move-result.
struct LoweredSize {
  size_t code_units{0};
  size_t instructions{0};
  bool returns{false};

  void add(const cfg::Block* b) {
    const auto unreachables =
        method::count_opcode_of_types(*b, {IOPCODE_UNREACHABLE});
    code_units += b->estimate_code_units() +
                  baseline_profiles::lowered_unreachable_extra_code_units() *
                      unreachables;
    // `num_opcodes` does not count the internal `unreachable`; the call and
    // move-result it is lowered to are two instructions.
    instructions += b->num_opcodes() + 2 * unreachables;
    returns = returns || b->branchingness() == opcode::BRANCH_RETURN;
  }

  never_inline_analysis::CalleeShape shape(bool simple) const {
    return never_inline_analysis::CalleeShape{
        .returns = returns,
        .code_units = static_cast<uint32_t>(code_units),
        .instructions = instructions,
        .simple = simple,
    };
  }
};

} // namespace

RareSuffixSelection::RareSuffixSelection(
    const std::vector<DexMethod*>& methods,
    const Config& config,
    size_t min_suffix_runtime_calls,
    std::optional<float> max_returning_suffix_ratio,
    const std::function<size_t(const DexMethod*,
                               const never_inline_analysis::CalleeShape&)>&
        compiled_copies,
    const StoreRefCheckers& store_ref_checkers,
    Stats& stats,
    RareSuffixSelectionStats& selection_stats) {
  Timer t("RareSuffixSelection");
  const size_t lowered_unreachable_extra =
      baseline_profiles::lowered_unreachable_extra_code_units();
  workqueue_run<DexMethod*>(
      [&](DexMethod* method) {
        if (method->rstate.no_optimizations() ||
            method->rstate.should_not_outline() ||
            has_load_library_call(method)) {
          selection_stats.unsplittable++;
          return;
        }
        always_assert_log(!method->get_code()->has_try_blocks(),
                          "%s has try blocks", SHOW(method));
        // How often the method runs in each interaction, for a suffix that
        // returns; read before anything changes. Set only when the method
        // ran: in a method that never ran, every count is zero, which says
        // nothing about which of its suffixes run rarely.
        std::optional<std::vector<std::optional<float>>> entry_counts;
        if (max_returning_suffix_ratio) {
          const auto* entry = method->get_code()->cfg().entry_block();
          const auto entry_count = source_blocks::max_val_over_interactions(
              source_blocks::get_first_source_block(entry));
          if (!entry_count) {
            selection_stats.no_block_counts++;
          } else if (*entry_count <= 0.0f) {
            selection_stats.method_never_ran++;
          } else {
            entry_counts = interaction_counts(entry);
          }
        }
        auto original_code = method->release_code();
        method->set_code(std::make_unique<IRCode>(*original_code));
        normalize_cfg_for_splitting(method);
        auto mcs = discover_closures(method, reduce_cfg(method));
        bool any_rare_suffix = false;
        std::vector<ScoredClosure> scored_closures;
        if (mcs != nullptr) {
          auto& cfg = method->get_code()->cfg();
          auto reaching_return = cfg.blocks_reaching_return();
          LoweredSize before;
          for (const auto* b : cfg.blocks()) {
            before.add(b);
          }
          const auto copies =
              compiled_copies(method,
                              before.shape(never_inline_analysis::is_simple(
                                  *method->get_code())));
          if (copies == 0) {
            selection_stats.no_compiled_copies++;
          }
          // The launchpad that replaces the suffix in the host: the invoke of
          // the split, its `move-result` if the host returns a value, and a
          // return.
          const bool returns_value =
              !type::is_void(method->get_proto()->get_rtype());
          const size_t launchpad_code_units =
              opcode_code_units(OPCODE_INVOKE_STATIC) +
              (returns_value ? opcode_code_units(OPCODE_MOVE_RESULT) : 0) +
              opcode_code_units(OPCODE_RETURN);
          const size_t launchpad_instructions = returns_value ? 3 : 2;
          for (const auto& c : mcs->closures) {
            if (reaching_return.count(c.target) != 0u) {
              // A suffix that returns qualifies when it runs rarely: at most
              // `max_returning_suffix_ratio` times as often as the method, in
              // every interaction.
              if (!entry_counts || !runs_rarely(*entry_counts, c.target,
                                                *max_returning_suffix_ratio)) {
                continue;
              }
              selection_stats.returning_suffixes++;
              // A suffix takes every block its head reaches, a return among
              // them, so its split returns too; the pass's per-reason reports
              // rely on that.
              always_assert_log(
                  unordered_any_of(c.reduced_components,
                                   [](const ReducedBlock* rb) {
                                     return unordered_any_of(
                                         rb->blocks, [](const cfg::Block* b) {
                                           return b->branchingness() ==
                                                  opcode::BRANCH_RETURN;
                                         });
                                   }),
                  "returning suffix without a return in %s", SHOW(method));
            }
            any_rare_suffix = true;
            size_t runtime_calls = 0;
            for (const auto* rb : UnorderedIterable(c.reduced_components)) {
              for (const auto* b : UnorderedIterable(rb->blocks)) {
                for (const auto& mie : InstructionIterable(b)) {
                  runtime_calls += is_runtime_call(mie.insn->opcode()) ? 1 : 0;
                }
              }
            }
            if (runtime_calls < min_suffix_runtime_calls) {
              continue;
            }
            // Sized and evaluated the way `score` sizes and evaluates a
            // suffix of a compiled host, with a compiled copy per inlined
            // copy.
            ScoredClosure sc{
                .switch_block = nullptr,
                .closures = {&c},
                .grouped_heads = collect_head_ids({&c}),
                .reduced_components = c.reduced_components,
                .cfg_blocks = c.cfg_blocks,
                .args = {},
            };
            sc.covered_code_units = code_size(sc.reduced_components);
            sc.split_size = config.cost_split_method + sc.covered_code_units;
            sc.hot_split_kind = classify_hot_split_kind({&c});
            const auto kept = host_blocks_kept(cfg, sc);
            for (const auto* b : UnorderedIterable(kept)) {
              sc.remaining_size += b->estimate_code_units();
            }
            size_eviction(kept, &sc);
            // Each `unreachable` is lowered to a call and its move-result,
            // which every compiled copy of the method carries.
            for (const auto* rb : UnorderedIterable(sc.reduced_components)) {
              for (const auto* b : UnorderedIterable(rb->blocks)) {
                const size_t extra =
                    lowered_unreachable_extra *
                    method::count_opcode_of_types(*b, {IOPCODE_UNREACHABLE});
                if (kept.contains(const_cast<cfg::Block*>(b))) {
                  sc.duplicated_dex_code_units += extra;
                  continue;
                }
                sc.evicted_size += extra;
                if (is_hot(b)) {
                  sc.evicted_hot_size += extra;
                }
              }
            }
            // The host as the split leaves it keeps its entry block and gains
            // the launchpad block, so it is not a single-block forwarder.
            LoweredSize after;
            for (const auto* b : UnorderedIterable(kept)) {
              after.add(b);
            }
            const size_t host_after = after.code_units;
            after.code_units += launchpad_code_units;
            after.instructions += launchpad_instructions;
            after.returns = true;
            const auto copies_after =
                compiled_copies(method, after.shape(/* simple */ false));
            if (copies_after != copies) {
              selection_stats.copies_changed++;
            }
            sc.net_saving_use = NetSavingUse::Gate;
            sc.compiled_copies = copies;
            sc.copies_after = NetSavingInput::CopiesAfter{
                .copies = copies_after,
                .host_before = before.code_units,
                .host_after = host_after,
            };
            scored_closures.emplace_back(std::move(sc));
          }
        }
        std::vector<SplittableClosure> splittable_closures;
        if (!any_rare_suffix) {
          selection_stats.no_rare_suffix++;
        } else if (scored_closures.empty()) {
          selection_stats.too_few_runtime_calls++;
        } else {
          splittable_closures = to_splittable_closures(
              mcs, std::move(scored_closures), config, stats,
              /* host_compiled */ true,
              &store_ref_checkers.get(method->get_class()));
          if (splittable_closures.empty()) {
            selection_stats.not_splittable++;
          }
        }
        if (splittable_closures.empty()) {
          method->set_code(std::move(original_code));
          return;
        }
        m_original_code.emplace(method, std::move(original_code));
        m_splittable_closures.update(
            method->get_class(), [&](auto, auto& vec, bool) {
              vec.insert(vec.end(),
                         std::make_move_iterator(splittable_closures.begin()),
                         std::make_move_iterator(splittable_closures.end()));
            });
      },
      methods);
}

std::weak_ordering compare_selection_rank(const SelectionRank& a,
                                          const SelectionRank& b) {
  if (!a.net_tier && !b.net_tier) {
    return b.suffix_nodes <=> a.suffix_nodes;
  }
  const auto order = compare_emission_rank(a, b);
  if (std::is_neq(order) || a.kind != SplitKind::Suffix) {
    return order;
  }
  return b.suffix_nodes <=> a.suffix_nodes;
}

std::weak_ordering compare_emission_rank(const SelectionRank& a,
                                         const SelectionRank& b) {
  if (a.net_tier != b.net_tier) {
    return a.net_tier ? std::weak_ordering::less : std::weak_ordering::greater;
  }
  if (a.key != b.key) {
    return a.key > b.key ? std::weak_ordering::less
                         : std::weak_ordering::greater;
  }
  if (a.kind != b.kind) {
    return a.kind == SplitKind::Suffix ? std::weak_ordering::less
                                       : std::weak_ordering::greater;
  }
  return std::weak_ordering::equivalent;
}

} // namespace method_splitting_impl
