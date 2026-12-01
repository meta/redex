/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "Debug.h"

namespace method_splitting_impl {

struct Config {
  bool split_clinits{true};
  uint64_t split_block_size{1000};
  uint64_t min_original_size{10000};
  uint64_t min_original_size_hot_method{1000};
  uint64_t min_original_size_too_large_for_inlining{6000};
  uint64_t min_hot_cold_split_size{100};
  uint64_t min_hot_split_size{1500};
  uint64_t min_cold_split_size{4000};
  uint64_t huge_threshold{9000};
  float max_overhead_ratio{0.01};
  float max_hot_overhead_ratio{0.02};
  float max_huge_overhead_ratio{0.04};
  int64_t max_live_in{32};
  uint64_t max_iteration{10};

  // When a `Hot` split is created, the splitter records it in
  // `concurrent_new_hot_split_methods`, and `MethodSplittingPass` derives
  // profile stats for it, so the split is itself profile-hot and AOT-compiled.
  // With this flag set, the split joins `concurrent_hot_methods` as well, so
  // later iterations treat it as the compiled host it is. Otherwise they see
  // an uncompiled host: `is_sufficiently_large` does not consider the split
  // for further splitting at all while its size is between
  // `min_original_size_hot_method` and `min_original_size`, and above that
  // its overhead-ratio sweep is capped at `max_overhead_ratio` instead of the
  // looser `max_hot_overhead_ratio`. Off by default so the effect can be
  // attributed on its own.
  bool fix_new_hot_split_registration{false};

  size_t min_large_switch_size{8};

  // Estimated overhead of having a split method and its metadata.
  size_t cost_split_method{16};
  // In code units, like the block sizes scoring adds them to. A split that
  // takes several targets of one switch is sized `cost_split_switch` plus
  // `cost_split_switch_case` per target larger, for the switch it needs to
  // dispatch among them; the host is sized `cost_split_switch_case` smaller
  // per target beyond the first. These sizes feed the size floors, the
  // overhead ratio and the emission order; the net saving sizes switches
  // itself (switch_dispatch_code_units).
  size_t cost_split_switch{6};
  size_t cost_split_switch_case{4};

  std::vector<std::string> excluded_prefices;

  // Master switch for cold-region outlining. When false,
  // MethodSplittingPass runs suffix splitting only.
  // A region is admitted only if its net saving is positive, and regions are
  // ranked by that net: `net = W*(SAVED - ADDED_ccuc) - dex_added`, with W =
  // `net_oat_weight` below. A region on a host that is not
  // baseline-profile-compiled would save no compiled code, so it is refused
  // (`Scoring_HostUncompiled`) before it is typed or evaluated.
  bool enable_region_splitting{false};
  // Size floor of a REGION split: the code units it takes out of the host. Code
  // the split copies while the host keeps it does not count. This floor is
  // separate from the suffix floors (`min_hot_cold_split_size`), so tuning it
  // leaves those floors alone, though a region it refuses no longer competes
  // with overlapping suffixes. Cold regions in compiled/hot methods are the
  // `compiled_code_units_cold` (OAT) lever; lowering this floor admits smaller
  // such regions.
  //
  // Judge it on the terminal metric,
  // `ArtProfileWriterPass.profile_default_compiled_code_units_cold` (ccuc), not
  // on the code units emitted regions take. Those add up over every splitting
  // iteration and ignore the call blocks added back into the compiled host, so
  // they always favour a lower floor.
  uint64_t min_region_evicted_code_units{24};
  // The code units a host must keep for a region to be split out of it.
  uint64_t min_region_remaining_code_units{24};
  // Let a region return its single result when that value is WIDE
  // (long/double). The split returns it with `return-wide`, and the call block
  // stores it into the register PAIR (lo_reg, lo_reg+1) with
  // `move-result-wide`. The register-class scan also refuses the region when
  // code outside it reads the high half apart from the pair, or overwrites it
  // before a use of the pair.
  bool region_wide_result{true};
  // Switch group aggregation. Cold region closures that share a switch
  // predecessor and a continuation block, and have at most one result, also
  // form one combined candidate, a switch group. Its split dispatches on a
  // copy of the switch, so its cases pay for one split method and one call
  // block instead of `net_cu_method_metadata` plus a call block each.
  // In selection the group competes with each case's own region, and the
  // larger net saving wins.
  // Cases with one result return it in the same register, and the split's
  // return type is the join of what each case leaves there
  // (`region_live_out_supply`). Cases that share only a switch predecessor,
  // not a continuation, are handled by `region_aggregation_different_rejoin`.
  bool region_aggregation{true};

  // Aggregate cold switch cases that share a switch predecessor but continue
  // at different blocks. `region_aggregation` needs one shared continuation so
  // that one call block serves every case; this flag instead gives each
  // continuation its own call block (`invoke split(selector); goto` that
  // block). The dispatch value is the switch's own selector, already live, so
  // nothing is synthesized (grouping the cold arms of an `if` would need a
  // synthesized one). Only cases that return no value are grouped this way.
  // Requires `region_aggregation`.
  bool region_aggregation_different_rejoin{true};
  // Lets a region return two or more results: values the host may take back
  // as `int`s in an `int[]`, or `float` values in a `float[]`. The call block
  // unpacks the array into the host's registers. Such a region is never part
  // of a switch group. The net saving charges the packing and unpacking, so a
  // region is taken only when the code it evicts pays for them.
  bool region_multi_primitive_array{true};
  // Lets a region whose two or more results are all references return them
  // in an `Object[]`. The call block loads each element back and casts it to
  // its precise type, unless that type is `java.lang.Object`. The casts put
  // code back into the compiled host, so `split_net_saving` charges a
  // `check-cast` for each element the call block casts (see `Unpack`), and a
  // region is taken only when its eviction pays for them.
  bool region_multi_object_array{true};
  // Lets a region return two or more results in an `Object[]` when no other
  // array can carry them: a mix of primitives and references, or primitives
  // that cannot share one primitive array. An `int` with a `float` cannot. A
  // `boolean`, `byte`, `char` or `short` result goes into an `int[]` when
  // storing it back as `int` widens no register (`primitive_array_element`),
  // and is boxed only otherwise. The split boxes each primitive into its
  // wrapper (`Integer.valueOf` etc.); the call block casts each reference back
  // and unboxes each primitive (`intValue` etc.). The casts and unbox calls
  // put code back into the compiled host, and the box calls add dex code to
  // the split. `split_net_saving` charges both, and a region is taken only
  // when its eviction pays for them.
  bool region_multi_boxed_array{true};
  // Lets a region whose two or more results are all `long` return them in a
  // `long[]`, and one whose results are all `double` in a `double[]`. The
  // split stores them with `aput-wide`, and the call block loads them back
  // with `aget-wide`. A mixture holding a wide value is refused, because
  // boxing has no wide path. Independent of `region_wide_result`: each way of
  // returning values has its own flag.
  bool region_multi_wide_array{true};
  // The most values a region may return through an array. A region with more
  // results is refused. Within the cap, the net saving decides whether a
  // region pays. Must be at least 2 while any array return is enabled.
  uint32_t max_region_outputs{6};
  // Lets discovery also take a cold region that leaves for two or more
  // different continuation blocks, which a single-exit region cannot express.
  // The split returns the index of the exit it left by, and the call block
  // branches on it (an `if` for two exits, a `switch` for more) to that
  // continuation. Only a region that defines no value live at any exit
  // qualifies. A head whose grown region has one exit takes the single-exit
  // path.
  bool region_multiple_exits{true};
  // The most continuations a multi-exit region may have; a region with more is
  // not taken. At least 2 while `region_multiple_exits` is on.
  uint32_t max_region_exits{3};

  // Let a region take cold code under a `try` together with the handler it
  // throws to.
  //
  // Without this flag a region may take no block with a throw edge, in or out.
  // Only a throw edge that crosses the region boundary is unsafe: a throw out
  // of the split would leave the host's handler reading pre-region values,
  // since the region's register writes happened in the split's frame. A throw
  // edge with both ends inside the region stays inside the split.
  //
  // With this flag, that per-block refusal is replaced by a check of the
  // grown region (`throw_edge_crosses`). A region with several exits applies
  // it in the shrink that enforces single entry; a region with one exit that a
  // throw edge crosses is refused.
  bool region_try_with_handler{true};

  // Let a region take a cold loop.
  //
  // `ReducedControlFlowGraph` collapses each loop (strongly connected
  // component) into one node. Without this flag a region may take only nodes of
  // exactly one cfg block, so every cold loop of two or more blocks is refused
  // before anything else is considered. (A self-loop is a single block and
  // splits without this flag.)
  //
  // A region takes a node of several blocks whole only if it may take every
  // block in it, and its continuation then lies past the node. Under
  // `region_hot_loop_interior`, a node a region may not take whole is taken
  // block by block (see `RegionUnits`): a region may then take some blocks of
  // that loop without its cycle, and a cycle among those blocks, such as a cold
  // loop nested in a hot loop, only with this flag on. For a single-block node
  // this changes nothing.
  //
  // A loop entered at more than one block (an irreducible cycle) is never a
  // region's head: there is no single block for the split to start at. A region
  // entered elsewhere may still take such a loop whole, since none of its
  // entries is then a way into the region.
  bool region_cyclic{true};

  // Find cold regions inside a hot loop.
  //
  // The reduced CFG collapses each loop into one node, hot if any of its blocks
  // is hot. A loop with one cold branch, such as error handling on a hot path,
  // is then a single hot node, and nothing inside it is a candidate.
  //
  // Under this flag hotness is judged per cfg block rather than per node, and a
  // cold block of a hot loop can be a region's head. A loop that a region may
  // not take whole, hot or cold, is then taken block by block (see
  // `RegionUnits`).
  //
  // Taking part of a loop does not cut its cycle: the back edge stays in the
  // host, which calls the split on each iteration that enters the region. The
  // single-entry check is what makes this sound, not whole-node membership.
  bool region_hot_loop_interior{true};

  // Size floor for sub-floor suffix candidates: each suffix net gate lowers
  // both size floors of its kind to this value where it is lower.
  uint64_t min_suffix_sub_floor_split_size{80};

  // The suffix net gates apply on a compiled host only, because only there
  // does a split save compiled code; on an uncompiled host the gate does not
  // apply and a suffix keeps the size floors and the other checks. A gate that
  // applies lowers both size floors of its kind (what the split takes, what the
  // host keeps) to `min_suffix_sub_floor_split_size` where that is lower, so
  // that a candidate below its kind's floors can be split when its net saving
  // is positive.
  //
  // suffix_net_gate: the gate for hot-cold suffix splits, which the size
  // floors and the overhead ratio alone decide otherwise. Every hot-cold
  // suffix on a compiled host must have a positive net saving, so a split
  // whose arguments, launchpad and method cost more than it saves is refused.
  // A suffix split ends the host (its launchpad is `invoke; [move-result;]
  // return`), so the launchpad never jumps back into the host; see
  // `split_net_saving`.
  bool suffix_net_gate{false};

  // suffix_net_gate_cold: the gate for Cold suffix splits, those with no hot
  // predecessor. It is additive. A Cold split that `min_cold_split_size`
  // already admits is decided as without the gate, because that floor guards
  // inlining and compilability constraints the net saving does not model. A
  // cold tail that only the lowered floors admit is kept when its net saving
  // (`split_net_saving`) is positive.
  bool suffix_net_gate_cold{false};

  // ---- Net cost-model aggregates (tunable) ----------------------------------
  // Code-unit costs of the net cost model (`split_net_saving`,
  // SplitNetSaving.cpp) that no single instruction's size determines; a single
  // opcode costs its dex size where the model uses it. Unit tests build their
  // config from these defaults rather than from a refig, so a configuration
  // that departs from a default runs a cost model the suite does not check.
  //
  // Per split: its encoded method, method id, proto and name in the dex
  // tables, amortized.
  size_t net_cu_method_metadata{28};
  // Per argument the split takes. Its `load-param` lowers to no instruction;
  // what the argument costs around the invoke depends on register allocation.
  size_t net_cu_load_param{1};
  // Per argument register when the invoke needs the /range form (more than
  // five argument registers). Whether a register needs a move, and which form
  // it takes, depends on register allocation.
  size_t net_cu_range_spill_per_reg{1};
  // The weight W in net saving = W * (saved - added_ccuc) - dex_added. `saved`
  // is the compiled cold code a split takes out of the host, and `added_ccuc`
  // the compiled code its launchpad adds back. W is how many code units of DEX
  // growth a split may spend per code unit of compiled cold code it takes out.
  //
  // A DEX code unit is 2 bytes, so weighing OAT and DEX bytes equally breaks
  // even at W = (OAT bytes per compiled cold code unit) / 2. ART emits about
  // 11 OAT bytes per compiled code unit, hence about 5.5.
  float net_oat_weight{5.5f};

  // Refuses a configuration no run may use. Config is untrusted input, so the
  // checks run in opt builds too. Region capability rules apply only while
  // `enable_region_splitting` is on.
  void validate() const;
};

// The ways a region can return two or more values. Each packs the values into
// one array and has its own flag. With every flag off, a region returns at most
// one value.
enum class ArrayTier : uint8_t { Primitive, Object, Boxed, Wide };

struct ArrayTierFlag {
  ArrayTier tier;
  bool Config::* flag;
};

// The flag that turns on each kind of array return. Every check of a kind
// reads its flag through this table (`is_array_tier_enabled`).
inline constexpr auto kArrayTierFlags = std::to_array<ArrayTierFlag>({
    {ArrayTier::Primitive, &Config::region_multi_primitive_array},
    {ArrayTier::Object, &Config::region_multi_object_array},
    {ArrayTier::Boxed, &Config::region_multi_boxed_array},
    {ArrayTier::Wide, &Config::region_multi_wide_array},
});

inline bool is_array_tier_enabled(const Config& config, ArrayTier tier) {
  for (const auto& row : kArrayTierFlags) {
    if (row.tier == tier) {
      return config.*row.flag;
    }
  }
  not_reached();
}

inline bool is_any_array_tier_enabled(const Config& config) {
  return std::any_of(
      kArrayTierFlags.begin(), kArrayTierFlags.end(),
      [&](const ArrayTierFlag& row) { return config.*row.flag; });
}

// The most results a region may return to its host: one when no array return
// is enabled, else `max_region_outputs`, which `validate` requires to be at
// least 2.
inline size_t max_marshalable_live_outs(const Config& config) {
  return is_any_array_tier_enabled(config) ? config.max_region_outputs : 1;
}

inline void Config::validate() const {
  // The weight multiplies every net saving: an infinite one makes them NaN or
  // infinite and breaks the ranking.
  always_assert_log(std::isfinite(net_oat_weight) && net_oat_weight > 0,
                    "net_oat_weight must be finite and positive, got %f",
                    static_cast<double>(net_oat_weight));
  if (!enable_region_splitting) {
    return;
  }
  always_assert_log(
      !region_aggregation_different_rejoin || region_aggregation,
      "region_aggregation_different_rejoin requires region_aggregation");
  always_assert_log(max_region_outputs >= 2 ||
                        !is_any_array_tier_enabled(*this),
                    "an array return needs max_region_outputs >= 2, got %u",
                    max_region_outputs);
  always_assert_log(!region_multiple_exits || max_region_exits >= 2,
                    "region_multiple_exits needs max_region_exits >= 2, "
                    "got %u",
                    max_region_exits);
}

} // namespace method_splitting_impl
