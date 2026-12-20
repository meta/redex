/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

/*
 * MethodSplittingPass splits large methods, relocating suffixes and cold
 * regions into separate helper methods. This entry point binds config and
 * emits metrics; the splitting machinery lives in MethodSplitter.
 */
#include "MethodSplittingPass.h"

#include <string>

#include "BaselineProfile.h"
#include "ConfigFiles.h"
#include "DexUtil.h"
#include "MethodSplitter.h"
#include "PassManager.h"
#include "Show.h"
#include "Trace.h"

using namespace method_splitting_impl;

void MethodSplittingPass::bind_config() {
  bind("split_clinits", m_config.split_clinits, m_config.split_clinits,
       "Whether to consider splitting clinits");
  bind("split_block_size", m_config.split_block_size, m_config.split_block_size,
       "Splits blocks so that no block has more opcodes than this size");
  bind("min_original_size", m_config.min_original_size,
       m_config.min_original_size,
       "Minimum size of any method to consider splitting");
  bind("min_original_size_hot_method", m_config.min_original_size_hot_method,
       m_config.min_original_size_hot_method,
       "Minimum size of a hot method to consider splitting");
  bind("min_original_size_too_large_for_inlining",
       m_config.min_original_size_too_large_for_inlining,
       m_config.min_original_size_too_large_for_inlining,
       "Minimum size of method to consider splitting when too large for "
       "inlining");
  bind("min_hot_split_size", m_config.min_hot_split_size,
       m_config.min_hot_split_size, "Minimum size of split-out hot code");
  bind("min_hot_cold_split_size", m_config.min_hot_cold_split_size,
       m_config.min_hot_cold_split_size,
       "Minimum size of split-out code with transition from hot to cold");
  bind("min_cold_split_size", m_config.min_cold_split_size,
       m_config.min_cold_split_size, "Minimum size of split-out code code");
  bind("huge_threshold", m_config.huge_threshold, m_config.huge_threshold,
       "Threshold for a method to be considered huge to activate "
       "max_huge_overhead_ratio");
  bind("max_overhead_ratio", m_config.max_overhead_ratio,
       m_config.max_overhead_ratio,
       "Maximum ratio of combined split and remaining code size vs "
       "original code size");
  bind("max_hot_overhead_ratio", m_config.max_hot_overhead_ratio,
       m_config.max_hot_overhead_ratio,
       "Maximum ratio of combined split and remaining code size vs "
       "original code size for hot methods");
  bind("max_huge_overhead_ratio", m_config.max_huge_overhead_ratio,
       m_config.max_huge_overhead_ratio,
       "Maximum ratio of combined split and remaining code size vs "
       "original code size for huge methods");
  bind("max_live_in", m_config.max_live_in, m_config.max_live_in,
       "Maximum number of live-in registers");
  bind("max_iteration", m_config.max_iteration, m_config.max_iteration,
       "Maximum number of top-level iterations");
  bind("fix_new_hot_split_registration",
       m_config.fix_new_hot_split_registration,
       m_config.fix_new_hot_split_registration,
       "Register a newly created Hot split in the hot-method set, so later "
       "iterations treat it as the compiled host it actually is. Fixes a "
       "no-op insert of the root method. Off by default.");
  bind("excluded_prefices", m_config.excluded_prefices,
       m_config.excluded_prefices,
       "Skips methods whose deobfuscated name starts with any listed "
       "prefix. Use a full signature such as "
       "`Lcom/example/Foo;.bar:(I)V` for one overload, or a prefix such "
       "as `Lcom/example/` for a whole package.");
  bind("enable_region_splitting", m_config.enable_region_splitting,
       m_config.enable_region_splitting,
       "Master switch for cold-region outlining. A region is split only when "
       "its predicted net saving is positive.");
  // Net cost-model aggregates (see MethodSplittingConfig). The knobs exist so
  // the defaults can be swept without a recompile.
  auto bind_cu = [&](const char* name, size_t& field) {
    bind(name, field, field,
         "Net cost-model code-unit cost (see MethodSplittingConfig).");
  };
  bind_cu("net_cu_load_param", m_config.net_cu_load_param);
  bind_cu("net_cu_method_metadata", m_config.net_cu_method_metadata);
  bind_cu("net_cu_range_spill_per_reg", m_config.net_cu_range_spill_per_reg);
  bind("net_oat_weight", m_config.net_oat_weight, m_config.net_oat_weight,
       "Weight W in net saving = W * (compiled code moved out - compiled code "
       "the launchpad adds back) - DEX code added. W is the number of DEX code "
       "units a split may spend per compiled code unit it moves out. The "
       "default is about 5.5, because ART emits about 11 OAT bytes per "
       "compiled code unit and a DEX code unit is 2 bytes.");
  bind("min_region_evicted_code_units",
       m_config.min_region_evicted_code_units,
       m_config.min_region_evicted_code_units,
       "Size floor of a region split: the code units it takes out of the "
       "host.");
  bind("min_region_remaining_code_units",
       m_config.min_region_remaining_code_units,
       m_config.min_region_remaining_code_units,
       "The code units a host must keep for a region to be split out of it.");
  bind("region_wide_result", m_config.region_wide_result,
       m_config.region_wide_result,
       "Let a region return one long or double value (return-wide in the "
       "split, move-result-wide at the launchpad).");
  bind("region_aggregation", m_config.region_aggregation,
       m_config.region_aggregation,
       "Also consider cold switch cases that share the switch and the rejoin, "
       "and return at most one value, as one region whose split dispatches on "
       "a copy of the switch; it competes with the single regions.");
  bind("region_aggregation_different_rejoin",
       m_config.region_aggregation_different_rejoin,
       m_config.region_aggregation_different_rejoin,
       "Also group cold switch cases that share the switch but not the rejoin, "
       "each case returning to its own rejoin through its own launchpad. Only "
       "for cases that return no value. Requires region_aggregation.");
  bind("region_multi_primitive_array", m_config.region_multi_primitive_array,
       m_config.region_multi_primitive_array,
       "Let a region return two or more int values in an int[], or two or more "
       "float values in a float[].");
  bind("region_multi_object_array", m_config.region_multi_object_array,
       m_config.region_multi_object_array,
       "Let a region return two or more object values in an Object[], cast "
       "back to their types at the launchpad. The net saving charges the "
       "casts.");
  bind("region_multi_boxed_array", m_config.region_multi_boxed_array,
       m_config.region_multi_boxed_array,
       "Let a region return two or more non-wide values that no int[], float[] "
       "or plain Object[] can carry (mixed kinds, or boolean, byte, char or "
       "short values) in an Object[], boxing each primitive and unboxing it at "
       "the launchpad. The net saving charges the boxing, unboxing and casts.");
  bind("region_multi_wide_array", m_config.region_multi_wide_array,
       m_config.region_multi_wide_array,
       "Let a region return two or more long values in a long[], or two or "
       "more double values in a double[].");
  bind("max_region_outputs", m_config.max_region_outputs,
       m_config.max_region_outputs,
       "The most values a region may return in an array. At least 2 while any "
       "array return is on.");
  bind("region_multiple_exits", m_config.region_multiple_exits,
       m_config.region_multiple_exits,
       "Split a cold region that leaves to two or more blocks: the split "
       "returns which exit it took, and the launchpad branches on it. Only for "
       "regions that return no value.");
  bind("max_region_exits", m_config.max_region_exits, m_config.max_region_exits,
       "The most continuations a multi-exit region may have. At least 2 while "
       "region_multiple_exits is on.");
  bind("region_try_with_handler", m_config.region_try_with_handler,
       m_config.region_try_with_handler,
       "Let a region hold cold code inside a `try` when the handler it throws "
       "to comes out with it. A throw edge may not cross the region boundary; "
       "one with both ends inside the region stays inside the split.");
  bind("region_cyclic", m_config.region_cyclic, m_config.region_cyclic,
       "Let a region take a cold loop, whole, when every block of the loop may "
       "be part of a region. A loop with more than one entry is never a seed, "
       "but a region entered elsewhere may take it whole.");
  bind("region_hot_loop_interior", m_config.region_hot_loop_interior,
       m_config.region_hot_loop_interior,
       "Find cold regions inside hot loops by judging hotness per block "
       "instead of per loop (a loop counts as hot when any of its blocks is). "
       "A cold loop with a block no region may take is also split block by "
       "block.");
  bind(
      "min_suffix_sub_floor_split_size",
      m_config.min_suffix_sub_floor_split_size,
      m_config.min_suffix_sub_floor_split_size,
      "Size floor for sub-floor suffix candidates: each suffix net gate lowers "
      "both size floors of its kind to this value where it is lower.");
  bind("suffix_net_gate", m_config.suffix_net_gate, m_config.suffix_net_gate,
       "On a compiled host, decide hot-cold suffix splits by their net saving "
       "and refuse those that do not pay; without the gate, size floors and an "
       "overhead ratio alone decide them. The gate also lowers both their size "
       "floors to min_suffix_sub_floor_split_size.");
  bind("suffix_net_gate_cold", m_config.suffix_net_gate_cold,
       m_config.suffix_net_gate_cold,
       "On a compiled host, lower both size floors of cold suffix splits to "
       "min_suffix_sub_floor_split_size. A cold tail that only these lower "
       "floors admit is kept only when the net cost model says it pays. Cold "
       "splits the legacy floors admit are untouched.");

  after_configuration([this] { m_config.validate(); });
}

namespace method_splitting_impl {

void FateCounters::export_metrics(PassManager& mgr) const {
  const std::string prefix = kind == SplitKind::Region ? "region_" : "suffix_";
  mgr.set_metric(prefix + "candidates", candidates.load());
  for (const auto& [fate, fate_name] : kCandidateFateNames) {
    if (!can_reach(kind, fate)) {
      continue;
    }
    const auto i = static_cast<size_t>(fate);
    const auto name = prefix + std::string(fate_name);
    mgr.set_metric(name, n[i].load());
    mgr.set_metric(name + "_code_units", code_units[i].load());
  }
}

void Stats::export_metrics(PassManager& mgr) const {
  mgr.set_metric("split_count", added_methods.size());
  mgr.set_metric("split_count_simple", split_count_simple.load());
  mgr.set_metric("split_count_switches", split_count_switches.load());
  mgr.set_metric("split_count_switch_cases", split_count_switch_cases.load());
  mgr.set_metric("hot_split_count", hot_split_count.load());
  mgr.set_metric("hot_cold_split_count", hot_cold_split_count.load());
  mgr.set_metric("cold_split_count", cold_split_count.load());
  mgr.set_metric("dex_limits_hit", dex_limits_hit.load());
  mgr.set_metric("added_code_size", added_code_size.load());
  mgr.set_metric("split_code_size", split_code_size.load());
  mgr.set_metric("kept_large_packed_switches",
                 kept_large_packed_switches.load());
  mgr.set_metric("destroyed_large_packed_switches",
                 destroyed_large_packed_switches.load());
  mgr.set_metric("created_large_sparse_switches",
                 created_large_sparse_switches.load());
  mgr.set_metric("excluded_methods", excluded_methods.load());
  mgr.set_metric("iterations", iterations);
  suffix_fates.export_metrics(mgr);
  region_fates.export_metrics(mgr);
  mgr.set_metric("suffix_sub_floor_emitted", suffix_sub_floor_emitted.load());
  mgr.set_metric("region_emitted_dup_code_units",
                 region_emitted_dup_code_units.load());
  mgr.set_metric("region_multi_exit_candidates",
                 region_multi_exit_candidates.load());
  mgr.set_metric("region_multi_exit_emitted", region_multi_exit_emitted.load());
  mgr.set_metric("region_multi_exit_refused_too_many_exits",
                 region_multi_exit_refused_too_many_exits.load());
  mgr.set_metric("region_multi_exit_refused_illegal_exit",
                 region_multi_exit_refused_illegal_exit.load());
  mgr.set_metric("region_multi_exit_refused_cycle",
                 region_multi_exit_refused_cycle.load());
  mgr.set_metric("region_multi_exit_refused_live_out",
                 region_multi_exit_refused_live_out.load());
  mgr.set_metric("region_emitted_predicted_saved",
                 region_emitted_predicted_saved.load());
  mgr.set_metric("region_emitted_predicted_added_ccuc",
                 region_emitted_predicted_added_ccuc.load());
  mgr.set_metric("region_emitted_predicted_dex_added",
                 region_emitted_predicted_dex_added.load());
}

} // namespace method_splitting_impl

namespace {

// The pass's metrics: the splitter's, and what the pass derived from its
// result.
void export_metrics(PassManager& mgr,
                    const Stats& stats,
                    size_t new_hot_split_methods,
                    size_t derived_method_profile_stats,
                    const InsertOnlyConcurrentMap<DexMethod*, size_t>&
                        splittable_no_optimizations_methods) {
  stats.export_metrics(mgr);
  mgr.set_metric("new_hot_split_methods", new_hot_split_methods);
  mgr.set_metric("derived_method_profile_stats", derived_method_profile_stats);
  for (auto [method, size] :
       UnorderedIterable(splittable_no_optimizations_methods)) {
    mgr.set_metric("no_optimizations_" + show_deobfuscated(method), size);
  }
}

} // namespace

void MethodSplittingPass::run_pass(DexStoresVector& stores,
                                   ConfigFiles& conf,
                                   PassManager& mgr) {
  auto scope = build_class_scope(stores);
  auto baseline_profile = baseline_profiles::get_default_baseline_profile(
      scope, conf,
      baseline_profiles::get_dex2oat_model(conf, mgr.regalloc_has_run()));
  InsertOnlyConcurrentSet<const DexMethod*> concurrent_hot_methods;
  for (auto&& [method, flags] : UnorderedIterable(baseline_profile.methods)) {
    if (flags.hot) {
      concurrent_hot_methods.insert_unsafe(method);
    }
  }

  auto name_infix = "$" + std::to_string(m_iteration) + "$";
  Stats stats;
  InsertOnlyConcurrentMap<DexMethod*, DexMethod*>
      concurrent_new_hot_split_methods;
  InsertOnlyConcurrentMap<DexMethod*, size_t>
      concurrent_splittable_no_optimizations_methods;
  auto env = make_split_environment(stores, conf, mgr, name());
  split_methods_in_stores(stores, env, m_config, &stats, name_infix,
                          &concurrent_hot_methods,
                          &concurrent_new_hot_split_methods,
                          &concurrent_splittable_no_optimizations_methods);

  auto derived_method_profile_stats = derive_hot_split_profiles(
      conf.get_method_profiles(), concurrent_new_hot_split_methods);

  export_metrics(mgr, stats, concurrent_new_hot_split_methods.size(),
                 derived_method_profile_stats,
                 concurrent_splittable_no_optimizations_methods);
  TRACE(MS, 1, "Split out %zu methods", stats.added_methods.size());
  m_iteration++;
}

static MethodSplittingPass s_pass;
