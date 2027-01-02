/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "InterDexPass.h"

#include <vector>

#include "ConfigFiles.h"
#include "Debug.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "InitClassesWithSideEffects.h"
#include "InterDexPassMetrics.h"
#include "JsonWrapper.h"
#include "PassManager.h"
#include "Show.h"
#include "Trace.h"
#include "WorkQueue.h"

namespace {

/**
 * Generated stores need to be added to the root store.
 * We achieve this, by adding all the dexes from those stores after the root
 * store.
 */
void treat_generated_stores(DexStoresVector& stores,
                            interdex::InterDex* interdex) {
  std::erase_if(stores, [&](auto& s) {
    if (s.is_generated()) {
      interdex->add_dexes_from_store(s);
      return true;
    }
    return false;
  });
}

} // namespace

namespace interdex {

void InterDexPass::bind_config() {
  bind("static_prune", false, m_static_prune,
       "With `order_interdex` on, renamable cold-start list classes that "
       "no other kept list class references lose their place in the "
       "startup order and are not marked performance-sensitive; nothing "
       "is deleted.");
  bind("emit_canaries", true, m_emit_canaries,
       "Adds numbered marker classes such as `secondary.dex01.Canary` so "
       "a multidex loader can identify dex files. If Redex writes a "
       "`dex_manifest.txt` asset, it lists the dexes that got a marker.");
  bind("normal_primary_dex", true, m_normal_primary_dex,
       "Whether or not classes.dex is \"normal\" and treated like any other "
       "dex file. Set this to false when supporting Android 4.");
  bind("order_interdex", true, m_order_interdex,
       "When false, InterDex stops packing multiple dexes in "
       "startup-list order. Eligible listed classes still get a "
       "performance-sensitive mark and keep their relative order within "
       "each dex. A separately preserved primary dex can still use the "
       "list for sorting.");
  bind("keep_primary_order", true, m_keep_primary_order,
       "With `normal_primary_dex`, puts the input primary dex classes at "
       "the front of the cold-start list in their original order, if "
       "there is a list to order. Leave this on when "
       "`normal_primary_dex` is off.");
  always_assert_log(m_keep_primary_order || m_normal_primary_dex,
                    "We always need to respect primary dex order if we treat "
                    "the primary dex as a special dex.");
  bind("linear_alloc_limit",
       static_cast<int64_t>(11600 * 1024),
       m_linear_alloc_limit,
       "Per-dex budget in bytes for estimated Dalvik LinearAlloc use. "
       "Lowering it can make InterDex start new dexes sooner. "
       "`InterDexReshufflePass` uses it as its starting budget.");

  bind("reserved_frefs", 0, m_reserve_refs.frefs,
       "A relief valve for field refs within each dex in case a legacy "
       "optimization introduces a new field reference without declaring it "
       "explicitly to the InterDex pass");
  bind("reserved_trefs", 0, m_reserve_refs.trefs,
       "A relief valve for type refs within each dex in case a legacy "
       "optimization introduces a new type reference without declaring it "
       "explicitly to the InterDex pass");
  bind("reserved_mrefs", 0, m_reserve_refs.mrefs,
       "A relief valve for methods refs within each dex in case a legacy "
       "optimization introduces a new method reference without declaring it "
       "explicitly to the InterDex pass");

  bind("minimize_cross_dex_refs", false, m_minimize_cross_dex_refs,
       "When enabled, reorders classes across dex files to minimize "
       "cross-dex references (method, field, type, and string refs shared "
       "across multiple dex files). This is a heuristic optimization that "
       "is sensitive to small input changes -- minor code changes can cause "
       "substantially different class orderings, introducing significant "
       "variance in compressed APK size. The stablesize build flavor "
       "disables this option to produce stable, comparable size "
       "measurements for BSB (Build Size Bot) checks.");
  bind("minimize_cross_dex_refs_method_ref_weight",
       m_minimize_cross_dex_refs_config.method_ref_weight,
       m_minimize_cross_dex_refs_config.method_ref_weight,
       "With `minimize_cross_dex_refs`, raising this weight makes "
       "reusing method references already in a dex and avoiding new "
       "method references count more when choosing the next class.");
  bind("minimize_cross_dex_refs_field_ref_weight",
       m_minimize_cross_dex_refs_config.field_ref_weight,
       m_minimize_cross_dex_refs_config.field_ref_weight,
       "With `minimize_cross_dex_refs`, raising this weight makes "
       "reusing field references already in a dex and avoiding new field "
       "references count more when choosing the next class.");
  bind("minimize_cross_dex_refs_type_ref_weight",
       m_minimize_cross_dex_refs_config.type_ref_weight,
       m_minimize_cross_dex_refs_config.type_ref_weight,
       "With `minimize_cross_dex_refs`, raising this weight makes "
       "reusing type references already in a dex and avoiding new type "
       "references count more when choosing the next class.");
  bind("minimize_cross_dex_refs_large_string_ref_weight",
       m_minimize_cross_dex_refs_config.large_string_ref_weight,
       m_minimize_cross_dex_refs_config.large_string_ref_weight,
       "With `minimize_cross_dex_refs`, a higher weight makes Redex give "
       "more priority to reusing string references already in the dex "
       "and avoiding new ones. This applies to strings longer than "
       "`minimize_cross_dex_refs_min_large_string_size` UTF-16 code "
       "units.");
  bind("minimize_cross_dex_refs_small_string_ref_weight",
       m_minimize_cross_dex_refs_config.small_string_ref_weight,
       m_minimize_cross_dex_refs_config.small_string_ref_weight,
       "With `minimize_cross_dex_refs`, a higher weight makes Redex give "
       "more priority to reusing string references already in the dex "
       "and avoiding new ones. This applies to strings no longer than "
       "`minimize_cross_dex_refs_min_large_string_size` UTF-16 code "
       "units.");
  bind("minimize_cross_dex_refs_min_large_string_size",
       m_minimize_cross_dex_refs_config.min_large_string_size,
       m_minimize_cross_dex_refs_config.min_large_string_size,
       "In cross-dex reference minimization, strings longer than this "
       "many UTF-16 code units use the `*_large_string_*` weights; the "
       "rest use the `*_small_string_*` weights. This cutoff has no "
       "effect if the matching large and small weights are equal.");
  bind("minimize_cross_dex_refs_method_seed_weight",
       m_minimize_cross_dex_refs_config.method_seed_weight,
       m_minimize_cross_dex_refs_config.method_seed_weight,
       "With `minimize_cross_dex_refs`, a higher value makes classes "
       "with more method references stronger candidates to start a dex. "
       "Redex skips references found in only one class or in very many "
       "classes.");
  bind("minimize_cross_dex_refs_field_seed_weight",
       m_minimize_cross_dex_refs_config.field_seed_weight,
       m_minimize_cross_dex_refs_config.field_seed_weight,
       "With `minimize_cross_dex_refs`, a higher value makes classes "
       "with more field references stronger candidates to start a dex. "
       "Redex skips references found in only one class or in very many "
       "classes.");
  bind("minimize_cross_dex_refs_type_seed_weight",
       m_minimize_cross_dex_refs_config.type_seed_weight,
       m_minimize_cross_dex_refs_config.type_seed_weight,
       "With `minimize_cross_dex_refs`, a higher value makes classes "
       "with more type references stronger candidates to start a dex. "
       "Redex skips references found in only one class or in very many "
       "classes.");
  bind("minimize_cross_dex_refs_large_string_seed_weight",
       m_minimize_cross_dex_refs_config.large_string_seed_weight,
       m_minimize_cross_dex_refs_config.large_string_seed_weight,
       "With `minimize_cross_dex_refs`, a higher value makes classes "
       "with more references for strings longer than "
       "`minimize_cross_dex_refs_min_large_string_size` UTF-16 code "
       "units stronger candidates to start a dex. Redex skips references "
       "found in only one class or in very many classes.");
  bind("minimize_cross_dex_refs_small_string_seed_weight",
       m_minimize_cross_dex_refs_config.small_string_seed_weight,
       m_minimize_cross_dex_refs_config.small_string_seed_weight,
       "With `minimize_cross_dex_refs`, a higher value makes classes "
       "with more references for strings at or below "
       "`minimize_cross_dex_refs_min_large_string_size` UTF-16 code "
       "units stronger candidates to start a dex. Redex skips references "
       "found in only one class or in very many classes.");
  bind("minimize_cross_dex_refs_emit_json", false,
       m_minimize_cross_dex_refs_config.emit_json,
       "Writes `interdex-cross-ref-minimization.json` for offline layout "
       "analysis. With `minimize_cross_dex_refs` enabled, the report "
       "includes sampled classes and their references, method, field and "
       "type limits, and the resulting dex groups for the layout search.");
  bind("minimize_cross_dex_refs_explore_alternatives", 1,
       m_minimize_cross_dex_refs_explore_alternatives,
       "With `minimize_cross_dex_refs`, values above 1 try up to that "
       "many starting classes in parallel for each dex the optimizer "
       "fills. Redex keeps the trial that leaves the remaining classes "
       "easiest to group. Use 1 or less for a single greedy layout; more "
       "trials cost more build work.");

  bind("fill_last_coldstart_dex", m_fill_last_coldstart_dex,
       m_fill_last_coldstart_dex,
       "When the cold-start list contains more than one dex end marker, "
       "the last one (which ends the cold-start set) no longer closes "
       "the current dex; that dex keeps taking the list's following "
       "classes until it is full or the list ends, wasting less space. "
       "With a single end marker this has no effect.");

  bind("can_touch_coldstart_cls", false, m_can_touch_coldstart_cls);
  bind("can_touch_coldstart_extended_cls", false,
       m_can_touch_coldstart_extended_cls);
  bind("expect_order_list", false, m_expect_order_list,
       "Fails the build if InterDex ends up with no startup-order "
       "entries for the main store. Recognized layout markers count as "
       "entries even when no classes match.");

  bind("transitively_close_interdex_order", m_transitively_close_interdex_order,
       m_transitively_close_interdex_order,
       "Adds in-app superclasses and interfaces before the cold-start "
       "list entries that depend on them, without repeating classes "
       "later in the list. It leaves the input primary dex out of this "
       "expansion.");

  bind("reorder_dynamically_dead_classes", false,
       m_reorder_dynamically_dead_classes);

  bind("exclude_baseline_profile_classes", false,
       m_exclude_baseline_profile_classes,
       "With `order_interdex` enabled, classes selected by the default "
       "baseline profile settings are taken out of the startup layout "
       "order but still marked as performance-sensitive. This lets the "
       "startup list prioritize classes not selected by those settings.");

  bind("move_coldstart_classes", false, m_move_coldstart_classes,
       "Uses `class_frequencies` to take classes out of startup-list "
       "order when they appear more often in another interaction. Only "
       "applies with `order_interdex` and needs frequency data for "
       "`ColdStart`.");

  bind("min_betamap_move_threshold", 0, m_min_betamap_move_threshold,
       "With `move_coldstart_classes`, a class in the startup or "
       "background section can move only if it appears more often in its "
       "destination and its frequency there is above this percentage.");

  bind("max_betamap_move_threshold", 0, m_max_betamap_move_threshold,
       "With `move_coldstart_classes`, this percentage caps how often a "
       "class can appear at startup and still be moved out of the "
       "startup section. Zero prevents moves out of that section. For "
       "moves between non-startup, non-background sections, the "
       "destination frequency must instead exceed this value.");

  bind("stable_partitions", 0, m_stable_partitions,
       "For the unordered classes, how many dexes they should be distributed "
       "over in a stable manner, or 0 if stability is not desired");

  after_configuration([this] {
    always_assert(m_stable_partitions >= 0);
    always_assert(m_stable_partitions < (int64_t)MAX_DEX_NUM);
    always_assert((m_stable_partitions == 0) || !m_minimize_cross_dex_refs);
  });

  trait(Traits::Pass::unique, true);
}

void InterDexPass::run_pass(
    const Scope& original_scope,
    const XStoreRefs& xstore_refs,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    DexStoresVector& stores,
    DexClassesVector& dexen,
    std::vector<std::unique_ptr<InterDexPassPlugin>>& plugins,
    ConfigFiles& conf,
    PassManager& mgr,
    const ReserveRefsInfo& refs_info,
    ClassReferencesCache& cache) {
  mgr.set_metric(METRIC_LINEAR_ALLOC_LIMIT, m_linear_alloc_limit);
  mgr.set_metric(METRIC_EMIT_CANARIES, static_cast<int64_t>(m_emit_canaries));
  mgr.set_metric(METRIC_ORDER_INTERDEX, static_cast<int64_t>(m_order_interdex));

  // Reflect configuration in stats.
  mgr.set_metric("config.normal_primary_dex",
                 static_cast<int64_t>(m_normal_primary_dex));
  mgr.set_metric("config.static_prune", static_cast<int64_t>(m_static_prune));
  mgr.set_metric("config.keep_primary_order",
                 static_cast<int64_t>(m_keep_primary_order));
  mgr.set_metric("config.can_touch_coldstart_cls",
                 static_cast<int64_t>(m_can_touch_coldstart_cls));
  mgr.set_metric("config.can_touch_coldstart_extended_cls",
                 static_cast<int64_t>(m_can_touch_coldstart_extended_cls));
  mgr.set_metric("config.minimize_cross_dex_refs",
                 static_cast<int64_t>(m_minimize_cross_dex_refs));
  mgr.set_metric("config.minimize_cross_dex_refs_explore_alternatives",
                 m_minimize_cross_dex_refs_explore_alternatives);
  mgr.set_metric("config.transitively_close_interdex_order",
                 static_cast<int64_t>(m_transitively_close_interdex_order));

  bool force_single_dex = conf.get_json_config().get("force_single_dex", false);
  mgr.set_metric("config.force_single_dex",
                 static_cast<int64_t>(force_single_dex));

  InterDex interdex(
      original_scope, dexen, mgr.asset_manager(), conf, plugins,
      m_linear_alloc_limit, m_static_prune, m_normal_primary_dex,
      m_keep_primary_order, force_single_dex, m_order_interdex, m_emit_canaries,
      m_minimize_cross_dex_refs, m_fill_last_coldstart_dex,
      m_reorder_dynamically_dead_classes, m_minimize_cross_dex_refs_config,
      refs_info, &xstore_refs, mgr.get_redex_options().min_sdk,
      init_classes_with_side_effects, m_transitively_close_interdex_order,
      m_minimize_cross_dex_refs_explore_alternatives, cache,
      m_exclude_baseline_profile_classes,
      conf.get_default_baseline_profile_config(), m_move_coldstart_classes,
      m_min_betamap_move_threshold, m_max_betamap_move_threshold,
      m_stable_partitions);

  if (m_expect_order_list) {
    always_assert_log(
        !interdex.get_interdex_types().empty(),
        "Either no betamap was provided, or an empty list was passed in. FIX!");
  }

  interdex.run();
  treat_generated_stores(stores, &interdex);
  dexen = interdex.take_outdex();

  mgr.set_metric("root_store.dexes", dexen.size());
  redex_assert(dexen.size() == interdex.get_dex_info().size());

  for (size_t i = 0; i != dexen.size(); ++i) {
    std::string key_prefix = "root_store.dexes." + std::to_string(i) + ".";
    mgr.set_metric(key_prefix + "classes", dexen[i].size());
    const auto& info = interdex.get_dex_info()[i];
    mgr.set_metric(key_prefix + "primary", static_cast<int64_t>(info.primary));
    mgr.set_metric(key_prefix + "coldstart",
                   static_cast<int64_t>(info.coldstart));
    mgr.set_metric(key_prefix + "extended",
                   static_cast<int64_t>(info.extended));
    mgr.set_metric(key_prefix + "scroll", static_cast<int64_t>(info.scroll));
    mgr.set_metric(key_prefix + "background",
                   static_cast<int64_t>(info.background));
    mgr.set_metric(key_prefix + "betamap_ordered",
                   static_cast<int64_t>(info.betamap_ordered));
    mgr.set_metric(key_prefix + "class_freqs_moved_classes",
                   info.class_freqs_moved_classes);
    size_t hash{0};
    for (auto* cls : dexen[i]) {
      boost::hash_combine(hash, cls->get_name()->str());
    }
    mgr.set_metric(key_prefix + "class_names_hash", hash);
  }

  auto final_scope = build_class_scope(stores);
  for (const auto& plugin : plugins) {
    plugin->cleanup(final_scope, mgr);
  }
  mgr.set_metric(METRIC_COLD_START_SET_DEX_COUNT,
                 interdex.get_num_cold_start_set_dexes());

  mgr.set_metric("transitive_added", interdex.get_transitive_closure_added());
  mgr.set_metric("transitive_moved", interdex.get_transitive_closure_moved());

  plugins.clear();

  const auto& cross_dex_ref_minimizer_stats =
      interdex.get_cross_dex_ref_minimizer_stats();
  mgr.set_metric(METRIC_REORDER_CLASSES, cross_dex_ref_minimizer_stats.classes);
  mgr.set_metric(METRIC_REORDER_RESETS, cross_dex_ref_minimizer_stats.resets);
  mgr.set_metric(METRIC_REORDER_REPRIORITIZATIONS,
                 cross_dex_ref_minimizer_stats.reprioritizations);
  const auto& seed_classes = cross_dex_ref_minimizer_stats.seed_classes;
  for (size_t i = 0; i < seed_classes.size(); ++i) {
    const auto& p = seed_classes.at(i);
    std::string metric =
        METRIC_REORDER_CLASSES_SEEDS + std::to_string(i) + "_" + SHOW(p.first);
    mgr.set_metric(metric, p.second);
  }

  mgr.set_metric(METRIC_CURRENT_CLASSES_WHEN_EMITTING_REMAINING,
                 interdex.get_current_classes_when_emitting_remaining());

  const auto& over = interdex.get_overflow_stats();
  mgr.set_metric("num_overflows.linear_alloc", over.linear_alloc_overflow);
  mgr.set_metric("num_overflows.method_refs", over.method_refs_overflow);
  mgr.set_metric("num_overflows.field_refs", over.field_refs_overflow);
  mgr.set_metric("num_overflows.type_refs", over.type_refs_overflow);

  if (m_reorder_dynamically_dead_classes && !force_single_dex) {
    // If dynamically_dead_classes have been reordered, i.e., emitting to the
    // last few dexes, record those dexes full of dynamically_dead_classes, by
    // root-store dex index, for InterDexReshufflePass to leave alone. Nothing
    // updates the record: see get_dynamically_dead_dexes for how long it
    // holds.
    auto& root_store = stores.at(0);
    auto& root_dexen = root_store.get_dexen();
    for (size_t dex_index = 1; dex_index < root_dexen.size(); dex_index++) {
      auto& dex = root_dexen.at(dex_index);
      bool not_dynamically_dead = false;
      for (auto* cls : dex) {
        if (is_canary(cls)) {
          continue;
        }
        if (!cls->is_dynamically_dead()) {
          not_dynamically_dead = true;
          break;
        }
      }
      if (!not_dynamically_dead) {
        m_dynamically_dead_dexes.emplace(dex_index);
        TRACE(IDEX, 2, "Dex %zu is dynamically_dead_dex\n", dex_index);
      }
    }
  }
}

void InterDexPass::run_pass_on_nonroot_store(
    const Scope& original_scope,
    const XStoreRefs& xstore_refs,
    const init_classes::InitClassesWithSideEffects&
        init_classes_with_side_effects,
    DexClassesVector& dexen,
    ConfigFiles& conf,
    PassManager& mgr,
    const ReserveRefsInfo& refs_info,
    ClassReferencesCache& cache) {
  // Setup default configs for non-root store
  // For now, no plugins configured for non-root stores to run.
  std::vector<std::unique_ptr<InterDexPassPlugin>> plugins;

  // Cross dex ref minimizers are disabled for non-root stores
  // TODO: Make this logic cleaner when these features get enabled for non-root
  //       stores. Would also need to clean up after it.
  cross_dex_ref_minimizer::CrossDexRefMinimizerConfig cross_dex_refs_config;

  // Initialize interdex and run for nonroot store
  InterDex interdex(
      original_scope, dexen, mgr.asset_manager(), conf, plugins,
      m_linear_alloc_limit, m_static_prune, m_normal_primary_dex,
      m_keep_primary_order, false /* force single dex */, m_order_interdex,
      false /* emit canaries */, false /* minimize_cross_dex_refs */,
      /* fill_last_coldstart_dex=*/false,
      /* reorder_dynamically_dead_classes =*/false, cross_dex_refs_config,
      refs_info, &xstore_refs, mgr.get_redex_options().min_sdk,
      init_classes_with_side_effects, m_transitively_close_interdex_order,
      m_minimize_cross_dex_refs_explore_alternatives, cache,
      m_exclude_baseline_profile_classes,
      conf.get_default_baseline_profile_config(), m_move_coldstart_classes,
      m_min_betamap_move_threshold, m_max_betamap_move_threshold,
      m_stable_partitions,
      /* is_root_store */ false);

  interdex.run_on_nonroot_store();

  dexen = interdex.take_outdex();
}

void InterDexPass::run_pass(DexStoresVector& stores,
                            ConfigFiles& conf,
                            PassManager& mgr) {
  Scope original_scope = build_class_scope(stores);

  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      original_scope, conf.create_init_class_insns());
  XStoreRefs xstore_refs(stores, conf.normal_primary_dex());

  // Setup all external plugins.
  InterDexRegistry* registry = dynamic_cast<InterDexRegistry*>(
      PluginRegistry::get().pass_registry(INTERDEX_PASS_NAME));
  auto plugins = registry->create_plugins();

  for (const auto& plugin : plugins) {
    plugin->configure(original_scope, conf);
  }

  ReserveRefsInfo refs_info = m_reserve_refs;
  refs_info += mgr.get_reserved_refs();

  // Plugins only run on the root store, so their reservations would be dead
  // weight in every other store's dexes.
  ReserveRefsInfo root_refs_info = refs_info;
  for (const auto& plugin : plugins) {
    root_refs_info += plugin->get_reserve_refs();
  }

  // Publish only what InterDex's own options reserve, which no pass releases.
  // `PassManager::get_reserved_refs()` has what other passes reserve, for as
  // long as they hold it. The plugins' cleanup() spends their share -- as real
  // methods and types in the emitted dexes -- before InterDex returns, so
  // counting it as reserved would charge those refs twice to a later pass.
  mgr.set_metric(METRIC_RESERVED_FREFS, m_reserve_refs.frefs);
  mgr.set_metric(METRIC_RESERVED_TREFS, m_reserve_refs.trefs);
  mgr.set_metric(METRIC_RESERVED_MREFS, m_reserve_refs.mrefs);
  mgr.set_metric(METRIC_PLUGIN_RESERVED_FREFS,
                 root_refs_info.frefs - refs_info.frefs);
  mgr.set_metric(METRIC_PLUGIN_RESERVED_TREFS,
                 root_refs_info.trefs - refs_info.trefs);
  mgr.set_metric(METRIC_PLUGIN_RESERVED_MREFS,
                 root_refs_info.mrefs - refs_info.mrefs);

  ClassReferencesCache cache(original_scope);

  // `run_pass` on the root store reaches `treat_generated_stores`, which
  // erases from `stores`; walking the vector across that erase would leave the
  // loop running against an invalidated end iterator.
  for (auto& store : stores) {
    if (store.is_root_store()) {
      run_pass(original_scope, xstore_refs, init_classes_with_side_effects,
               stores, store.get_dexen(), plugins, conf, mgr, root_refs_info,
               cache);
      break;
    }
  }

  std::vector<DexStore*> parallel_stores;
  for (auto& store : stores) {
    if (!store.is_root_store() && !store.is_generated()) {
      parallel_stores.push_back(&store);
    }
  }

  workqueue_run<DexStore*>(
      [&](DexStore* store) {
        run_pass_on_nonroot_store(
            original_scope, xstore_refs, init_classes_with_side_effects,
            store->get_dexen(), conf, mgr, refs_info, cache);
        mgr.set_metric("nonroot_store." + store->get_name() + ".dexes",
                       store->get_dexen().size());
      },
      parallel_stores);

  ++m_run;
  // For the last invocation, record that final interdex has been done.
  if (m_eval == m_run) {
    mgr.record_running_interdex();
  }
}

static InterDexPass s_pass;

} // namespace interdex
