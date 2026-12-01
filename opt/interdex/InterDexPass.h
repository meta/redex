/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStructure.h"
#include "InterDex.h"
#include "InterDexPassPlugin.h"
#include "Pass.h"
#include "PluginRegistry.h"

namespace interdex {

constexpr const char* INTERDEX_PASS_NAME = "InterDexPass";
constexpr const char* INTERDEX_PLUGIN = "InterDexPlugin";

class InterDexPass : public Pass {
 public:
  explicit InterDexPass(bool register_plugins = true)
      : Pass(INTERDEX_PASS_NAME) {

    if (register_plugins) {
      std::unique_ptr<InterDexRegistry> plugin =
          std::make_unique<InterDexRegistry>();
      PluginRegistry::get().register_pass(INTERDEX_PASS_NAME,
                                          std::move(plugin));
    }
  }

  std::string get_config_doc() override {
    return "Decides which dex file each class goes into, keeping every dex "
           "within its method, field and type reference limits. By default, "
           "classes from the cold-start class list (`coldstart_classes`) are "
           "grouped at the front of the main store, and "
           "`minimize_cross_dex_refs` can pack the remaining classes to "
           "reduce references duplicated across dexes. Run it before any "
           "pass that needs the dex limits to hold.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Establishes},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void bind_config() override;

  void eval_pass(DexStoresVector& /*stores*/,
                 ConfigFiles& /*conf*/,
                 PassManager& /*mgr*/) override {
    ++m_eval;
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  bool minimize_cross_dex_refs() const { return m_minimize_cross_dex_refs; }

  bool reorder_dynamically_dead_classes() const {
    return m_reorder_dynamically_dead_classes;
  }

  // Indices into the root store's dexen of the dexes this pass emitted with
  // only dynamically dead classes and canaries (never the primary dex); empty
  // unless reorder_dynamically_dead_classes and more than one dex. Recorded
  // once, right after the root store is emitted, and never updated: it
  // describes the dexen only until a pass moves classes between root-store
  // dexes or adds or removes dexes. DexRemovalPass can do both, so after it an
  // index may name a dex holding live classes, or no dex at all.
  const UnorderedSet<size_t>& get_dynamically_dead_dexes() const {
    return m_dynamically_dead_dexes;
  }

 private:
  bool m_static_prune;
  bool m_order_interdex;
  bool m_emit_canaries;
  bool m_normal_primary_dex;
  bool m_keep_primary_order;
  int64_t m_linear_alloc_limit;
  ReserveRefsInfo m_reserve_refs;
  bool m_can_touch_coldstart_cls;
  bool m_can_touch_coldstart_extended_cls;
  bool m_minimize_cross_dex_refs;
  int64_t m_minimize_cross_dex_refs_explore_alternatives;
  bool m_fill_last_coldstart_dex{false};
  cross_dex_ref_minimizer::CrossDexRefMinimizerConfig
      m_minimize_cross_dex_refs_config;
  bool m_expect_order_list;
  bool m_reorder_dynamically_dead_classes;
  UnorderedSet<size_t> m_dynamically_dead_dexes;

  std::vector<std::string> m_methods_for_canary_clinit_reference;
  bool m_transitively_close_interdex_order{false};
  bool m_exclude_baseline_profile_classes;
  bool m_move_coldstart_classes;
  size_t m_min_betamap_move_threshold;
  size_t m_max_betamap_move_threshold;

  int64_t m_stable_partitions;

  size_t m_run{0}; // Which iteration of `run_pass`.
  size_t m_eval{0}; // How many `eval_pass` iterations.

  virtual void run_pass(const Scope&,
                        const XStoreRefs&,
                        const init_classes::InitClassesWithSideEffects&
                            init_classes_with_side_effects,
                        DexStoresVector&,
                        DexClassesVector&,
                        std::vector<std::unique_ptr<InterDexPassPlugin>>&,
                        ConfigFiles&,
                        PassManager&,
                        const ReserveRefsInfo&,
                        ClassReferencesCache& cache);

  void run_pass_on_nonroot_store(const Scope&,
                                 const XStoreRefs&,
                                 const init_classes::InitClassesWithSideEffects&
                                     init_classes_with_side_effects,
                                 DexClassesVector&,
                                 ConfigFiles&,
                                 PassManager&,
                                 const ReserveRefsInfo&,
                                 ClassReferencesCache& cache);
};

} // namespace interdex
