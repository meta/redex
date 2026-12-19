/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ClassMerging.h"

#include <iostream>

#include "AnnoUtils.h"
#include "ConfigFiles.h"
#include "Debug.h"
#include "HotColdGrouping.h"
#include "MergeabilityCheck.h"
#include "ModelMerger.h"
#include "NormalizeConstructor.h"
#include "PassManager.h"
#include "RefChecker.h"
#include "RelaxedInitForwarding.h"
#include "Trace.h"

using namespace class_merging;

namespace {

/**
 * Create a ref checker for checking cross-store references and Android SDK
 * api usages. When the per_dex_grouping is false, the create ref checker will
 * check cross-store references. When the per_dex_grouping is true, the
 * checker doesn't check cross-store reference and will let the class merging
 * grouping do the correct grouping for each dex.
 */
std::unique_ptr<RefChecker> create_ref_checker(const bool per_dex_grouping,
                                               XStoreRefs* xstores,
                                               ConfigFiles& conf,
                                               int min_sdk) {
  auto min_sdk_api_file = conf.get_android_sdk_api_file(min_sdk);
  const api::AndroidSDK* min_sdk_api{nullptr};
  if (!min_sdk_api_file) {
    std::cerr
        << "[ClassMerging] Warning: needs Android SDK API list for android-"
        << min_sdk << '\n';
  } else {
    min_sdk_api = &conf.get_android_sdk_api(min_sdk);
  }
  size_t store_id;
  if (per_dex_grouping) {
    xstores = nullptr;
    store_id = 0;
  } else {
    always_assert(xstores != nullptr);
    // Use the last root-store index as the source: references to classes in
    // any root-store dex pass the store check; references to module classes do
    // not.
    store_id = xstores->largest_root_store_id();
  }
  return std::make_unique<RefChecker>(xstores, store_id, min_sdk_api);
}

// A model, and the forwarding of the relaxed inits of its merging targets, for
// the caller to keep for the types it merges or to revert.
struct BuiltModel {
  Model model;
  RelaxedInitForwarding relaxed_init_forwarding;
};

BuiltModel build_model(const TypeSystem& type_system,
                       const virtual_scope::VirtualScopes& vscopes,
                       const Scope& scope,
                       ConfigFiles& conf,
                       const PassManager& mgr,
                       const DexStoresVector& stores,
                       const ModelSpec& spec,
                       const RefChecker& refchecker) {
  auto mergeability = get_mergeability(scope, spec, type_system, refchecker);
  UnorderedSet<const DexMethod*> hot_methods;
  if (spec.hot_cold_grouping) {
    hot_methods = get_hot_methods(scope, conf);
  }
  RelaxedInitForwarding relaxed_init_forwarding(scope, mergeability,
                                                &hot_methods);
  auto model =
      Model::build_model(scope, stores, conf, spec, type_system, vscopes,
                         std::move(mergeability.non_mergeables), hot_methods,
                         mgr.get_redex_options().input_dex_version);
  return {std::move(model), std::move(relaxed_init_forwarding)};
}

} // namespace

namespace class_merging {

void load_roots_subtypes_as_merging_targets(const TypeSystem& type_system,
                                            ModelSpec* spec) {
  if (spec->target_annotations) {
    spec->merging_targets.clear();
    for (const auto* root : spec->roots) {
      always_assert_log(
          type_class(root) != nullptr && !is_interface(type_class(root)),
          "[ClassMerging] target_annotations requires class roots");
      for (const auto* child : type_system.get_children(root)) {
        auto* cls = type_class(child);
        if (cls != nullptr && !cls->is_external() && !is_interface(cls) &&
            type_system.get_children(child).empty() &&
            has_any_annotation(cls, *spec->target_annotations)) {
          spec->merging_targets.insert(child);
        }
      }
    }
    return;
  }
  TypeSet merging_targets_set;
  UnorderedSet<const DexType*> new_roots;
  for (auto root = spec->roots.begin(); root != spec->roots.end();) {
    if (is_interface(type_class(*root))) {
      const auto& implementors = type_system.get_implementors(*root);
      for (const auto* impl_type : implementors) {
        auto* impl_cls = type_class(impl_type);
        // Note: Below is to simply make the logic unchange after the
        // refactoring.
        // Find the first internal class at the top of the type
        // hierarchy of the impl_cls. if it extends java.lang.Object and
        // implements only the *root interface, add the `impl_cls` to the
        // merging target.
        auto* top_super_cls = impl_cls;
        while (top_super_cls->get_super_class() != type::java_lang_Object()) {
          auto* super_cls = type_class(top_super_cls->get_super_class());
          if ((super_cls == nullptr) || super_cls->is_external()) {
            break;
          }
          top_super_cls = super_cls;
        }
        auto* intfs = top_super_cls->get_interfaces();
        if (top_super_cls->get_super_class() == type::java_lang_Object() &&
            (intfs->size() == 1 && *intfs->begin() == *root)) {
          new_roots.insert(impl_cls->get_super_class());
          spec->merging_targets.insert(impl_type);
        }
      }
      root = spec->roots.erase(root);
    } else {
      type_system.get_all_children(*root, merging_targets_set);
      root++;
    }
  }
  insert_unordered_iterable(spec->roots, new_roots);
  spec->merging_targets.insert(merging_targets_set.begin(),
                               merging_targets_set.end());
}

ModelStats merge_model(const TypeSystem& type_system,
                       const virtual_scope::VirtualScopes& vscopes,
                       Scope& scope,
                       ConfigFiles& conf,
                       PassManager& mgr,
                       DexStoresVector& stores,
                       ModelSpec& spec,
                       const bool is_intra_dex) {
  TRACE(CLMG, 2,
        "[ClassMerging] merging %s model merging targets %zu roots %zu; "
        "update_method_profiles_stats %d",
        spec.name.c_str(), spec.merging_targets.size(), spec.roots.size(),
        spec.update_method_profiles_stats);
  Timer t("erase_model");
  int32_t min_sdk = mgr.get_redex_options().min_sdk;
  XStoreRefs xstores(stores, conf.normal_primary_dex());
  auto refchecker =
      create_ref_checker(spec.per_dex_grouping, &xstores, conf, min_sdk);
  auto [model, relaxed_init_forwarding] = build_model(
      type_system, vscopes, scope, conf, mgr, stores, spec, *refchecker);
  ModelStats stats = model.get_model_stats();
  bool update_method_profiles_stats;
  conf.get_json_config().get("update_method_profiles_stats", false,
                             update_method_profiles_stats);
  if (!spec.update_method_profiles_stats) {
    update_method_profiles_stats = false;
  }
  relaxed_init_forwarding.keep_merged(model, conf, update_method_profiles_stats,
                                      &stats);
  ModelMerger mm(is_intra_dex);
  auto merger_classes =
      mm.merge_model(scope, stores, conf, model, type_system,
                     update_method_profiles_stats, *refchecker);
  positions::JoinStats ctor_join_stats;
  auto num_dedupped =
      method_dedup::dedup_constructors(merger_classes, scope, &ctor_join_stats);
  mm.increase_ctor_dedupped_stats(num_dedupped);
  stats += mm.get_model_stats();
  mgr.incr_metric("num_merged_volatile_fields",
                  stats.m_num_merged_volatile_fields);
  mgr.incr_metric("num_merged_final_fields", stats.m_num_merged_final_fields);
  stats.m_position_join_stats += ctor_join_stats;
  stats.update_redex_stats(spec.class_name_prefix, mgr);
  return stats;
}

Model construct_model(const TypeSystem& type_system,
                      const virtual_scope::VirtualScopes& vscopes,
                      Scope& scope,
                      ConfigFiles& conf,
                      PassManager& mgr,
                      DexStoresVector& stores,
                      ModelSpec& spec) {
  TRACE(CLMG,
        2,
        "[ClassMerging] merging %s model merging targets %zu roots %zu",
        spec.name.c_str(),
        spec.merging_targets.size(),
        spec.roots.size());
  Timer t("erase_model");
  int32_t min_sdk = mgr.get_redex_options().min_sdk;
  XStoreRefs xstores(stores, conf.normal_primary_dex());
  auto refchecker =
      create_ref_checker(spec.per_dex_grouping, &xstores, conf, min_sdk);
  auto built = build_model(type_system, vscopes, scope, conf, mgr, stores, spec,
                           *refchecker);
  built.relaxed_init_forwarding.revert_all(&built.model);
  return std::move(built.model);
}

} // namespace class_merging
