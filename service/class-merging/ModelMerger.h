/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "Model.h"

class DexStore;
class PassManager;

using DexStoresVector = std::vector<DexStore>;

namespace class_merging {

struct MergerType;
class ModelMethodMerger;
using MergerFields = UnorderedMap<const DexType*, std::vector<DexField*>>;

class ModelMerger {

 public:
  explicit ModelMerger(const bool is_intra_dex_merging)
      : m_is_intra_dex_merging(is_intra_dex_merging) {}

  std::vector<DexClass*> merge_model(Scope& scope,
                                     DexStoresVector& stores,
                                     ConfigFiles& conf,
                                     const Model& model,
                                     const TypeSystem& type_system,
                                     bool update_method_profiles_stats,
                                     const RefChecker& ref_checker);

  void increase_ctor_dedupped_stats(int64_t value) {
    m_stats.m_num_ctor_dedupped += value;
  }

  const ModelStats& get_model_stats() const { return m_stats; }

 private:
  ModelStats m_stats;
  static const std::vector<DexField*> empty_fields;
  MergerFields m_merger_fields;
  const bool m_is_intra_dex_merging;

  void update_merger_fields(const MergerType& merger,
                            const DexType* parent,
                            const RefChecker& ref_checker,
                            bool preserve_unanimous_field_types);
  // Gives each mergeable that relaxed inits instantiate a forwarding
  // constructor for each super-type constructor they invoke, and points the
  // relaxed inits at them, so that constructor merging handles them like any
  // other constructor call. Returns the constructors it created, by merger.
  // Relies on L15: a forwarder may call a constructor of any superclass.
  MergerToMethods materialize_relaxed_inits(
      const Scope& scope,
      ConfigFiles& conf,
      const Model& model,
      const std::vector<const MergerType*>& mergers,
      bool update_method_profiles_stats);
  void update_stats(const std::string& name,
                    const std::vector<const MergerType*>& mergers,
                    ModelMethodMerger& mm);
};

} // namespace class_merging
