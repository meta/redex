/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "InterDexGrouping.h"
#include "MergerType.h"
#include "MergingStrategies.h"
#include "ModelSpec.h"
#include "ModelStats.h"
#include "TypeSystem.h"
#include "VirtualScopes.h"

struct ConfigFiles;

namespace class_merging {

using TypeToTypeSet = UnorderedMap<const DexType*, TypeSet>;
using TypeGroupByDex = std::vector<std::pair<std::optional<size_t>, TypeSet>>;

class ModelBuilder;

/**
 * A Model is a revised hierarchy for the class set under analysis.
 * The purpose is to define a small number of types that can be used to
 * merge a set of other types. The mergeables types will be erased.
 * The model takes into account interfaces and shapes of the types
 * to merge in order to define proper aggregation.
 * The Model retains the mergers to create, each with the information needed
 * to generate its class.
 * Model::build_model builds it; afterwards, only remove_dmethods changes it.
 */
class Model {
 public:
  /**
   * Build a Model given a scope and a specification. `non_mergeables` are the
   * merging targets that get_mergeability finds non-mergeable for `spec`; the
   * relaxed inits of the others are already forwarded (see
   * RelaxedInitForwarding). `hot_methods` are the methods that
   * make a mergeable hot (see is_hot_mergeable); only hot/cold grouping reads
   * them. `input_dex_version` is the dex version of the input
   * (RedexOptions::input_dex_version), which the output keeps (see
   * DexVersion.h). Before dex 037, the model keeps mergeables that override
   * different interface default methods apart
   * (split_by_overridden_default_methods).
   */
  static Model build_model(const Scope& scope,
                           const DexStoresVector& stores,
                           ConfigFiles& conf,
                           const ModelSpec& spec,
                           const TypeSystem& type_system,
                           const virtual_scope::VirtualScopes& vscopes,
                           TypeSet non_mergeables,
                           const UnorderedSet<const DexMethod*>& hot_methods,
                           int32_t input_dex_version);

  Model(Model&&) = default;
  Model& operator=(Model&&) = default;
  Model(const Model&) = delete;
  Model& operator=(const Model&) = delete;
  ~Model() = default;

  const std::string& get_name() const { return m_spec.name; }

  /**
   * Visits the mergers to create in the order of a pre-order walk of the
   * model's class hierarchy from the roots, with the children of a type in
   * type order.
   */
  template <class HierarchyWalkerFn = void(const MergerType&)>
  void walk_hierarchy(HierarchyWalkerFn walker) const {
    for (const auto& merger : m_mergers) {
      walker(merger);
    }
  }

  const ModelSpec& get_model_spec() const { return m_spec; }

  const ModelStats& get_model_stats() const { return m_stats; }

  /**
   * Removes `methods` from the direct methods of the mergers, for a caller that
   * deletes them after the build (see RelaxedInitForwarding::revert_all).
   */
  void remove_dmethods(const UnorderedSet<const DexMethod*>& methods);

 private:
  friend class ModelBuilder;

  explicit Model(ModelSpec spec) : m_spec(std::move(spec)) {}

  // the spec for this model
  ModelSpec m_spec;
  // stats collection of this model
  ModelStats m_stats;
  // The mergers to create, in walk_hierarchy order.
  std::vector<MergerType> m_mergers;
};

} // namespace class_merging
