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

#include "ClassHierarchy.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "InterDexGrouping.h"
#include "MergerType.h"
#include "MergingStrategies.h"
#include "ModelSpec.h"
#include "ModelStats.h"
#include "RelaxedInits.h"
#include "TypeSystem.h"
#include "VirtualScopes.h"

struct ConfigFiles;
class RefChecker;

namespace class_merging {

using TypeToTypeSet = UnorderedMap<const DexType*, TypeSet>;
using TypeGroupByDex = std::vector<std::pair<std::optional<size_t>, TypeSet>>;

/**
 * A Model is a revised hierarchy for the class set under analysis.
 * The purpose is to define a small number of types that can be used to
 * merge a set of other types. The mergeables types will be erased.
 * The model takes into account interfaces and shapes of the types
 * to merge in order to define proper aggregation.
 * The Model retains all the class hierarchy and mergeable type information
 * that can be use to generated proper code.
 * Manipulation of the Model is done via calls to the Model public API.
 */
class Model {
 public:
  /**
   * Build a Model given a scope and a specification. `input_dex_version` is
   * the dex version of the input (RedexOptions::input_dex_version), which the
   * output keeps (see DexVersion.h). Before dex 037, the model keeps mergeables
   * that override different interface default methods apart
   * (split_by_overridden_default_methods).
   */
  static Model build_model(const Scope& scope,
                           const DexStoresVector& stores,
                           ConfigFiles& conf,
                           const ModelSpec& spec,
                           const TypeSystem& type_system,
                           const virtual_scope::VirtualScopes& vscopes,
                           const RefChecker& refchecker,
                           int32_t input_dex_version);

  const std::string& get_name() const { return m_spec.name; }

  template <class HierarchyWalkerFn = void(const MergerType&)>
  void walk_hierarchy(HierarchyWalkerFn walker) {
    for (auto* const root_merger : m_roots) {
      if (!root_merger->dummy) {
        walker(*root_merger);
      }
      walk_hierarchy_helper(walker, root_merger->type);
    }
  }

  const DexType* get_parent(const DexType* child) const {
    auto it = m_parents.find(child);
    if (it == m_parents.end()) {
      return nullptr;
    }
    return it->second;
  }

  const TypeSet& get_interfaces(const DexType* type) const {
    const auto& intfs = m_class_to_intfs.find(type);
    return intfs != m_class_to_intfs.end() ? intfs->second : empty_set;
  }

  const ModelSpec& get_model_spec() const { return m_spec; }

  const ModelStats& get_model_stats() const { return m_stats; }

  /**
   * Print everything about the model.
   * The printing has a format to allow grep to isolate specific parts.
   * The format is the following:
   * + TypeName type_info
   * - ErasedTypeName type_info
   * -* MergedType fields
   * -# MergedType methods
   * type_info gives info on children, interfaces and method count.
   * '+' can be used to look at hierarchies of types
   * (i.e. grep -e "^+* L.*;")
   * + Base children(k), interfaces(n), Intf1, Intf2
   * ++ Derived1
   * +++ Derived11
   * ++ Derived2
   * +++ Derived21
   * adding '-' would give the hierarchy and the merged/erasable types
   * (i.e. grep -e "^+* L.*;\|^-* L.*;")
   * + Base
   * ++ Derived1
   * +++ Derived11
   * ++ Shape
   * -- Erasable1
   * -- Erasable2
   * -- Erasable3
   * you can view the hierarchy with the merged types and the fields
   * and methods in the merger
   * (i.e. grep -e "^+* L.*;\|^-.* L.*;")
   * + Base
   * ++ Derived1
   * +++ Derived11
   * ++ Shape
   * -- Erasable1
   * --* field
   * --# method
   */
  std::string print() const;

  const TypeSystem& get_type_system() const { return m_type_system; }

  /**
   * How relaxed inits instantiate a mergeable type, if they do.
   */
  const RelaxedInits* get_relaxed_inits(const DexType* mergeable) const {
    auto it = m_relaxed_inits.find(mergeable);
    return it == m_relaxed_inits.end() ? nullptr : &it->second;
  }

  /**
   * Adds a forwarding constructor created for relaxed inits of a mergeable of
   * the given merger to the methods to merge.
   */
  void add_relaxed_init_ctor(const DexType* merger_type, DexMethod* ctor) {
    m_mergers.at(merger_type).dmethods.push_back(ctor);
  }

 private:
  static const TypeSet empty_set;

  // the spec for this model
  ModelSpec m_spec;
  // stats collection of this model
  ModelStats m_stats;
  // the roots (base types) for the model
  std::vector<MergerType*> m_roots;
  // the new generated class hierarchy during analysis.
  // Types are not changed during analysis and m_hierarchy represents
  // the class hierarchy as known to the analysis and what the final
  // hierarchy will be
  ClassHierarchy m_hierarchy;
  // child to parent relationship of types in the model.
  // Because nothing is changed during analysis DexClass::get_super_class()
  // may not have the correct relationship
  UnorderedMap<const DexType*, const DexType*> m_parents;
  // class to interfaces map as known to the analysis
  TypeToTypeSet m_class_to_intfs;
  // type to merger map
  UnorderedMap<const DexType*, MergerType> m_mergers;
  // Types excluded by the ModelSpec.exclude_types
  TypeSet m_excluded;
  // The set of non mergeables types. Those are types that are not
  // erasable for whatever reason
  TypeSet m_non_mergeables;
  RelaxedInitsByType m_relaxed_inits;

  const TypeSystem& m_type_system;
  // Built once per pass and shared across all ModelSpecs (like m_type_system),
  // so every spec reads the same pre-merge scope.
  const virtual_scope::VirtualScopes& m_vscopes;
  const RefChecker& m_ref_checker;
  // Methods the baseline profile marks hot; only built for hot/cold grouping.
  UnorderedSet<const DexMethod*> m_hot_methods;

  // Number of merger type names built for each shape in this model.
  std::map<MergerType::Shape, size_t, MergerType::ShapeComp> m_shape_to_count;
  // Cache of the mergeable hashes looked up by the matching Shape. We use this
  // cache to detect potential hash collisions.
  UnorderedMap<MergerType::Shape, UnorderedSet<size_t>> m_shape_hash_cache;

  const Scope& m_scope;
  ConfigFiles& m_conf;
  const XDexRefs m_x_dex;
  const int32_t m_input_dex_version;

  // Cache for distribute_virtual_methods: VirtualScope* -> (class -> method),
  // avoiding a full re-scan of a scope's methods. Keys reference the
  // VirtualScopes owned by the collect_methods() run, so this is threaded as a
  // local through the recursion (NOT model state) -- it must not outlive that
  // VirtualScopes.
  using ScopeClassMethodMap =
      UnorderedMap<const virtual_scope::VirtualScope*,
                   UnorderedMap<const DexType*, DexMethod*>>;

  /**
   * Build a Model given a set of roots and a set of types deriving from the
   * roots.
   */
  Model(const Scope& scope,
        const DexStoresVector& stores,
        ConfigFiles& conf,
        const ModelSpec& spec,
        const TypeSystem& type_system,
        const virtual_scope::VirtualScopes& vscopes,
        const RefChecker& refchecker,
        int32_t input_dex_version);

  void init(const Scope& scope,
            const ModelSpec& spec,
            const TypeSystem& type_system);

  void build_hierarchy(const TypeSet& roots);
  void build_interface_map(const DexType* type, TypeSet implemented);
  MergerType* build_mergers(const DexType* root);
  void exclude_types(const ConstTypeHashSet& exclude_types);
  bool is_excluded(const DexType* type) const;

  // MergerType creator helpers
  MergerType& create_dummy_merger(const DexType* type);
  void create_dummy_mergers_if_children(const DexType* type);
  MergerType& create_merger_shape(const DexType* shape_type,
                                  const MergerType::Shape& shape,
                                  const DexType* parent,
                                  const TypeSet& intfs,
                                  const std::vector<const DexType*>& classes);
  void create_merger_helper(
      const DexType* merger_type,
      const MergerType::Shape& shape,
      const TypeSet& intf_set,
      const std::optional<size_t>& dex_id,
      const ConstTypeVector& group_values,
      const std::optional<InterdexSubgroupIdx>& interdex_subgroup_idx,
      const InterdexSubgroupIdx subgroup_idx);
  void create_mergers_helper(
      const DexType* merger_type,
      const MergerType::Shape& shape,
      const TypeSet& intf_set,
      const std::optional<size_t>& dex_id,
      const TypeSet& group_values,
      const strategy::Strategy strategy,
      const std::optional<InterdexSubgroupIdx>& interdex_subgroup_idx,
      const std::optional<size_t>& max_mergeables_count,
      size_t min_mergeables_count);

  // Before dex 037, splits `types` into parts whose mergeables override the
  // same interface default methods, and drops parts below the min count.
  std::vector<TypeSet> split_by_overridden_default_methods(
      const TypeSet& types);

  // Hot/cold grouping layer: splits `group_values` into hot and cold
  // mergeables when enabled, then applies the merging strategy to each part.
  void create_hot_cold_mergers(
      const DexType* merger_type,
      const MergerType::Shape& shape,
      const TypeSet& intf_set,
      const std::optional<size_t>& dex_id,
      const TypeSet& group_values,
      const std::optional<InterdexSubgroupIdx>& interdex_subgroup_idx);

  // make shapes out of the model classes
  void shape_model();
  void shape_merger(const MergerType& root, MergerType::ShapeCollector& shapes);
  void approximate_shapes(MergerType::ShapeCollector& shapes);
  void break_by_interface(const MergerType& merger,
                          const MergerType::Shape& shape,
                          MergerType::ShapeHierarchy& hier);
  void flatten_shapes(const InterDexGrouping& interdex_grouping,
                      const MergerType& merger,
                      MergerType::ShapeCollector& shapes);
  TypeGroupByDex group_per_dex(const TypeSet& types, const ModelSpec& spec);

  void map_fields(MergerType& merger,
                  const std::vector<const DexType*>& classes);

  // collect and distribute methods across MergerTypes
  void collect_methods();
  void add_virtual_scope(MergerType& merger,
                         const virtual_scope::VirtualScope& virt_scope);
  void add_interface_scope(MergerType& merger,
                           const virtual_scope::VirtualScope& intf_scope);
  void distribute_virtual_methods(
      const DexType* type,
      std::vector<const virtual_scope::VirtualScope*> base_scopes,
      const virtual_scope::VirtualScopes& vscopes,
      ScopeClassMethodMap& scope_class_method_map);

  // Model internal type system helpers
  void set_parent_child(const DexType* parent, const DexType* child) {
    m_hierarchy[parent].insert(child);
    m_parents[child] = parent;
  }

  // printers
  std::string print(const MergerType& merger) const;
  std::string print(const DexType* type) const;
  std::string print(const DexType* type, int nest) const;

  // walker helper
  template <class HierarchyWalkerFn = void(const MergerType&)>
  void walk_hierarchy_helper(HierarchyWalkerFn walker, const DexType* type) {
    const auto& children = m_hierarchy.find(type);
    if (children == m_hierarchy.end()) {
      return;
    }
    for (const auto* child : children->second) {
      const auto& merger_it = m_mergers.find(child);
      if (merger_it != m_mergers.end()) {
        const auto& merger = merger_it->second;
        if (!merger.dummy) {
          walker(merger);
        }
      }
      walk_hierarchy_helper(walker, child);
    }
  }
};

} // namespace class_merging
