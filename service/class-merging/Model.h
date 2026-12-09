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

class ModelBuilder;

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

  Model(Model&&) = default;
  Model& operator=(Model&&) = default;
  Model(const Model&) = delete;
  Model& operator=(const Model&) = delete;
  ~Model() = default;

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
  friend class ModelBuilder;

  explicit Model(ModelSpec spec) : m_spec(std::move(spec)) {}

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
  RelaxedInitsByType m_relaxed_inits;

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
