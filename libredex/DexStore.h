/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdlib>
#include <cstring>
#include <optional>
#include <utility>
#include <vector>

#include "ConcurrentContainers.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexClass.h"

namespace cfg {
class ControlFlowGraph;
} // namespace cfg

class DexStore;
using DexStoresVector = std::vector<DexStore>;

using DexStoreDependencies = UnorderedSet<const DexStore*>;
using DexStoresDependencies =
    UnorderedMap<const DexStore*, DexStoreDependencies>;

class DexMetadata {
  std::string id;
  std::vector<std::string> dependencies;
  std::vector<std::string> files;

 public:
  const std::string& get_id() const { return id; }
  void set_id(std::string name) { id = std::move(name); }
  void set_files(std::vector<std::string> fs) { files = std::move(fs); }
  const std::vector<std::string>& get_files() const { return files; }
  const std::vector<std::string>& get_dependencies() const {
    return dependencies;
  }
  std::vector<std::string>& get_dependencies() { return dependencies; }
  void set_dependencies(std::vector<std::string> deps) {
    dependencies = std::move(deps);
  }

  void parse(const std::string& path);
};

class DexStore {
  std::vector<DexClasses> m_dexen;
  DexMetadata m_metadata;
  std::string dex_magic;
  bool m_generated = false;

 public:
  explicit DexStore(DexMetadata metadata) : m_metadata(std::move(metadata)) {}
  explicit DexStore(std::string name, std::vector<std::string> deps = {});

  const std::string& get_name() const;
  size_t num_dexes() const { return m_dexen.size(); }
  const std::string& get_dex_magic() const { return dex_magic; }
  void set_dex_magic(const std::string& input_dex_magic) {
    dex_magic = input_dex_magic;
  }
  std::vector<DexClasses>& get_dexen();
  const std::vector<DexClasses>& get_dexen() const;
  std::vector<std::string> get_dependencies() const;
  bool is_root_store() const;

  void set_generated() { m_generated = true; }
  bool is_generated() const { return m_generated; }

  void remove_classes(const DexClasses& classes);
  void add_classes(DexClasses classes);

  /**
   * Add a class to the dex stores. If dex_id is none, add the class to the last
   * dex of root_store.
   */
  static void add_class(DexClass* new_cls,
                        DexStoresVector& stores,
                        std::optional<size_t> dex_id);
};

class DexStoreClassesIterator {
  using classes_iterator = std::vector<DexClasses>::iterator;
  using store_iterator = std::vector<DexStore>::iterator;

 public:
  using iterator_category = std::input_iterator_tag;
  using difference_type = std::ptrdiff_t;
  using value_type = DexClasses;
  using pointer = value_type*;
  using reference = value_type&;

  explicit DexStoreClassesIterator(std::vector<DexStore>& stores)
      : m_stores(stores),
        m_current_store(stores.begin()),
        m_current_classes(m_current_store->get_dexen().begin()) {
    advance_end_classes();
  }

  explicit DexStoreClassesIterator(const std::vector<DexStore>& stores)
      : m_stores(const_cast<std::vector<DexStore>&>(stores)),
        m_current_store(m_stores.begin()),
        m_current_classes(m_current_store->get_dexen().begin()) {
    advance_end_classes();
  }

  DexStoreClassesIterator(std::vector<DexStore>& stores,
                          store_iterator current_store,
                          classes_iterator current_classes)
      : m_stores(stores),
        m_current_store(current_store),
        m_current_classes(current_classes) {
    advance_end_classes();
  }

  DexStoreClassesIterator& operator++() {
    ++m_current_classes;
    advance_end_classes();
    return *this;
  }

  DexStoreClassesIterator begin() const {
    return DexStoreClassesIterator(m_stores);
  }
  DexStoreClassesIterator end() const {
    return DexStoreClassesIterator(m_stores, m_stores.end(),
                                   m_stores.back().get_dexen().end());
  }

  bool operator==(const DexStoreClassesIterator& rhs) const {
    return m_current_classes == rhs.m_current_classes;
  }
  bool operator!=(const DexStoreClassesIterator& rhs) const {
    return m_current_classes != rhs.m_current_classes;
  }
  DexClasses& operator*() { return *m_current_classes; }

 private:
  std::vector<DexStore>& m_stores;
  store_iterator m_current_store;
  classes_iterator m_current_classes;

  void advance_end_classes() {
    while (m_current_store != m_stores.end() &&
           m_current_classes != m_stores.back().get_dexen().end() &&
           m_current_classes == m_current_store->get_dexen().end()) {
      ++m_current_store;
      m_current_classes = m_current_store->get_dexen().begin();
    }
  }
};

/**
 * Return all the root store types if `include_primary_dex` is true, otherwise
 * return all the types from secondary dexes.
 */
UnorderedSet<const DexType*> get_root_store_types(
    const DexStoresVector& stores, bool include_primary_dex = true);

/**
 * XStoreRefs decides legality only: may a referring class reference a target
 * class? A reference is illegal when the target class may not be loadable
 * when the referring class's code is verified or runs:
 * - root-store code may not reference a module class;
 * - a module may reference its own classes and root-store classes. It may
 *   reference a class in another module if it transitively depends on that
 *   module. If the referring module is a Buck shared module identified by
 *   `m_shared_module_prefix`, the reference is also allowed when every
 *   direct dependent of the referring module transitively depends on the
 *   target module;
 * - within the root store, with `normal_primary_dex` off, primary-dex code
 *   may not reference a secondary-dex class; when secondary dexes are packed
 *   outside classesN.dex, the referring class can also fail install-time
 *   verification.
 * Module checks use dependencies. Within the root store, XStoreRefs gives the
 * primary dex one store index and all secondary dexes another.
 * Resolving an illegal reference can throw NoClassDefFoundError. On Dalvik
 * with runtime class verification, a reference to a module class can fail
 * even after that module loads. When the runtime resolves a class, it may
 * try to load every class that class's code references, so legality belongs
 * to the referring class: Redex must never give a class an illegal reference
 * it did not already make, not by inlining, an inserted cast or init-class,
 * or by moving code into another class. References the input already makes
 * are the app's own; where an app runs CheckBreadcrumbsPass, it reports the
 * illegal references in Redex's output that it is configured to check.
 *
 * Reject a transformation that would give a class a new illegal reference.
 * Among legal transformations, use the cost model to weigh code size,
 * placement (for example module code copied into the root store) and
 * hot/cold or startup preferences. Do not use store queries to enforce those
 * preferences.
 *
 * Why: https://wiki.internalmeta.com/wiki/Voltron/Safe_static_references and
 * website/docs/fb/redex_team_internal/technologies/primary_dex/index.md.
 */
class XStoreRefs {
 private:
  /**
   * Map of classes to their logical store index. A primary DEX goes in its own
   * bucket (first element in the array).
   *
   * NOTE the size of this map is a count of TYPES, not of stores. The number of
   * stores is `m_stores.size()`, exposed as `store_count()`. The old name of
   * this member (`m_xstores`) read as "the stores" and invited that confusion.
   */
  InsertOnlyConcurrentMap<const DexType*, size_t> m_store_idx_by_type;

  /**
   * Pointers to original stores in the same order as used to populate
   * m_store_idx_by_type. This is what a store index indexes into, and its
   * size is the number of stores.
   */
  std::vector<const DexStore*> m_stores;

  /**
   * Number of root stores.
   */
  size_t m_root_stores;

  /**
   * Transitive dependencies. Includes dependencies on root store, but ignores
   * primary distinction.
   */
  DexStoresDependencies m_transitive_resolved_dependencies;

  /**
   * Inbound dependencies for stores. Allows for special treatment of shared
   * modules, as created by Buck's APKModuleGraph which may not be spelling out
   * all of their conceptual dependencies.
   */
  DexStoresDependencies m_reverse_dependencies;

  /**
   * Identifies the naming convention of a shared module, as created by Buck. By
   * default this is empty and is not factored into any decisions. Used only for
   * permissive allowing of cross store references when not enough dependency
   * information is actually given.
   */
  std::string m_shared_module_prefix;

  static std::string show_type(const DexType* type); // To avoid "Show.h" in the
                                                     // header.

  bool is_store_shared_module(const DexStore* store) const {
    // If prefix is given, check if name has that prefix.
    return !m_shared_module_prefix.empty() &&
           store->get_name().rfind(m_shared_module_prefix, 0) == 0;
  }

  // If true, classes.dex is treated like any other dex file in the root of the
  // input program.
  bool m_normal_primary_dex{false};

 public:
  XStoreRefs(const DexStoresVector& stores, const bool normal_primary_dex);
  XStoreRefs(const DexStoresVector& stores,
             const bool normal_primary_dex,
             std::string shared_module_prefix);

  /**
   * Gets transitive dependencies. Includes dependencies on root store, but
   * ignores primary distinction.
   */
  const DexStoreDependencies& get_transitive_resolved_dependencies(
      const DexStore* store) const {
    return m_transitive_resolved_dependencies.at(store);
  }

  /**
   * If there's no secondary dexes, it returns 0. Otherwise it returns 1.
   */
  size_t largest_root_store_id() const { return m_root_stores - 1; }

  /**
   * Return a stored idx for a given type.
   * The store idx can be used in the 'bool illegal_ref(size_t, const DexType*)'
   * api.
   */
  size_t get_store_idx(const DexType* type) const {
    const auto* res = m_store_idx_by_type.get(type);
    if (res != nullptr) {
      return *res;
    }
    not_reached_log("type %s not in the current APK", show_type(type).c_str());
  }

  /**
   * Returns true if the class is in the root store. False if not.
   *
   * NOTE: False will be returned also for the cases where the type is not in
   * the current scope.
   */
  bool is_in_root_store(const DexType* type) const {
    const auto* res = m_store_idx_by_type.get(type);
    return (res != nullptr) && *res < m_root_stores;
  }

  bool is_in_primary_dex(const DexType* type) const {
    const auto* res = m_store_idx_by_type.get(type);
    return (res != nullptr) && *res == 0;
  }

  const DexStore* get_store(size_t idx) const { return m_stores[idx]; }

  const DexStore* get_store(const DexType* type) const {
    return m_stores[get_store_idx(type)];
  }

  /**
   * Return true if the store rules (see the class comment) forbid a reference
   * from 'location' to 'type'. Use this overload when the referring class is
   * known.
   */
  bool illegal_ref(const DexType* location, const DexType* type) const {
    return illegal_ref(get_store_idx(location), type);
  }

  // Similar to the above, but correctly checks the class hierarchy. This
  // may be expensive, and only includes the classes that are guaranteed
  // to be resolved when the given class is loaded, but not further.
  bool illegal_ref_load_types(const DexType* location,
                              const DexClass* cls) const;

  /**
   * Use this overload to check several target types from the same source
   * store index. For a valid source index, return true if 'type' has an
   * internal class definition but no store index, or if the store rules (see
   * the class comment) forbid the reference. Return false for an invalid
   * source index or a type without an internal class definition.
   */
  bool illegal_ref(size_t store_idx, const DexType* type) const {
    if (type_class_internal(type) == nullptr) {
      return false;
    }
    // Temporary HACK: optimizations may leave references to dead classes and
    // if we just call get_store_idx() - as we should - the assert will fire...
    //
    // The bound is `store_count()`, the size of the vector a store index
    // indexes into. It previously read `m_xstores.size()`, the size of the
    // type->store map, which is a count of TYPES: orders of magnitude larger
    // than any valid store index, so the guard accepted every index and this
    // escape hatch never opened.
    if (store_idx >= store_count()) {
      return false;
    }
    const auto* res = m_store_idx_by_type.get(type);
    if (res == nullptr) {
      return true;
    }
    return illegal_ref_between_stores(store_idx, *res);
  }

  bool illegal_ref_between_stores(size_t caller_store_idx,
                                  size_t callee_store_idx) const {
    if (caller_store_idx == callee_store_idx) {
      return false;
    }

    bool callee_in_root_store = callee_store_idx < m_root_stores;

    if (callee_in_root_store) {
      if (m_normal_primary_dex) {
        return false;
      }
      // Check if primary to secondary reference
      return callee_store_idx > caller_store_idx;
    }

    // Check if the caller depends on the callee,
    if (caller_store_idx >= m_root_stores) {
      const auto& callee_store = get_store(callee_store_idx);
      const auto& caller_store = get_store(caller_store_idx);
      const auto& caller_dependencies =
          get_transitive_resolved_dependencies(caller_store);
      if (caller_dependencies.count(callee_store) != 0u) {
        return false;
      }
      // Check to support impartial dependencies for Buck's shared modules.
      // A shared module is never explicitly loaded, so we check stores that
      // depend on it, and verify that all transitively depend on the callee
      // store.
      if (is_store_shared_module(caller_store)) {
        const auto& inbound_deps = m_reverse_dependencies.at(caller_store);
        bool all_stores_depend_on_callee = true;
        for (const auto& dep_store : UnorderedIterable(inbound_deps)) {
          if (get_transitive_resolved_dependencies(dep_store).count(
                  callee_store) == 0u) {
            all_stores_depend_on_callee = false;
          }
        }
        if (all_stores_depend_on_callee) {
          return false;
        }
      }
    }

    return true;
  }

  bool cross_store_ref(const DexMethod* caller, const DexMethod* callee) const {
    size_t store_idx = get_store_idx(caller->get_class());
    return illegal_ref(store_idx, callee->get_class());
  }

  /**
   * Number of stores. This is what a store index is bounded by.
   */
  size_t store_count() const { return m_stores.size(); }
};

/**
 * We can not increase method references of any dex after interdex. The XDexRefs
 * is used for quick validation for crossing-dex references.
 */
class XDexRefs {
  UnorderedMap<const DexType*, size_t> m_dexes;
  size_t m_num_dexes;

 public:
  explicit XDexRefs(const DexStoresVector& stores);

  size_t get_dex_idx(const DexType* type) const;

  /**
   * Return true if the caller and callee are in different dexes.
   */
  bool cross_dex_ref(const DexMethod* caller, const DexMethod* callee) const;

  /**
   * Return true if the overridden and overriding methods, or any of the
   * intermediate classes in the inheritance hierarchy, are in different dexes.
   * The two methods must be non-interface virtual methods in the same virtual
   * scope, where the overriding method is defined in a (possibly nested)
   * sub-class of the class where the overridden method is defined.
   */
  bool cross_dex_ref_override(const DexMethod* overridden,
                              const DexMethod* overriding) const;

  /**
   * Return true if the method is located in the primary dex.
   */
  bool is_in_primary_dex(const DexMethod* method) const;

  /**
   * Number of dexes.
   */
  size_t num_dexes() const;
};

class XDexMethodRefs : public XDexRefs {
  std::vector<std::pair<size_t, const DexClasses*>> m_dex_to_classes;

 public:
  explicit XDexMethodRefs(const DexStoresVector& stores);
  ~XDexMethodRefs() = default;

  struct Refs {
    UnorderedSet<DexMethodRef*> methods;
    UnorderedSet<DexFieldRef*> fields;
    UnorderedSet<const DexType*> types;
    UnorderedSet<const DexType*> refined_init_class_types;
  };

  Refs get_for_callee(
      const cfg::ControlFlowGraph& callee_cfg,
      UnorderedSet<const DexType*> refined_init_class_types) const;

  bool has_cross_dex_refs(const Refs& callee_refs,
                          const DexType* caller_class) const;

 private:
  std::vector<Refs> m_dex_refs;
};

/**
 * Squash the stores into a single dex.
 */
void squash_into_one_dex(DexStoresVector& stores);

/**
 * Generate the name of the dex in format "${store_name}${new_id}.dex".
 * Primary dex has no numeral `new_id`. Secondaries and other dex stores do not
 * have a primary and their `new_id` start at 2.
 * Example: classes.dex, classes2.dex, classes3.dex, secondstore2.dex.
 */
std::string dex_name(const DexStore& store, size_t dex_id);
