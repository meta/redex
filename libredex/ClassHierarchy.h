/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include <set>

using TypeSet = std::set<const DexType*, dextypes_comparator>;

/**
 * DexType parent to children relationship
 * (child to parent is in DexClass)
 */
using ClassHierarchy = UnorderedMap<const DexType*, TypeSet>;

/**
 * Given a scope it builds the parent-children relationships of its classes;
 * interfaces are skipped. The keys are every class of the scope (possibly with
 * no children) and the direct superclass of each. A superclass outside the
 * scope, such as java.lang.Object, is a key holding only its children in the
 * scope; its own superclass is not followed.
 * Relies on L10: no type missing from the input extends a class of the app,
 * so from a scope that holds every class of the app, the map lists every
 * direct subclass of each class of the app.
 */
ClassHierarchy build_internal_type_hierarchy(const Scope& scope);

/**
 * Given a scope it builds all the parent-children relationships known.
 * The walk stops once a DexClass is not found.
 * If all the code is known all classes will root to java.lang.Object.
 * If not some hierarchies will be "unknown" (not completed)
 * Relies on L10: no type missing from the input extends a class of the app,
 * so from a scope that holds every class of the app, the map lists every
 * direct subclass of each class of the app.
 */
ClassHierarchy build_type_hierarchy(const Scope& scope);

/**
 * Return the direct children of a type.
 */
const TypeSet& get_children(const ClassHierarchy& hierarchy,
                            const DexType* type);

/**
 * Return all children down the hierarchy of a given type.
 */
void get_all_children(const ClassHierarchy& hierarchy,
                      const DexType* type,
                      TypeSet& children);

TypeSet get_all_children(const ClassHierarchy& hierarchy, const DexType* type);

/**
 * Map from each interface to the classes implementing that interface.
 * Interfaces are "flattened" so that a super interface maps to every
 * class implementing a deriving interface.
 */
using InterfaceMap = UnorderedMap<const DexType*, TypeSet>;

/**
 * Build an InterfaceMap given a class hierarchy.
 * If an interface does not have a DexClass and that interface implements
 * other interfaces that relationship is lost (unknown) so this builds a map
 * that is correct for all interfaces that have a DexClass and stops at that
 * interface otherwise. Relies on L10: no type missing from the input
 * implements an interface of the app, so from the hierarchy of every class of
 * the app, the map lists every class that implements each interface of the
 * app; it can miss implementors of an interface that is not part of the app.
 */
InterfaceMap build_interface_map(const ClassHierarchy& hierarchy);

/**
 * Return whether a given class implements a given interface.
 */
inline bool implements(const InterfaceMap& interfaces,
                       const DexType* cls,
                       const DexType* intf) {
  const auto& classes = interfaces.find(intf);
  return classes != interfaces.end() && classes->second.count(cls) > 0;
}

/**
 * Retrieve all the implementors of an interface and push them in the
 * provided set.
 */
void get_all_implementors(const Scope& scope,
                          const DexType* intf,
                          TypeSet& impls);

inline TypeSet get_all_implementors(const InterfaceMap& interfaces,
                                    const DexType* intf) {
  const auto& implementors = interfaces.find(intf);
  if (implementors == interfaces.end()) {
    return TypeSet();
  }
  return implementors->second;
}

/**
 * Map from each interface to the interfaces directly extending it, built from
 * the interfaces in `scope` and all external interfaces.
 */
ClassHierarchy build_interface_children(const Scope& scope);

/**
 * The subtypes of every class and interface in a scope.
 * Relies on L10: no type missing from the input is a subtype of a class or
 * interface of the app, so from a scope that holds every class of the app,
 * these maps lead to every subtype of each class and interface of the app.
 */
struct SubtypeMaps {
  // Each class to its direct subclasses, from build_type_hierarchy.
  ClassHierarchy subclasses;
  // Each interface to every class implementing it, from build_interface_map.
  InterfaceMap implementors;
  // Each interface to the interfaces directly extending it, from
  // build_interface_children.
  ClassHierarchy subinterfaces;
};

SubtypeMaps build_subtype_maps(const Scope& scope);

/**
 * Helper to retrieve either the children of a concrete type or
 * all implementors of an interface.
 */
inline void get_all_children_or_implementors(
    const ClassHierarchy& ch,
    const Scope& scope,
    const DexClass* base_class,
    TypeSet& children_or_implementors) {
  if (is_interface(base_class)) {
    get_all_implementors(scope, base_class->get_type(),
                         children_or_implementors);
  } else {
    get_all_children(ch, base_class->get_type(), children_or_implementors);
  }
}
