/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "VirtualScopes.h"

#include <algorithm>
#include <array>
#include <functional>
#include <limits>
#include <map>
#include <set>
#include <utility>
#include <vector>

#include "ClassHierarchy.h"
#include "DexAccess.h"
#include "DexClass.h"
#include "GraphUtil.h"
#include "MethodOverrideGraph.h"
#include "TypeUtil.h"

/*
 * MOG-backed implementation. Scopes are derived from MethodOverrideGraph (the
 * shared override representation redex already builds) via the rooted-query
 * helpers. MOG supplies the override family; the class hierarchy supplies the
 * two things MOG does not encode: member ORDER (hierarchy pre-order) and
 * ESCAPED (propagation through a branch touching an unresolvable interface).
 * A scope's interface set comes from the members' classes' interface lists plus
 * the inherited interface obligations MOG records (see collect_interfaces).
 * For examples of scope membership and member order, see
 * test/unit/VirtualScopesTest.cpp.
 */
namespace virtual_scope {

namespace mog = method_override_graph;

namespace {

using DexTypeSetC = std::set<const DexType*, dextypes_comparator>;
using PreorderIndex = UnorderedMap<const DexType*, size_t>;
using MethodGroups = std::
    map<const DexMethod*, std::vector<const DexMethod*>, dexmethods_comparator>;

// The class hierarchy as a graph from java.lang.Object to its subclasses, with
// each class's children in TypeSet order.
struct ClassHierarchyGraph {
  using Graph = ClassHierarchy;
  using NodeId = const DexType*;
  using EdgeId = const DexType*;
  static NodeId entry(const Graph&) { return type::java_lang_Object(); }
  static const TypeSet& successors(const Graph& graph, const NodeId& type) {
    return get_children(graph, type);
  }
  static NodeId target(const Graph&, const EdgeId& child) { return child; }
};

// Visits each interface reachable from `intfs` through super-interfaces, in
// pre-order with each interface list in declaration order, skipping the ones
// `seen` already holds and adding the rest to it. `visit(intf, cls)` gets
// cls == nullptr for an interface without a DexClass; the walk stops there,
// since its super-interfaces are unknown.
template <typename Types, typename Visit>
void walk_interface_closure(const Types& intfs,
                            UnorderedSet<const DexType*>& seen,
                            const Visit& visit) {
  for (const auto* intf : intfs) {
    if (!seen.insert(intf).second) {
      continue;
    }
    const auto* icls = type_class(intf);
    visit(intf, icls);
    if (icls != nullptr) {
      walk_interface_closure(*icls->get_interfaces(), seen, visit);
    }
  }
}

// Global class-hierarchy pre-order index, which orders scope members: a DFS
// from java.lang.Object over build_type_hierarchy(scope) -- which is the
// internal scope PLUS every external class in the redex context
// (build_external_hierarchy folds all is_external() classes from g_redex into
// the hierarchy) -- visiting children in TypeSet (dextypes_comparator) order.
// The keys are also the set of types that scopes are built for.
PreorderIndex number_classes_in_preorder(const ClassHierarchy& hierarchy) {
  PreorderIndex dfs_order;
  for (const auto* t : ::graph::preorder_sort<ClassHierarchyGraph>(hierarchy)) {
    dfs_order.emplace(t, dfs_order.size());
  }
  return dfs_order;
}

bool implements_unresolvable_interface(const DexClass* cls) {
  UnorderedSet<const DexType*> seen;
  bool found = false;
  walk_interface_closure(*cls->get_interfaces(), seen,
                         [&](const DexType* /*intf*/, const DexClass* icls) {
                           found = found || icls == nullptr;
                         });
  return found;
}

// ESCAPED: a type is escaped if it -- or any ancestor or descendant --
// implements an unresolvable interface (no DexClass). MOG has no node for such
// an interface, so this is computed from the class interface lists.
//
// Seed from EVERY type in build_type_hierarchy(scope) -- internal scope classes
// and external (runtime-jar) ancestors alike. Seeding only from internal
// `scope` would miss an internal mergeable that inherits escape from an
// external ancestor implementing an unresolvable interface.
UnorderedSet<const DexType*> compute_escaped_types(
    const PreorderIndex& dfs_order, const ClassHierarchy& hierarchy) {
  UnorderedSet<const DexType*> escaped;
  // subtree_visited is a separate downward-walk memo (NOT `escaped`): if the
  // result set doubled as the visited set, a class inserted as one seed's
  // ancestor would find itself already present and abort its own subtree walk
  // when later seeded, dropping its descendants. That would make the result
  // depend on seed order, which is nondeterministic (dfs_order keys are
  // DexType* from parallel dex loading). Keeping it outside the loop is
  // O(V+E).
  UnorderedSet<const DexType*> subtree_visited;
  for (auto&& entry : UnorderedIterable(dfs_order)) {
    const auto* cls = type_class(entry.first);
    if (cls == nullptr || !implements_unresolvable_interface(cls)) {
      continue;
    }
    for (const auto* a = cls->get_super_class(); a != nullptr;) {
      escaped.insert(a);
      const auto* acls = type_class(a);
      a = acls != nullptr ? acls->get_super_class() : nullptr;
    }
    std::vector<const DexType*> st{cls->get_type()};
    while (!st.empty()) {
      const auto* t = st.back();
      st.pop_back();
      if (!subtree_visited.insert(t).second) {
        continue;
      }
      escaped.insert(t);
      auto hit = hierarchy.find(t);
      if (hit != hierarchy.end()) {
        for (const auto* ch : hit->second) {
          st.push_back(ch);
        }
      }
    }
  }
  return escaped;
}

// Group every real vmethod + synthetic miranda node under its topmost
// class-level dispatch root (find_class_dispatch_root). Each group is one
// scope, rooted at the dispatch root's class. This unifies plain class scopes
// (root = the introducing def), interface/miranda scopes (root = a miranda
// slot at the topmost declaring class), and external-rooted scopes (root = an
// external method like Object.equals) into a single construction.
//
// Process only the build_type_hierarchy(scope) nodes, i.e. dfs_order's keys
// (this-store internal classes PLUS all is_external() classes in the redex
// context, but NOT other stores' internal classes). Miranda nodes are gated on
// membership in this set too, so no scope gets rooted at a type outside it.
MethodGroups group_by_dispatch_root(const mog::Graph& graph,
                                    const PreorderIndex& dfs_order) {
  MethodGroups groups;
  const auto assign = [&](const DexMethod* m) {
    groups[mog::find_class_dispatch_root(graph, m)].push_back(m);
  };
  for (auto&& entry : UnorderedIterable(dfs_order)) {
    const auto* cls = type_class(entry.first);
    if (cls == nullptr || is_interface(cls)) {
      continue;
    }
    for (const auto* m : cls->get_vmethods()) {
      assign(m);
    }
  }
  for (auto&& [m, node] : UnorderedIterable(graph.nodes())) {
    if (node.is_miranda && dfs_order.count(m->get_class()) != 0) {
      assign(m);
    }
  }
  return groups;
}

// Interface attribution: a scope's interface set is the union, over every
// family member's class, of the transitive super-interface closure of that
// class's directly-declared interfaces, restricted to interfaces that
// themselves DECLARE a vmethod of the scope's signature. MOG's
// get_implemented_interfaces yields only the single directly-overridden
// interface method, not this closure.
DexTypeSetC collect_interfaces(const mog::Graph& graph,
                               const std::vector<const DexMethod*>& family) {
  const auto* name = family[0]->get_name();
  const auto* proto = family[0]->get_proto();
  DexTypeSetC intfs;
  UnorderedSet<const DexType*> seen;
  const auto add_if_declares = [&](const DexType* intf, const DexClass* icls) {
    if (icls == nullptr) {
      return;
    }
    for (const auto* im : icls->get_vmethods()) {
      if (im->get_name() == name && im->get_proto() == proto) {
        intfs.insert(intf);
        return;
      }
    }
  };
  for (const auto* m : family) {
    const auto* c = type_class(m->get_class());
    if (c == nullptr) {
      continue;
    }
    walk_interface_closure(*c->get_interfaces(), seen, add_if_declares);
    // A subclass can declare an interface while inheriting this method from
    // its superclass. MOG records that obligation on the live implementation
    // even when an earlier pass detached the subclass override. Preserve the
    // interface relationship without resurrecting the detached method as a
    // scope member.
    const auto& node = graph.get_node(m);
    if (node.other_interface_implementations != nullptr) {
      for (const auto* parent :
           UnorderedIterable(node.other_interface_implementations->parents)) {
        walk_interface_closure(
            std::array<const DexType*, 1>{parent->get_class()}, seen,
            add_if_declares);
      }
    }
  }
  return intfs;
}

// Order the scopes rooted at `type`: class scopes rooted at a real def come
// first in the type's vmethod declaration order, then pure-miranda scopes in
// interface order -- the type's directly-declared interfaces in list order,
// each interface's own vmethods before its super-interfaces (pre-order DFS,
// first encounter wins). The scopes arrive in dexmethods_comparator order of
// their roots, which is not this order.
void sort_scopes_rooted_at(const DexType* type,
                           std::vector<const VirtualScope*>& scopes) {
  const auto* cls = type_class(type);
  UnorderedMap<const DexMethod*, size_t> vindex;
  size_t nv = 0;
  std::map<std::pair<const DexString*, const DexProto*>, size_t> mir_order;
  if (cls != nullptr) {
    for (const auto* m : cls->get_vmethods()) {
      vindex[m] = nv++;
    }
    size_t mnext = 0;
    UnorderedSet<const DexType*> seen;
    walk_interface_closure(
        *cls->get_interfaces(), seen,
        [&](const DexType* /*intf*/, const DexClass* icls) {
          if (icls == nullptr) {
            return;
          }
          for (const auto* im : icls->get_vmethods()) {
            mir_order.emplace(std::make_pair(im->get_name(), im->get_proto()),
                              mnext++);
          }
        });
  }
  const auto key = [&](const VirtualScope* s) -> size_t {
    const auto* td = s->top_def();
    auto vit = vindex.find(td);
    if (vit != vindex.end()) {
      return vit->second;
    }
    auto mit = mir_order.find(std::make_pair(td->get_name(), td->get_proto()));
    return nv + (mit != mir_order.end() ? mit->second : mir_order.size());
  };
  std::stable_sort(scopes.begin(), scopes.end(),
                   [&](const VirtualScope* a, const VirtualScope* b) {
                     return key(a) < key(b);
                   });
}

} // namespace

VirtualScopes::VirtualScopes(const Scope& scope) {
  mog::GraphConfig cfg;
  cfg.include_miranda = true;
  // Mirandas here are consumed only for `scope`'s own hierarchy, so restrict
  // synthesis to scope U external, which avoids make_method_downcast side
  // effects on other stores' classes.
  cfg.miranda_within_scope = true;
  const auto graph = mog::build_graph(scope, cfg);
  const ClassHierarchy hierarchy = build_type_hierarchy(scope);
  const auto dfs_order = number_classes_in_preorder(hierarchy);
  const auto escaped = compute_escaped_types(dfs_order, hierarchy);

  const auto order_of = [&](const DexMethod* m) {
    auto it = dfs_order.find(m->get_class());
    return it != dfs_order.end() ? it->second
                                 : std::numeric_limits<size_t>::max();
  };
  const auto is_escaped = [&](const DexType* t) {
    return escaped.count(t) != 0;
  };

  for (const auto& [root, members] :
       group_by_dispatch_root(*graph, dfs_order)) {
    // `root` (the topmost dispatch root) stays methods[0]; sort the remaining
    // members by hierarchy pre-order. Sorting the whole vector would instead
    // sink an external root (no dfs_order -> max) to the end.
    std::vector<const DexMethod*> family{root};
    for (const auto* m : members) {
      if (m != root) {
        family.push_back(m);
      }
    }
    std::sort(family.begin() + 1, family.end(),
              [&](const DexMethod* a, const DexMethod* b) {
                return order_of(a) < order_of(b);
              });
    const auto intfs = collect_interfaces(*graph, family);

    const auto* type = root->get_class();
    auto vs = std::unique_ptr<VirtualScope>(new VirtualScope());
    vs->m_top_def = root;
    vs->m_has_def = std::any_of(family.begin(), family.end(),
                                [](const DexMethod* m) { return m->is_def(); });
    // A scope is escaped if any member's class is in the escaped set (branch
    // touching an unresolvable interface).
    vs->m_escaped =
        std::any_of(family.begin(), family.end(), [&](const DexMethod* m) {
          return is_escaped(m->get_class());
        });
    vs->m_interfaces.insert(intfs.begin(), intfs.end());
    // Non-virtual: a lone root, no interface, not escaped. Restricted to
    // internal-rooted scopes: a scope rooted at an external method (e.g. a
    // java.lang.Object method) stays a plain virtual scope rather than being
    // classified non-virtual.
    const auto* root_cls = type_class(type);
    const bool root_internal = root_cls != nullptr && !root_cls->is_external();
    vs->m_non_virtual = root_internal && family.size() == 1 && intfs.empty() &&
                        !is_escaped(type);
    vs->m_methods = std::move(family);
    m_by_root[type].push_back(vs.get());
    m_storage.push_back(std::move(vs));
  }

  for (auto&& [type, scopes] : UnorderedIterable(m_by_root)) {
    sort_scopes_rooted_at(type, scopes);
  }
}

const std::vector<const VirtualScope*>& VirtualScopes::at(
    const DexType* type) const {
  auto it = m_by_root.find(type);
  if (it != m_by_root.end()) {
    return it->second;
  }
  static const std::vector<const VirtualScope*> empty;
  return empty;
}

const VirtualScope* VirtualScopes::find(const DexMethod* meth) const {
  const auto* type = meth->get_class();
  while (type != nullptr) {
    for (const auto* scope : at(type)) {
      const auto* td = scope->top_def();
      if (td->get_name() == meth->get_name() &&
          td->get_proto() == meth->get_proto()) {
        return scope;
      }
    }
    const auto* cls = type_class(type);
    if (cls == nullptr) {
      break;
    }
    type = cls->get_super_class();
  }
  return nullptr;
}

void VirtualScopes::walk_interface_scopes(
    const std::function<void(const DexString*,
                             const DexProto*,
                             const std::vector<const VirtualScope*>&,
                             const TypeSet&)>& walker) const {
  // Group interface-implementing scopes by (top-def name, proto). The ordering
  // (dexstrings then dexprotos comparator) is behaviorally significant
  // because each group the renamer renames advances a seed shared by all
  // groups. Scope order WITHIN a group is irrelevant (all scopes in a group
  // are renamed to one shared name).
  std::map<const DexString*,
           std::map<const DexProto*,
                    std::pair<std::vector<const VirtualScope*>, TypeSet>,
                    dexprotos_comparator>,
           dexstrings_comparator>
      groups;
  for (const auto& s : m_storage) {
    if (!s->implements_interface()) {
      continue;
    }
    const auto* td = s->top_def();
    auto& entry = groups[td->get_name()][td->get_proto()];
    entry.first.push_back(s.get());
    for (const auto* i : UnorderedIterable(s->implemented_interfaces())) {
      entry.second.insert(i);
    }
  }
  for (const auto& [name, protos] : groups) {
    for (const auto& [proto, entry] : protos) {
      walker(name, proto, entry.first, entry.second);
    }
  }
}

} // namespace virtual_scope
