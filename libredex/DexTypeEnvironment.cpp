/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexTypeEnvironment.h"

#include <algorithm>
#include <ostream>
#include <vector>

#include "Debug.h"
#include "DeterministicContainers.h"
#include "Show.h"

namespace dtv_impl {

bool implements(const DexClass* cls, const DexType* intf) {
  if (is_interface(cls)) {
    return false;
  }
  for (const auto* const interface : *cls->get_interfaces()) {
    if (interface == intf) {
      return true;
    }
  }

  auto* super_type = cls->get_super_class();
  auto* super_cls = type_class(cls->get_super_class());
  if ((super_cls != nullptr) && super_type != type::java_lang_Object()) {
    return implements(super_cls, intf);
  }
  return false;
}

/*
 * Every interface `type` implements: those its class declares, everything
 * those extend, and the same again for each super class. `implements` above
 * walks only the super class chain, so it cannot answer this.
 *
 * TypeSystem::get_implemented_interfaces computes the same thing, but building
 * a TypeSystem walks the whole scope, which is far too expensive to do per
 * join.
 */
void collect_interfaces(const DexType* type,
                        UnorderedSet<const DexType*>* out) {
  for (const auto* cls = type_class(type); cls != nullptr;
       cls = type_class(cls->get_super_class())) {
    for (const auto* const intf : *cls->get_interfaces()) {
      // Guard against re-walking a shared ancestor of a diamond.
      if (out->insert(intf).second) {
        collect_interfaces(intf, out);
      }
    }
  }
}

/*
 * The most specific interfaces both `l` and `r` implement. Empty means they
 * share none. More than one means they share several incomparable ones, so the
 * least upper bound is an intersection type that a single DexType cannot hold;
 * the caller must not collapse that case to Object.
 */
std::vector<const DexType*> find_common_interfaces(const DexType* l,
                                                   const DexType* r) {
  UnorderedSet<const DexType*> l_intfs;
  // An interface is castable to itself, and `collect_interfaces` reports only
  // what a type DECLARES. Without this the candidate set for an interface
  // operand is empty and the intersection below is silently one-sided.
  const auto* l_cls = type_class(l);
  if ((l_cls != nullptr) && is_interface(l_cls)) {
    l_intfs.insert(l);
  }
  collect_interfaces(l, &l_intfs);
  std::vector<const DexType*> shared;
  for (const auto* intf : UnorderedIterable(l_intfs)) {
    // check_cast walks r's super classes and its interface graph, so r's own
    // set does not need collecting.
    if (type::check_cast(r, intf)) {
      shared.push_back(intf);
    }
  }
  // Drop any candidate that a more specific candidate already implies, so that
  // e.g. sharing both Collection and Iterable still resolves, to Collection.
  std::vector<const DexType*> most_specific;
  for (const auto* intf : shared) {
    bool subsumed = false;
    for (const auto* other : shared) {
      if (other != intf && type::check_cast(other, intf)) {
        subsumed = true;
        break;
      }
    }
    if (!subsumed) {
      most_specific.push_back(intf);
    }
  }
  return most_specific;
}

/*
 * Try to find type on `l`'s parent chain that is also a parent of `r`.
 */
const DexType* find_common_super_class(const DexType* l, const DexType* r) {
  always_assert(l && r);
  if (l == r) {
    return l;
  }
  const auto* parent = l;
  while (parent != nullptr) {
    if (type::is_subclass(parent, r)) {
      return parent;
    }
    auto* parent_cls = type_class(parent);
    if (parent_cls == nullptr) {
      break;
    }
    parent = parent_cls->get_super_class();
  }
  return nullptr;
}

const DexType* find_common_type(const DexType* l, const DexType* r) {
  const DexClass* l_cls = type_class(l);
  const DexClass* r_cls = type_class(r);

  // One is interface, and the other implements it. This is answered from the
  // implementing class alone: it names the interface in its own interface
  // list, so the interface's own DexClass is not needed. Framework interfaces
  // often have none -- Lorg/apache/http/HttpEntity; left the Android SDK at
  // API 23 -- and bailing on that would send an answerable join to Top.
  if ((r_cls != nullptr) && !is_interface(r_cls) && implements(r_cls, l)) {
    return l;
  }
  if ((l_cls != nullptr) && !is_interface(l_cls) && implements(l_cls, r)) {
    return r;
  }

  if ((l_cls == nullptr) || (r_cls == nullptr)) {
    return nullptr;
  }

  const auto* parent = find_common_super_class(l, r);
  if ((parent == nullptr) || (type_class(parent) == nullptr)) {
    return nullptr;
  }
  if (parent != type::java_lang_Object()) {
    return parent;
  }

  // Reaching Object means the super class chain found nothing, but the chain
  // never looks at what the two operands both implement. That is often where
  // the real answer is: three classes that all implement HttpEntity and extend
  // Object share HttpEntity, not Object.
  auto shared = find_common_interfaces(l, r);
  if (shared.size() == 1) {
    return shared.front();
  }
  if (!shared.empty()) {
    // Several incomparable shared interfaces. The bound is an intersection
    // type, so there is no single answer and Top is the honest one.
    return nullptr;
  }

  // Nothing shared at all, so Object is genuinely the least upper bound.
  // Reporting it only in that case is load bearing: IRTypeChecker's
  // check_cast_helper treats Ljava/lang/Object; as an exact type and rejects
  // it against every other target but an interface or a class Redex does not
  // see in a non-strict check, so handing it back for a merge we simply
  // failed to resolve turns a legal program into a type error.
  return parent;
}

/*
 * Whether `type` is Object, or a class whose superclasses up to Object Redex
 * all knows.
 */
bool is_class_with_known_superclasses(const DexType* type) {
  while (type != type::java_lang_Object()) {
    const auto* cls = type_class(type);
    if (cls == nullptr || is_interface(cls) ||
        cls->get_super_class() == nullptr) {
      return false;
    }
    type = cls->get_super_class();
  }
  return true;
}

/*
 * Whether the innermost element type of array `type` is a primitive, or a
 * class whose superclasses Redex all knows; otherwise the join of `type` with
 * another type is Top. A dex file can name an array type without its element
 * type, so element types are looked up, not created.
 */
bool has_known_element_type(const DexType* type) {
  const auto* element_type = type::get_array_element_type(type);
  return element_type != nullptr &&
         (type::is_primitive(element_type) ||
          is_class_with_known_superclasses(element_type));
}

/*
 * The join of the array `array` with `type`, which is not an array: Object, as
 * for a class without interfaces, where Redex knows both (an interface by its
 * class, a class with all its superclasses), and nullptr otherwise. Every
 * array is also a Cloneable and a Serializable, but joining an array and
 * Cloneable to Cloneable would make the result depend on the order of joins:
 * (int[] + byte[]) + Cloneable gives Object, int[] + (byte[] + Cloneable)
 * would give Cloneable. Where Object, Cloneable and Serializable are defined,
 * joining as a class without interfaces adds no order dependence beyond what
 * the classes involved already have. Object is wider than what ART's verifier
 * merges an array and Cloneable to, but IRTypeChecker accepts any reference
 * where an interface is expected, so it rejects no code the verifier accepts.
 */
const DexType* find_common_type_with_array(const DexType* array,
                                           const DexType* type) {
  if (!has_known_element_type(array)) {
    return nullptr;
  }
  const auto* cls = type_class(type);
  return (cls != nullptr && is_interface(cls)) ||
                 is_class_with_known_superclasses(type)
             ? type::java_lang_Object()
             : nullptr;
}

/*
 * The join of two different arrays `l` and `r` of classes or primitives, as
 * ART's verifier merges them: by their component types, to one of them if it
 * is assignable from the other, and otherwise two classes to their closest
 * common superclass, with an array of primitives and any other array merged
 * to Object. For classes, that superclass is the same in every order of
 * merges, so it is the join where Redex knows the superclasses of both. Where
 * Redex does not, it cannot tell that superclass, nor that a join with a third
 * array gives the same one.
 *
 * An array of interfaces joins to Top (has_known_element_type): with another
 * array, what ART's verifier merges it to can depend on that order. For
 * classes C and D implementing I, merging C[] and D[] first gives Object[],
 * and Object[] with I[] stays Object[], but merging either with I[] first
 * gives I[]. No single type is right for every order.
 *
 * It works on the rank and the innermost element type, so it looks up no
 * component type that the input may not name.
 */
const DexType* find_common_array_type(const DexType* l, const DexType* r) {
  if (!has_known_element_type(l) || !has_known_element_type(r)) {
    return nullptr;
  }
  auto l_level = type::get_array_level(l);
  auto r_level = type::get_array_level(r);
  const auto* l_element = type::get_array_element_type(l);
  const auto* r_element = type::get_array_element_type(r);
  // At the lower of the two ranks, the components of the lower-ranked array
  // are its innermost elements; where the ranks differ, those of the other are
  // arrays.
  auto level = std::min(l_level, r_level);
  if ((l_level == level && type::is_primitive(l_element)) ||
      (r_level == level && type::is_primitive(r_element))) {
    // `l` != `r`: an array of a primitive and any other array merge to Object.
    return type::make_array_type(type::java_lang_Object(), level - 1);
  }
  // An array and a class, which no array extends, have Object in common.
  const auto* common = l_level != r_level
                           ? type::java_lang_Object()
                           : find_common_super_class(l_element, r_element);
  return common != nullptr ? type::make_array_type(common, level) : nullptr;
}

/*
 * The join SingletonDexTypeDomain describes: arrays by find_common_array_type,
 * an array and another type by find_common_type_with_array, other types by
 * find_common_type, and Top where these give no type.
 */
sparta::AbstractValueKind DexTypeValue::join_with(const DexTypeValue& other) {
  if (equals(other)) {
    return kind();
  }
  if (is_none()) {
    m_dex_type = other.get_dex_type();
    return sparta::AbstractValueKind::Value;
  } else if (other.is_none()) {
    return sparta::AbstractValueKind::Value;
  }

  const auto* l = get_dex_type();
  const auto* r = other.get_dex_type();
  const DexType* common_type;
  if (type::is_array(l) && type::is_array(r)) {
    common_type = find_common_array_type(l, r);
  } else if (type::is_array(l)) {
    common_type = find_common_type_with_array(l, r);
  } else if (type::is_array(r)) {
    common_type = find_common_type_with_array(r, l);
  } else {
    common_type = find_common_type(l, r);
  }
  if (common_type != nullptr) {
    m_dex_type = common_type;
    return sparta::AbstractValueKind::Value;
  }

  // Give up. Rewrite to top.
  clear();
  return sparta::AbstractValueKind::Top;
}

} // namespace  dtv_impl

std::ostream& operator<<(std::ostream& output, const DexType* dex_type) {
  output << show(dex_type);
  return output;
}

bool SmallSetDexTypeDomain::leq(const SmallSetDexTypeDomain& other) const {
  if (is_bottom()) {
    return true;
  }
  if (other.is_bottom()) {
    return false;
  }
  if (other.is_top()) {
    return true;
  }
  if (is_top()) {
    return false;
  }
  return m_types.is_subset_of(other.m_types);
}

bool SmallSetDexTypeDomain::equals(const SmallSetDexTypeDomain& other) const {
  if (is_bottom()) {
    return other.is_bottom();
  }
  if (is_top()) {
    return other.is_top();
  }
  return m_types.equals(other.m_types);
}

void SmallSetDexTypeDomain::join_with(const SmallSetDexTypeDomain& other) {
  if (is_top() || other.is_bottom()) {
    return;
  }
  if (other.is_top()) {
    set_to_top();
    return;
  }
  if (is_bottom()) {
    m_kind = other.m_kind;
    m_types = other.m_types;
    return;
  }
  m_types.union_with(other.m_types);
  if (m_types.size() > MAX_SET_SIZE) {
    set_to_top();
  }
}

void SmallSetDexTypeDomain::widen_with(const SmallSetDexTypeDomain& other) {
  if (is_top() || other.is_bottom()) {
    return;
  }
  if (other.is_top()) {
    set_to_top();
    return;
  }
  if (is_bottom()) {
    m_kind = other.m_kind;
    m_types = other.m_types;
    return;
  }
  if (m_types.size() + other.m_types.size() > MAX_SET_SIZE) {
    set_to_top();
    return;
  }
  join_with(other);
}

std::ostream& operator<<(std::ostream& out, const SingletonDexTypeDomain& x) {
  using namespace sparta;
  switch (x.kind()) {
  case AbstractValueKind::Bottom: {
    out << "_|_";
    break;
  }
  case AbstractValueKind::Top: {
    out << "T";
    break;
  }
  case AbstractValueKind::Value: {
    auto type = x.get_dex_type();
    out << (type ? show(*type) : std::string("<NONE>"));
    break;
  }
  }
  return out;
}

std::ostream& operator<<(std::ostream& out, const SmallSetDexTypeDomain& x) {
  using namespace sparta;
  switch (x.kind()) {
  case sparta::AbstractValueKind::Bottom: {
    out << "_|_";
    break;
  }
  case sparta::AbstractValueKind::Top: {
    out << "T";
    break;
  }
  case sparta::AbstractValueKind::Value: {
    out << x.get_types();
    break;
  }
  }
  return out;
}
