/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <iosfwd>
#include <memory>
#include <optional>
#include <vector>

#include <boost/functional/hash.hpp>
#include <sparta/S_Expression.h>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexClass.h"

/*
 * What external methods do with the values they are given. These summaries
 * let an analysis follow values through external methods whose code it cannot
 * see, such as the methods of the JDK collections.
 *
 * A summary describes one method in terms of its arguments and of the
 * contents of their slots. A slot is the set of values an object holds in one
 * role: the elements of a collection or of an array, the keys or the values of
 * a map. For example, `Map.get(Object)` compares its argument with the map's
 * keys and may return one of the map's values:
 *
 *   ("Ljava/util/Map;.get:(Ljava/lang/Object;)Ljava/lang/Object;"
 *    ((compare (arg #1) (key (arg #0)))
 *     (return (val (arg #0)))))
 *
 * Effects, where `(arg #i)` names argument i (the receiver of an instance
 * method is argument 0) and `(elem (arg #i))`, `(key (arg #i))`,
 * `(val (arg #i))` and `(array (arg #i))` name a slot of argument i:
 *
 *   (insert S V)   the values V are added to slot S, e.g. `Collection.add`.
 *   (compare A B)  the values A and B are compared with `equals`, `hashCode`
 *                  or `compareTo`, e.g. `Collection.contains`.
 *   (instance-of V T)
 *                  the method tests whether the values V are instances of the
 *                  type T and calls methods of T on those that are, e.g.
 *                  `AbstractList.equals` tests whether its argument is a
 *                  `List` and then iterates it.
 *   (observe V)    the method may depend on the type, identity or string form
 *                  of V, or keep V where no summary follows it, e.g.
 *                  `AbstractCollection.toString` observes the elements.
 *   (inert V)      the method does none of the above with V and does not
 *                  return it; it may call `hashCode` on it.
 *   (return V)     the method may return the values V; each `return` clause
 *                  adds possible results.
 *   (return (view (arg #i) (S1 T1) ...))
 *                  the method returns an object that shares its slots with
 *                  argument i: its slot S1 is argument i's slot T1, e.g.
 *                  `Map.keySet` is `(view (arg #0) (elem key))`. T1 =
 *                  `entries` makes slot S1 hold the map's entries, whose key
 *                  and value are the map's keys and values (`Map.entrySet`).
 *                  A slot written `(S1 T1 (fill U1 ...))` also fills argument
 *                  i's slots U1 ... with values the method was not given
 *                  whenever something is put into S1. For example,
 *                  `Collections.newSetFromMap` is `(view (arg #0) (elem key
 *                  (fill val)))`: adding `x` to the set stores `x` as a key of
 *                  the map and `Boolean.TRUE` as its value.
 *   (return (fresh (S1 V1) ...))
 *                  the method returns an object that no argument reaches and
 *                  whose slot S1 holds the values V1: a new object, or one
 *                  nothing can add to, like `Collections.emptyList()`.
 *
 * Every reference argument appears in at least one effect, so a summary
 * cannot forget one. A reference result that no `return` clause describes is
 * a value that was not given to the method. A method without a summary may do
 * anything with its arguments.
 *
 * A summary of an interface or superclass method is a contract. It applies to
 * an object in two cases only. Either the object's class is exactly one of the
 * modeled classes, whose implementations keep every contract of their
 * supertypes, or a summarized method returned it, as a `fresh` result or as
 * a view of an object that qualifies, like the `keySet` view of a modeled
 * map. A JDK class that does not keep a contract, such as `IdentityHashMap`,
 * which compares keys by identity, is not modeled.
 */
namespace library_summaries {

enum class Slot : uint8_t { kElem, kKey, kVal, kArray };

// Argument `arg`, or the contents of its slot `slot`.
struct Value {
  uint16_t arg;
  std::optional<Slot> slot;

  bool operator==(const Value&) const = default;
};

struct Insert {
  Value into;
  Value from;

  bool operator==(const Insert&) const = default;
};

struct Compare {
  Value lhs;
  Value rhs;

  bool operator==(const Compare&) const = default;
};

struct InstanceOf {
  Value value;
  const DexType* type;

  bool operator==(const InstanceOf&) const = default;
};

// One slot of a view: the base's slot `base_slot`, or, when `base_slot` is
// unset, the entries of the base map. Putting values into this slot also puts
// values the method was not given into the base's slots `filled`.
struct ViewSlot {
  Slot slot;
  std::optional<Slot> base_slot;
  std::vector<Slot> filled;

  bool operator==(const ViewSlot&) const = default;
};

struct View {
  uint16_t base;
  std::vector<ViewSlot> slots;

  bool operator==(const View&) const = default;
};

struct FreshSlot {
  Slot slot;
  Value from;

  bool operator==(const FreshSlot&) const = default;
};

struct Fresh {
  std::vector<FreshSlot> slots;

  bool operator==(const Fresh&) const = default;
};

struct Summary {
  std::vector<Insert> inserts;
  std::vector<Compare> compares;
  std::vector<InstanceOf> instance_ofs;
  std::vector<Value> observes;
  std::vector<Value> inerts;
  std::vector<Value> returns;
  std::vector<View> returned_views;
  std::vector<Fresh> returned_fresh;

  bool operator==(const Summary&) const = default;

  static Summary from_s_expr(const sparta::s_expr& expr);
};

sparta::s_expr to_s_expr(const Summary& summary);

class LibrarySummaries {
 public:
  // Loads the summaries in `input` for methods that external classes declare.
  // Records which of `modeled_classes` are loaded as external classes. A
  // summary that does not fit its method's prototype, or two summaries of one
  // method, are errors.
  LibrarySummaries(std::istream& input,
                   const std::vector<std::string_view>& modeled_classes);

  // The summaries of the JDK methods that ship with Redex.
  static LibrarySummaries load_java();

  // The summary of exactly `method`, or null; for a static or direct call.
  const Summary* find(const DexMethodRef* method) const;

  // The summary of a virtual or interface call of `method` on an object whose
  // class is exactly `receiver_class`. A null `receiver_class` does not mean
  // that the receiver is unknown: the caller must know that a summary
  // describes the receiver as `fresh` or as a view of a qualifying base
  // object. The closest summary up the superclasses wins; without one, the
  // most specific summaries among the interfaces, if they agree. Null when the
  // class is not modeled, no summary applies, or the most specific ones
  // disagree.
  const Summary* find_virtual(const DexMethodRef* method,
                              const DexType* receiver_class) const;

  bool is_modeled(const DexType* type) const {
    return m_modeled_classes.contains(type);
  }

  // The types the summaries' `instance-of` effects test values against,
  // sorted, like `List` for `AbstractList.equals`.
  const std::vector<const DexType*>& tested_types() const {
    return m_tested_types;
  }

  size_t size() const { return m_summaries.size(); }

  // How many entries were dropped after reading because their method
  // reference has no definition, like a method the app's SDK lacks. Entries
  // skipped while reading, for a method nothing references or a class that is
  // not loaded as external, are not counted. None of them applies anywhere.
  size_t ignored() const { return m_ignored; }

 private:
  const Summary* lookup_virtual(const DexMethodRef* method,
                                const DexType* start) const;

  UnorderedMap<const DexMethodRef*, Summary> m_summaries;
  // What `find_virtual` found, by method and the class the search starts at.
  std::unique_ptr<InsertOnlyConcurrentMap<
      std::pair<const DexMethodRef*, const DexType*>,
      const Summary*,
      boost::hash<std::pair<const DexMethodRef*, const DexType*>>>>
      m_virtual_summaries = std::make_unique<InsertOnlyConcurrentMap<
          std::pair<const DexMethodRef*, const DexType*>,
          const Summary*,
          boost::hash<std::pair<const DexMethodRef*, const DexType*>>>>();
  size_t m_ignored{0};
  UnorderedSet<const DexType*> m_modeled_classes;
  std::vector<const DexType*> m_tested_types;
};

} // namespace library_summaries
