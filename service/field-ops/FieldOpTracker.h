/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexClass.h"

namespace field_op_tracker {

struct FieldStats {
  // Number of reads of a field in the entire program: instructions, method
  // handles in static field values and annotations, and other references to
  // the field in annotations.
  size_t reads{0};
  // Number of writes of a field in the entire program: instructions and method
  // handles in static field values and annotations.
  size_t writes{0};
  // Number of instructions which write this field inside of a <clinit> or
  // <init> of the same declaring type, where the field is static for <clinit>
  // and an instance field accessed via the receiver parameter for <init>.
  // init_writes are also included in writes.
  size_t init_writes{0};

  FieldStats& operator+=(const FieldStats& that) {
    reads += that.reads;
    writes += that.writes;
    init_writes += that.init_writes;
    return *this;
  }
};

// Certain types don't have lifetimes, or at least nobody should depend on them.
class TypeLifetimes {
 private:
  UnorderedSet<const DexType*> m_ignored_types;
  const DexType* m_java_lang_Enum;

 public:
  TypeLifetimes();
  bool has_lifetime(const DexType* t) const;
};

using FieldStatsMap = UnorderedMap<DexField*, FieldStats>;

FieldStatsMap analyze(const Scope& scope);

// Summarizes what the field writes of a scope may store, through field
// instructions or through method handles that put a field, in code or outside
// it. The code of a method marked `no_optimizations` may not be the code that
// runs, so each field that code writes counts as receiving any value, and a
// marked constructor may keep a reference to the object it initializes.
// Relies on L07, L08: Redex assumes the app protects runtime-only accesses
// with a keep rule without `allowshrinking`. RemoveUnusedFieldsPass rewrites
// a field's accesses only if it may both delete and rename the field.
struct FieldWrites {
  // All fields to which some potentially non-zero value is written.
  ConcurrentSet<DexField*> non_zero_written_fields;
  // All fields to which some non-vestigial object is written.
  // We say an object is "vestigial" when the only escaping reference to it is
  // stored in a particular field. In other words, the only way to retrieve and
  // observe such an object is by reading from that field. Then, if that field
  // is unread, we can remove the iput/sput to it, as it is not possible that
  // the object's lifetime can be observed by a weak reference, at least after
  // the storing method returns.
  ConcurrentSet<DexField*> non_vestigial_objects_written_fields;
};

void analyze_writes(const Scope& scope,
                    const FieldStatsMap& field_stats,
                    const TypeLifetimes* type_lifetimes,
                    FieldWrites* res);
} // namespace field_op_tracker
