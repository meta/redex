/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <map>
#include <vector>

#include "DexClass.h"

namespace class_merging {

// A forwarding constructor `A.<init>(P) { super_ctor(this, P); }` that class
// merging gives a type A, for the super-type constructor `super_ctor` that
// relaxed inits of A invoke (see `constructor_analysis::RelaxedInit` and
// RelaxedInitForwarding).
struct RelaxedInitForwarder {
  DexMethod* super_ctor;
  // A's constructor with proto P, which is already such a forwarder, if any.
  DexMethod* existing_ctor;
};

// How relaxed inits instantiate a type.
struct RelaxedInits {
  // The forwarding constructors that merging the type requires, sorted by
  // super-type constructor.
  std::vector<RelaxedInitForwarder> forwarders;
  // The methods with such relaxed inits, sorted. The inlined constructor
  // bodies run there.
  std::vector<const DexMethod*> callers;
};

using RelaxedInitsByType =
    std::map<const DexType*, RelaxedInits, dextypes_comparator>;

// Number of types with a relaxed init that class merging cannot handle, by
// reason. Such a type is not merged.
struct RelaxedInitExclusions {
  // Redex does not generate the type tags, so the merged constructors do not
  // store the tag that a forwarding constructor passes.
  uint32_t type_tag_not_generated{0};
  // The invoked constructor does not resolve to a constructor of a super type,
  // or one constructor call initializes objects of different types.
  uint32_t unsupported{0};
  // The invoked constructor is external and neither public nor protected.
  uint32_t inaccessible{0};
  // The invoked constructor fails the RefChecker.
  uint32_t unsafe_refs{0};
  // Two invoked constructors share a proto, or the type already has a
  // constructor with that proto that is not their forwarder.
  uint32_t ctor_conflict{0};

  RelaxedInitExclusions& operator+=(const RelaxedInitExclusions& other) {
    type_tag_not_generated += other.type_tag_not_generated;
    unsupported += other.unsupported;
    inaccessible += other.inaccessible;
    unsafe_refs += other.unsafe_refs;
    ctor_conflict += other.ctor_conflict;
    return *this;
  }
};

} // namespace class_merging
