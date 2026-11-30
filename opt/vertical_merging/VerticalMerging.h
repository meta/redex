/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ClassHierarchy.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "Pass.h"

class XStoreRefs;

namespace resources {
class RClassReader;
} // namespace resources

/**
 * Merge classes vertically: when a class P has exactly one child C, the pass
 * picks the direction in which one of the two may absorb the other. The
 * don't-merge state that references give each class (`DontMergeState`), not
 * abstractness, picks the direction (`check_dont_merge_list`):
 * - P has no state and C is not kStrict: P is merged into C. An abstract P
 *   merges into a concrete C only if C defines each abstract method of P.
 * - Otherwise, if C has no state, P is not kStrict, and C is deletable and
 *   renamable, C is merged into P. An abstract C merges only if none of its
 *   methods has code.
 * - Otherwise the pair stays.
 * Example: for an abstract A with only child B, a `const-class A` whose value
 * is used other than as an `Array.newInstance` component type (kConditional
 * on A) makes B the candidate to merge into A, provided nothing references B;
 * with no reference to A, A is the candidate to merge into B.
 * `collect_can_merge` lists the remaining conditions on a pair, and later
 * checks, such as both classes having a `<clinit>`, can still drop it.
 */
class VerticalMergingPass : public Pass {
 public:
  VerticalMergingPass() : Pass("VerticalMergingPass") {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
        {NeedsEverythingPublic, Establishes}, // TT150850158
    };
  }

  void bind_config() override {
    bind("blocklist", {}, m_blocklist);
    bind("unsafe_ignore_type_like_strings", false,
         m_unsafe_ignore_type_like_strings);
    bind("merge_whole_chains", false, m_merge_whole_chains,
         "Repeat merging until no pair is left, so that a single-child chain "
         "collapses in one run instead of losing one class per run.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  size_t merge_round(Scope&,
                     const XStoreRefs&,
                     ClassHierarchy*,
                     const resources::RClassReader&,
                     PassManager&,
                     bool);
  void merge_classes(const Scope&, const UnorderedMap<DexClass*, DexClass*>&);

  void move_methods(DexClass*,
                    DexClass*,
                    bool,
                    UnorderedMap<DexMethodRef*, DexMethodRef*>*);
  void change_super_calls(const UnorderedMap<DexClass*, DexClass*>&);
  void change_init_calls(const Scope&,
                         const UnorderedMap<DexClass*, DexClass*>&);
  std::vector<std::string> m_blocklist;
  bool m_unsafe_ignore_type_like_strings{false};
  bool m_merge_whole_chains{false};
};
