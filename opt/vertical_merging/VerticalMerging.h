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
 * checks, such as both classes having a `<clinit>`, or C having a `<clinit>`
 * that may have an effect outside C, can still drop it.
 */
class VerticalMergingPass : public Pass {
 public:
  VerticalMergingPass() : Pass("VerticalMergingPass") {}

  std::string get_config_doc() override {
    return "Merges a class with its only subclass when that subclass has no "
           "subclasses of its own and neither is a `Throwable`: the "
           "superclass is folded into the subclass unless something needs it "
           "as a distinct type, in which case an unreferenced subclass may be "
           "folded into it instead; later checks can still drop the pair. "
           "Classes tested with `instance-of` or listed in `blocklist` are "
           "never merged, nor are classes named in strings unless "
           "`unsafe_ignore_type_like_strings` is set. `merge_whole_chains` "
           "collapses longer single-child chains in one run. "
           "`MakePublicPass` must run after this pass.";
  }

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
    bind("blocklist", {}, m_blocklist,
         "Classes whose type descriptor contains any of these strings "
         "anywhere (for example `Lcom/example/Base;` or `/example/`) are "
         "never merged, in either direction. Matching uses the class's "
         "name at the time the pass runs, so it may differ from the source "
         "name if classes were already renamed.");
    bind("unsafe_ignore_type_like_strings", false,
         m_unsafe_ignore_type_like_strings,
         "By default a class whose name appears in a string (a "
         "`const-string`, a static field value or most annotation values, "
         "for example `\"com.example.Foo\"`) is never merged, since the "
         "string may be used to load it by name. This option removes that "
         "check without rewriting the strings, so such reflective lookups "
         "may fail after merging.");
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
