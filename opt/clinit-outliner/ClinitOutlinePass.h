/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexUtil.h"
#include "Pass.h"

/**
 * Moves the body of each hot `<clinit>` into a new public static method
 * `clinit$outlined` of the same class and leaves the `<clinit>` as a single
 * call to it. The outlined method is marked dont_inline, so the inliner does
 * not fold it back, and its method-profile stats are derived from the
 * `<clinit>`'s.
 *
 * A `<clinit>` qualifies when the default baseline profile marks it hot and
 * its estimated size is at least `min_clinit_size` code units. Before that
 * profile is computed, `interaction_pattern`, if set, filters its configured
 * interactions, and `interaction_threshold_override`, if nonnegative,
 * replaces their appearance thresholds. Methods marked no_optimizations or
 * should_not_outline are skipped.
 *
 * The JVM spec allows a final static field to be stored only by its class's
 * `<clinit>`, so the pass clears ACC_FINAL on each final static field the
 * outlined body stores, and asserts that each such store's field ref names
 * the `<clinit>`'s class. Redex assumes its input keeps that rule, and the
 * pass assumes ResolveRefsPass ran earlier and bound field refs to their
 * definitions. Keeps L16: a `<clinit>` stays in place when it stores a final
 * static field whose keep rules do not allow changing it (see
 * `keep_allows_changes`), such as one that a keep rule without allowshrinking
 * matches, or one that a reflection call Redex sees names: reflection may
 * read that field's modifiers, so its ACC_FINAL must stay.
 *
 * Relies on L14: the initializer body runs one frame deeper.
 */
class ClinitOutlinePass : public Pass {
 public:
  ClinitOutlinePass() : Pass("ClinitOutlinePass") {}

  std::string get_config_doc() override {
    return "Moves eligible hot static initializer bodies into separate "
           "methods that ART can compile, leaving each initializer to call "
           "its outlined method. The helper inherits the original method's "
           "profile data, and static fields assigned by the moved code lose "
           "`final` if necessary. When keep rules forbid deleting or renaming "
           "a final static field that a static initializer stores, the pass "
           "does not move that initializer's body.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Destroys},
        {NoResolvablePureRefs, Preserves},
        {HasSourceBlocks, Preserves},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  int64_t m_min_clinit_size{0};
  std::string m_interaction_pattern;
  int64_t m_interaction_threshold_override{0};
};
