/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ModelSpec.h"
#include "Pass.h"

namespace class_merging {

class AnonymousClassMergingPass : public Pass {
 public:
  AnonymousClassMergingPass() : Pass("AnonymousClassMergingPass") {}

  std::string get_config_doc() override {
    return "Merges anonymous classes (names ending in `$<digits>`, and D8 "
           "lambda classes) that share a superclass, or that extend "
           "`java.lang.Object` and implement the same interfaces, into fewer "
           "generated classes, grouping classes whose instance fields have "
           "the same counts of each kind. Only families with at least "
           "`global_min_count` candidates are considered; kept classes, "
           "classes with a static initializer or subclasses, `Throwable`s "
           "and classes the pass sees used reflectively are left alone.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  ModelSpec m_merging_spec;
  size_t m_global_min_count;
  size_t m_min_count;
  size_t m_max_count;
};

} // namespace class_merging
