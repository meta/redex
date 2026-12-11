/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L08: moves companion methods into the outer class, even those
// kept only with allowshrinking and allowobfuscation.
class KotlinCompanionOptimizationPass : public Pass {
  struct Stats {
    size_t kotlin_candidate_companion_objects{0};
    size_t kotlin_untrackable_companion_objects{0};
    size_t kotlin_companion_objects_relocated{0};
    size_t kotlin_rejected_rooted_or_external{0};
    size_t kotlin_rejected_has_subclasses{0};
    size_t kotlin_rejected_not_companion{0};
    size_t kotlin_rejected_has_sfields{0};
    size_t kotlin_rejected_has_clinit{0};
    size_t kotlin_rejected_has_interfaces{0};
    size_t kotlin_rejected_has_ifields{0};
    size_t kotlin_rejected_non_object_super{0};
    size_t kotlin_rejected_no_outer_class{0};
    size_t kotlin_rejected_multiple_companion_sfields{0};
    size_t kotlin_rejected_invalid_init{0};
    size_t kotlin_rejected_method_not_relocatable{0};
    size_t kotlin_rejected_cross_store{0};
    void report(PassManager& mgr) const;
  };

 public:
  void bind_config() override {
    bind("do_not_relocate_companion_objects",
         {},
         m_do_not_relocate_list,
         "Do not relocate these companion objects");
  }
  KotlinCompanionOptimizationPass() : Pass("KotlinCompanionOptimizationPass") {}

  std::string get_config_doc() override {
    return "Moves eligible Kotlin companion methods to static methods on the "
           "enclosing class, rewrites calls, and removes the companion field "
           "and its initialization there. It skips stateful companions and "
           "those whose instance uses it cannot safely rewrite. Use "
           "`do_not_relocate_companion_objects` to exclude a companion or "
           "its enclosing class.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {};
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  std::vector<std::string> m_do_not_relocate_list;
};
