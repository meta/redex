/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class ProcessUsesNamesAnnoPass : public Pass {
 public:
  struct Metrics {
    int32_t used_classes{0};
    int32_t used_classes_by_subclass{0};
    int32_t used_classes_by_field{0};
    int32_t used_fields{0};
    int32_t used_methods{0};
    int32_t uses_names_anno{0};
    int32_t uses_names_trans_anno{0};
  };

  ProcessUsesNamesAnnoPass() : Pass("ProcessUsesNamesAnnoPass") {}

  std::string get_config_doc() override {
    return "Protects the declared class of a parameter marked with "
           "`uses_names_annotation` or `uses_names_trans_annotation`, along "
           "with its members and its subclasses or implementors, from "
           "renaming; the transitive marker also follows instance field "
           "types. Run it before renaming; it does not make annotated types "
           "keep roots.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  void bind_config() override {
    bind("uses_names_annotation",
         DexType::get_type("Lcom/facebook/redex/annotations/UsesNames;"),
         m_uses_names_annotation,
         "Use this annotation on a method parameter to protect its "
         "declared class, its members and its subclasses or implementors "
         "from renaming. This marker does not follow field types.");
    bind("uses_names_trans_annotation",
         DexType::get_type(
             "Lcom/facebook/redex/annotations/UsesNamesTransitive;"),
         m_uses_names_trans_annotation,
         "Like `uses_names_annotation`, but also protects the classes of "
         "instance fields from renaming, recursively. The walk stops at "
         "classes that are already marked, including by "
         "`uses_names_annotation`, so avoid mixing the two markers on the "
         "same types.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  const DexType* m_uses_names_annotation;
  const DexType* m_uses_names_trans_annotation;
};
