/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

namespace optimize_enums {

// Relies on L08: rewrites the uses of enums, even those kept only with
// allowshrinking, so their classes and values() methods can go.
// Relies on L19: helpers load enum names and constant string field values as
// literals when called, not in <clinit>.
// Relies on L28, which allows removing an enum's values() and
// valueOf(String), and with `inline_enum_values` its $values(), when only
// blanket keep rules keep them.
class OptimizeEnumsPass : public Pass {

 public:
  OptimizeEnumsPass() : Pass("OptimizeEnumsPass") {}

  std::string get_config_doc() override {
    return "Rewrites compiler-generated enum switches to use ordinals "
           "directly and removes unused `values()` and `valueOf()` methods "
           "when safe. With a positive `max_enum_size`, it also replaces "
           "eligible enum constants with boxed integers so their enum "
           "classes can be removed.";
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
  int m_max_enum_size;
  uint32_t m_enum_utils_split_size;
  bool m_skip_sanity_check;
  bool m_support_kt_19_enum_entries;
  bool m_inline_enum_values;
  bool m_box_enums_with_interfaces;
  bool m_box_enums_with_computed_fields;
  bool m_box_enums_with_object_fields;
  bool m_box_enums_with_several_ctors;
  bool m_box_enums_with_delegating_ctors;
  bool m_box_enums_without_values_array;
  std::vector<const DexType*> m_enum_to_integer_allowlist;
};

} // namespace optimize_enums
