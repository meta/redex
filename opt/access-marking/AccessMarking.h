/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L08: a class or member kept only with
// allowshrinking and allowobfuscation may be made final.
class AccessMarkingPass : public Pass {
 public:
  AccessMarkingPass() : Pass("AccessMarkingPass") {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {RenameClass, Preserves},
    };
  }

  std::string get_config_doc() override {
    return "This pass will mark class, methods, and fields final, when able to "
           "do so. This is generally advantageous for performance. It will "
           "also mark methods private when able to do so, for the same reason.";
  }

  void bind_config() override {
    bind("finalize_classes", true, m_finalize_classes,
         "Mark every non-abstract class as final.");
    bind("finalize_methods", true, m_finalize_methods,
         "Mark every non-abstract method as final.");
    bind("m_finalize_unwritten_fields", true, m_finalize_unwritten_fields,
         "Mark every unwritten non-final, non-volatile field as final.");
    bind("finalize_written_fields", false, m_finalize_written_fields,
         "Mark every written non-final, non-volatile field as final.");
    bind("privatize_methods", true, m_privatize_methods,
         "Mark every eligible method as private.");
    bind("mark_do_not_strip_as_final", false, m_mark_do_not_strip_as_final,
         "Mark methods with DoNotStrip as final.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  bool m_finalize_classes{true};
  bool m_finalize_methods{true};
  bool m_finalize_unwritten_fields{true};
  bool m_finalize_written_fields{false};
  bool m_privatize_methods{true};
  bool m_mark_do_not_strip_as_final{false};
};
