/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "CheckCastConfig.h"
#include "Pass.h"

namespace check_casts {

class RemoveRedundantCheckCastsPass : public Pass {
 public:
  RemoveRedundantCheckCastsPass() : Pass("RemoveRedundantCheckCastsPass") {}

  std::string get_config_doc() override {
    return "Removes casts that are known to succeed, including casts of "
           "null, and inserts a move if the result uses a different "
           "register. With `weaken`, Redex can also relax casts to a type "
           "their later uses accept, which can make more casts removable.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  CheckCastConfig m_config;
};

} // namespace check_casts
