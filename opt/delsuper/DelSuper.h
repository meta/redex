/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L08: deletes overrides that only call super, even those kept only
// with allowshrinking, once their callers call the superclass method.
class DelSuperPass : public Pass {
 public:
  DelSuperPass() : Pass("DelSuperPass") {}

  std::string get_config_doc() override {
    return "Deletes overriding methods whose whole body calls the same "
           "method on the superclass with the same arguments and returns its "
           "result, so the inherited implementation is used directly. Calls "
           "that named a deleted method are redirected to the superclass "
           "method, which may be made public along with its class; methods "
           "kept by keep rules, forwarders to interface default methods, "
           "methods marked no_optimizations and the forwarders those methods "
           "name are left alone.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
