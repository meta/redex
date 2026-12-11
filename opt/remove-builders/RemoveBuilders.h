/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L14: removed allocations no longer fail.
class RemoveBuildersPass : public Pass {
 public:
  RemoveBuildersPass() : Pass("RemoveBuildersPass") {}

  std::string get_config_doc() override {
    return "Removes allocations of simple `Foo$Builder` classes by inlining "
           "builder calls and replacing fields with registers. Redex skips "
           "builders with subclasses or static members, builders in "
           "`blocklist`, and builders it cannot prove stay local. Run "
           "`RemoveUnreachablePass` afterwards to delete builder classes "
           "that become unused.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {};
  }

  void bind_config() override {
    bind("enable_buildee_constr_change", false, m_enable_buildee_constr_change,
         "Lets Redex remove a builder passed as the sole argument to a "
         "constructor such as `Foo(Foo.Builder b)`. Redex rewrites "
         "eligible calls to pass the builder's field values to a new "
         "constructor instead.");
    bind("blocklist", {}, m_blocklist);
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  UnorderedSet<const DexType*> m_builders;
  UnorderedSet<const DexType*> m_blocklist;
  bool m_enable_buildee_constr_change;

  std::vector<const DexType*> created_builders(DexMethod*);
  bool escapes_stack(const DexType*, DexMethod*);
};
