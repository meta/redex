/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

class NopperPass : public Pass {
 public:
  NopperPass() : Pass("NopperPass") {}

  std::string get_config_doc() override {
    return "Testing aid that injects extra code into a random fraction of "
           "the app's basic blocks, to measure how added code affects app "
           "size and speed. Once it has run, even with `probability` 0, "
           "later `LocalDcePass` runs no longer delete `nop` instructions.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {NoUnreachableInstructions, Preserves},
        {RenameClass, Preserves},
    };
  }

  void bind_config() override {
    bind("probability", 0.0f, m_probability,
         "Fraction, from 0 to 1, of the eligible basic blocks across the "
         "whole app that get injected code, rounded to a whole number of "
         "blocks; 0 inserts nothing.");
    bind("complex", false, m_complex,
         "Adds one helper class per dex and inserts, in each selected "
         "block, a call to its recursive never-inlined Fibonacci method "
         "plus some arithmetic and a static field write, adding code size "
         "and runtime work. Resource R classes and methods with monitor "
         "instructions are skipped.");
  }

  void eval_pass(DexStoresVector& stores,
                 ConfigFiles& conf,
                 PassManager& mgr) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  float m_probability{0}; // How many percent of blocks to infect
  bool m_complex{false};
  std::optional<ReserveRefsInfoHandle> m_reserved_refs_handle;
};
