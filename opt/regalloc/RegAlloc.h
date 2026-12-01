/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class DexMethod;

namespace regalloc {

class RegAllocPass : public Pass {
 public:
  RegAllocPass() : Pass("RegAllocPass") {}

  std::string get_config_doc() override {
    return "Assigns virtual registers to Dex registers, placing parameters "
           "at the end of each method's register frame and inserting moves "
           "when instructions need low-numbered or consecutive registers. "
           "Keep its final run after passes that introduce new registers.";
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
        {MethodRegister, Establishes},
    };
  }

  void bind_config() override {
    // run_pass reads this option from the pass's JSON config itself; this
    // bind() only declares and documents it.
    bool unused;
    bind("live_range_splitting", false, unused,
         "Leave this off: live-range splitting in the register allocator "
         "is known to be broken. When allocation would otherwise spill a "
         "register, this mode can try splitting its live range instead.");
    trait(Traits::Pass::atleast, 1);
  }

  void eval_pass(DexStoresVector& stores,
                 ConfigFiles& conf,
                 PassManager& mgr) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  size_t m_run{0}; // Which iteration of `run_pass`.
  size_t m_eval{0}; // How many `eval_pass` iterations.
};

} // namespace regalloc
