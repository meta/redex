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

  // Types the operands of invoke-polymorphic and invoke-custom by their
  // call-site prototypes, gives them contiguous registers when they need the
  // range form, and treats const-method-handle and const-method-type as
  // object constants. It needs nothing else for dex 037 or 038: it types the
  // operands of invoke-super and invoke-static to an interface method from
  // the method reference like those of other method invokes, allocates an
  // interface's default and static methods like any other code, and never
  // reads the encoded values of static fields or annotations, where dex 038
  // allows method handles and method types.
  int pass_support_dex_version() override {
    return dex_version::kConstMethodHandles;
  }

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
        // Allocates the registers of every method, including those marked
        // no_optimizations; passes after it may rewrite them too.
        {NoOptimizationsCodeUnchanged, Destroys},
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
