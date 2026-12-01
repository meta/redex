/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConstantPropagation.h"
#include "ConstantPropagationAnalysis.h"
#include "ConstantPropagationTransform.h"
#include "Pass.h"

class ConstantPropagationPass : public Pass {
 public:
  ConstantPropagationPass() : Pass("ConstantPropagationPass") {}

  std::string get_config_doc() override {
    return "Uses values known within a method to prune unreachable branches "
           "and switch cases, skip branches with known outcomes, and replace "
           "some computations with constant loads. With "
           "`track_constructor_fields`, it can remove redundant field writes "
           "in constructors. Schedule `ReserveAreEqualRefPass` after the "
           "last pass that runs constant propagation, to leave room in each "
           "dex for the `Object.equals` reference that rewriting Kotlin "
           "equality checks can add.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NeedsAreEqualRefReservation, Establishes},
        {NoResolvablePureRefs, Preserves},
    };
  }

  void bind_config() override {
    bind("replace_moves_with_consts",
         true,
         m_config.transform.replace_moves_with_consts,
         "Replaces a register move with a constant load when the copied "
         "value is known. This can make the old value dead, but a constant "
         "load can take more dex code units than the move it replaces.");
    bind("remove_dead_switch", true, m_config.transform.remove_dead_switch,
         "Removes switch cases that the analysis proves cannot be taken. "
         "It can redirect an unreachable default to the most common "
         "surviving target and replace a switch with one reachable target "
         "by an unconditional jump. Turning this off skips that pruning, "
         "but does not disable conditional-branch pruning.");
    bind("track_constructor_fields", false, m_config.track_constructor_fields,
         "In constructors, track the class's own fields from their zero "
         "initial values until `this` may escape, so that redundant stores to "
         "them are removed and reads of them become constants.");
  }

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

 private:
  constant_propagation::Config m_config;
};
