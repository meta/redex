/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class BranchPrefixHoistingPass : public Pass {
 public:
  BranchPrefixHoistingPass() : Pass("BranchPrefixHoistingPass") {}

  std::string get_config_doc() override {
    return "Moves identical opening instructions from all arms of an `if` or "
           "`switch` to before the branch, so the code appears only once. "
           "After register allocation, Redex skips moves that would need a "
           "scratch register to save the branch condition. If a moved "
           "instruction throws, the reported line may come from a different "
           "arm.\n\n"
           "Block profiling records which basic blocks of the app run. The "
           "`--enable-instrument-pass` command-line flag turns on two "
           "hoisting limits, so that the profile can still tell the arms of a "
           "branch apart. `InstrumentPass` turns the limits off after "
           "inserting its profiling code. The `instrument_pass_enabled` "
           "config option enables profiling when `InstrumentPass` is in the "
           "pass list but does not turn on the limits.\n\n"
           "Source blocks are profile markers in the code. For each block it "
           "profiles, `InstrumentPass` records which source blocks get credit "
           "for a reported hit on that block. It identifies each such source "
           "block by the method the code came from and the source block's ID "
           "in that method. A synthetic source block carries a placeholder ID "
           "instead of a real one, so `InstrumentPass` leaves it out.\n\n"
           "First, hoisting stops before any instruction whose opcode can "
           "throw, such as an instance field read. The check looks only at "
           "the opcode, so the read stays in its arm even if the object is "
           "known to be non-null or no arm has a source block.\n\n"
           "Suppose each arm has its own non-synthetic source block just "
           "before the field read, and suppose the read moved before the "
           "branch. Hoisting could also copy the arms' source blocks into the "
           "block before the branch. Under `--enable-instrument-pass`, Redex "
           "keeps the IDs of adjacent source blocks unless the "
           "`sb_consecutive_style` config option is set to `drop` or `max`. "
           "If the block before the branch kept a copied ID from each arm, "
           "one reported hit there would count for every arm. "
           "`InstrumentPass` puts code at the start of each profiled arm to "
           "record that it ran. If the read moved but the source blocks "
           "stayed in the arms, it could throw before any arm ran its "
           "profiling code. That run would leave no arm hit to show which "
           "path the original code would have taken.\n\n"
           "Second, suppose hoisting reaches the same return instruction in "
           "every arm. If even one arm has a non-synthetic source block, "
           "every arm keeps its return. Moving the return before the branch "
           "would make the arms unreachable. Redex would then delete the arms "
           "and their source blocks, so the profile could no longer tell "
           "which arm ran at this branch. When the returns must stay, earlier "
           "matching instructions whose opcode cannot throw can still move. "
           "For example, hoisting can move a common integer constant load "
           "before the branch while leaving each arm's return and source "
           "blocks in place. With only synthetic source blocks, or none, the "
           "matching return can move too.\n\n"
           "`ShrinkerPass` and the inliner use the same hoisting code, so the "
           "same limits apply when their `run_branch_prefix_hoisting` option "
           "is enabled. `TailDuplicationPass` makes no changes to code under "
           "`--enable-instrument-pass`, even if its own "
           "`run_branch_prefix_hoisting` option is on.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
        {NoUnreachableInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {RenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
