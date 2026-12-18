/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ControlFlow.h"
#include "Pass.h"
#include "Trace.h"

class UpCodeMotionPass : public Pass {
 public:
  struct Stats {
    size_t instructions_moved{0};
    size_t branches_moved_over{0};
    size_t inverted_conditional_branches{0};
    size_t clobbered_registers{0};
    size_t skipped_branches{0};

    Stats& operator+=(const Stats& that) {
      instructions_moved += that.instructions_moved;
      branches_moved_over += that.branches_moved_over;
      inverted_conditional_branches += that.inverted_conditional_branches;
      clobbered_registers += that.clobbered_registers;
      skipped_branches += that.skipped_branches;
      return *this;
    }
  };

  UpCodeMotionPass() : Pass("UpCodeMotionPass") {}

  std::string get_config_doc() override {
    return "Removes a jump by moving simple assignments before an `if` when "
           "the other path overwrites the same registers before reading "
           "them. For example, it can set `x = 0` before the branch and "
           "overwrite it with `x = 1` only on the other path. It then deletes "
           "the block that held `x = 0`. When Redex runs with "
           "`--enable-instrument-pass`, the pass leaves that block and its "
           "assignments in place if the block holds a source block, a "
           "profiling marker. Deleting the block would drop that marker, so "
           "the profile could show the code after the `if` running without "
           "showing which path led there. `InstrumentPass` lifts this rule "
           "once it has inserted its profiling code. If it only replaces "
           "method calls (its `methods_replacement` strategy), or does not "
           "run at all, the rule lasts until Redex finishes.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {HasSourceBlocks, RequiresAndEstablishes},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void bind_config() override {
    bind("check_branch_hotness",
         false,
         m_check_if_branch_is_hot,
         "Don't move branch target blocks that are not hot");
  }

  static Stats process_code(bool is_static,
                            DexType* declaring_type,
                            DexTypeList* args,
                            IRCode*,
                            bool is_branch_hot_check);

 private:
  bool m_check_if_branch_is_hot;
  static bool gather_movable_instructions(
      cfg::Block* b, std::vector<IRInstruction*>* instructions);
  static bool gather_instructions_to_insert(
      cfg::Edge* branch_edge,
      cfg::Edge* goto_edge,
      std::vector<IRInstruction*>* instructions_to_insert);
  static bool is_hot(cfg::Block* b);
};
