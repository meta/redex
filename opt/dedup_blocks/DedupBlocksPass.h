/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DedupBlocks.h"
#include "Pass.h"

class DedupBlocksPass : public Pass {
 public:
  DedupBlocksPass() : Pass("DedupBlocksPass") {}

  std::string get_config_doc() override {
    return "Shares equivalent basic blocks within a method when they have "
           "the same control-flow targets. With `split_postfix`, it can also "
           "split off and share matching tails. A stack trace from shared "
           "code may report a line from another copy.";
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

  void bind_config() override {
    bind("method_blocklist", {}, m_config.method_blocklist,
         "Methods, given as full signatures such as "
         "`Lcom/example/Foo;.bar:(I)V`, that this pass leaves untouched. "
         "Entries that do not resolve to a method defined in the app are "
         "silently ignored.");
    bind("block_split_min_opcode_count",
         dedup_blocks_impl::Config::DEFAULT_BLOCK_SPLIT_MIN_OPCODE_COUNT,
         m_config.block_split_min_opcode_count,
         "When `split_postfix` is on, blocks with fewer instructions than "
         "this are not considered for tail splitting; raising it limits "
         "splitting to longer matches.");
    bind("split_postfix", true, m_config.split_postfix,
         "Splits matching tails off blocks that continue to the same "
         "targets, so Redex can share the tails even when the starts "
         "differ. Turning it off still allows equivalent whole blocks to "
         "merge.");
    bind("debug", false, m_config.debug,
         "Runs the pass on one thread and checks that each constructor "
         "call still has a single definition for its receiver before and "
         "after split and merge rounds. Use this to diagnose failures; the "
         "extra checks slow the pass down.");
    bind("dedup_fill_in_stack_trace", false, m_config.dedup_fill_in_stack_trace,
         "Lets Redex merge otherwise eligible blocks that can affect stack "
         "traces, including blocks that construct an exception or call "
         "`fillInStackTrace`. This can save more code, but a stack trace "
         "may show the line from another copy.");
    bind("max_iteration", 10, m_config.max_iteration,
         "Caps the split-and-merge rounds per method, but Redex always "
         "tries the first round, even at zero. Raising the cap can find "
         "more shared code at the cost of build time.");
  }

 private:
  void report_stats(PassManager& mgr, const dedup_blocks_impl::Stats& stats);
  dedup_blocks_impl::Config m_config;
};
