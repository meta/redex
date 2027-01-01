/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

/*
 * Breaks throw-catch loops (see ThrowCatchLoops.h), so that ART compiles
 * methods that it would otherwise leave to the interpreter. The throws that may
 * close a loop get a new catch block, which goes on to the same code as the
 * handler they went to. The new block is
 * - a copy of the handler's `move-exception`, if the handler starts with one.
 *   The handler is split right after it, so what heads the loop is the code
 *   after the `move-exception`, which is no catch block.
 * - a `nop` otherwise, since a copy of the handler's first instruction could
 *   branch or throw into the loop and head it again. The `nop` goes to the
 *   handler, so ART no longer takes the handler itself for a catch block.
 *
 * The pass must run after every pass that changes control flow, which could
 * make such a loop again: DedupBlocksPass, for one, would merge the new catch
 * blocks back. It may run after register allocation, since it uses no new
 * register.
 *
 * The source blocks of a new catch block and its handler are capped by what
 * their predecessors allow (`source_blocks::scale_source_blocks`).
 */
class BreakThrowCatchLoopsPass : public Pass {
 public:
  struct Stats {
    // Counted before the pass changes a method; a later round can find more.
    size_t loop_headers_found{0};
    size_t catch_blocks_added{0};
    // An edge moved in two rounds counts twice.
    size_t throw_edges_moved{0};

    Stats& operator+=(const Stats& that) {
      loop_headers_found += that.loop_headers_found;
      catch_blocks_added += that.catch_blocks_added;
      throw_edges_moved += that.throw_edges_moved;
      return *this;
    }
  };

  BreakThrowCatchLoopsPass() : Pass("BreakThrowCatchLoopsPass") {}

  std::string get_config_doc() override {
    return "Breaks loops that ART takes to be headed by a catch block, since "
           "it compiles no method that has one (statistic "
           "`NotCompiledThrowCatchLoop`). The throws from inside the loop get "
           "a catch block of their own. Run it after DedupBlocksPass, "
           "ReduceGotosPass and every other pass that changes control flow.";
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

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  // Breaks the throw-catch loops of `method`, whose CFG must be built.
  static Stats process_method(DexMethod* method);
};
