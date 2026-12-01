/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <memory>
#include <optional>
#include <vector>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "IRInstruction.h"

namespace method_splitting_impl {

/*
 * Reaching definitions over a cold region's own control-flow subgraph, as the
 * split method extracted from it would see them.
 *
 * An exit is a block outside the region that control reaches when it leaves;
 * the split returns there. At an exit, the analysis answers, for a tracked
 * register, which instructions of the region last wrote it (`defs_at`).
 *
 * Paths that leave the region are not followed even if they return to it:
 * such a path does not exist inside the split. A throw edge carries the state
 * at the end of its block, which is the state where the throw happens: an
 * instruction that may throw ends its block, and a result it has is written
 * by a `move-result*` in the next block.
 *
 * The answers bound what the split returns, so every approximation errs
 * toward reporting a definition: a false positive costs a refused candidate.
 */
class RegionReachingDefs {
 public:
  // The analysis of the region `region_blocks`, entered at `entry_block`, one
  // of them. nullopt for a region it cannot answer for: control can enter it
  // at another block, or it holds a `load-param`, which places a handed-in
  // value without reading a register. `regs` are the registers the queries ask
  // about; a wide value is named by its low register. One fixpoint answers
  // every exit.
  static std::optional<RegionReachingDefs> make(
      const std::vector<cfg::Block*>& region_blocks,
      cfg::Block* entry_block,
      const UnorderedSet<reg_t>& regs);

  ~RegionReachingDefs();
  RegionReachingDefs(RegionReachingDefs&&) noexcept;
  RegionReachingDefs& operator=(RegionReachingDefs&&) noexcept;

  struct ExitDefs {
    // The region's instructions that last wrote the register on some path to
    // the exit. A move counts as a writer itself; it is not traced back to
    // what its source held.
    UnorderedSet<const IRInstruction*> writers;
  };
  // `exit` is a block outside the region that a member branches, falls or
  // throws to.
  ExitDefs defs_at(cfg::Block* exit, reg_t reg) const;

 private:
  RegionReachingDefs(const std::vector<cfg::Block*>& region_blocks,
                     cfg::Block* entry_block,
                     const UnorderedSet<reg_t>& regs);

  struct Analysis;
  // The tracked registers' held definitions where control leaves for `exit`.
  struct AtExit {
    UnorderedMap<reg_t, ExitDefs> defs;
  };
  const AtExit& at(cfg::Block* exit) const;

  UnorderedSet<reg_t> m_regs;
  std::unique_ptr<Analysis> m_analysis;
  mutable UnorderedMap<const cfg::Block*, AtExit> m_at_exit;
};

} // namespace method_splitting_impl
