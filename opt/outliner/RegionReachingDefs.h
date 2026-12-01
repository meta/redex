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
 * Every tracked register starts with a pseudo-definition `Entry(r)` at the
 * region entry: the value the split receives for it as an argument. An exit
 * is a block outside the region that control reaches when it leaves; the
 * split returns there. At an exit, the analysis answers, for a tracked
 * register, what it may hold there, which is what the split returns for it
 * (`defs_at`): the
 * values the region's producers made, looking through moves and move-results,
 * and the entry values of the registers that moves may have copied into it.
 * It also answers which instructions of the region last wrote the register.
 *
 * Paths that leave the region are not followed even if they return to it:
 * such a path does not exist inside the split. A throw edge carries the state
 * at the end of its block, which is the state where the throw happens: an
 * instruction that may throw ends its block, and a result it has is written
 * by a `move-result*` in the next block.
 *
 * The answers bound what the split returns, and the caller widens the split's
 * return type to hold them. So every approximation errs toward reporting a
 * definition or a flow. A false positive costs a refused candidate. A false
 * negative declares a return type too narrow for what `return` presents, and
 * `IRTypeChecker` does not check that for a primitive `return`.
 *
 * A value flows through a register copy only when the copy keeps its static
 * type: the `move` family. A `check-cast` preserves runtime identity but
 * refines the static type, so its result is a new definition.
 */
class RegionReachingDefs {
 public:
  // The analysis of the region `region_blocks`, entered at `entry_block`, one
  // of them. nullopt for a region it cannot answer for: control can enter it
  // at another block, or it holds a `load-param`, which places a parameter
  // value without reading a register. `regs` are the registers the queries ask
  // about; a wide value is named by its low register. A copy carries a value
  // only from a tracked register, so to follow a value the split receives as
  // an argument through copies, track the register it arrives in. One run
  // answers every exit.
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
    // The region's instructions whose results the register may hold at the
    // exit: each move is replaced by what its source held, and each
    // move-result by the instruction whose result it reads. Values the region
    // holds from its entry are not among them.
    UnorderedSet<const IRInstruction*> producers;
    // The tracked registers whose values at the region's entry (which the
    // split receives as arguments) the register may hold at the exit.
    UnorderedSet<reg_t> handed_in;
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
