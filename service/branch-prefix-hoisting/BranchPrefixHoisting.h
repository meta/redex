/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConstantUses.h"
#include "Lazy.h"
#include "PositionJoin.h"

class IRCode;

namespace cfg {
class ControlFlowGraph;
} // namespace cfg

namespace branch_prefix_hoisting_impl {

// Hoisting can replace matching instructions at the start of every arm of a
// branch with one copy before the branch. Block profiling records which basic
// blocks of the app run. While `g_redex->instrument_mode` is set, hoisting
// follows two limits, so that the profile can still tell the arms of a branch
// apart. `redex-all` sets `instrument_mode` only for the
// `--enable-instrument-pass` command-line flag, not for the
// `instrument_pass_enabled` config option. After inserting its profiling code,
// `InstrumentPass` clears `g_redex->instrument_mode`.
//
// Source blocks are profile markers in the code. For each block it profiles,
// `InstrumentPass` records which source blocks get credit for a reported hit on
// that block. It identifies each such source block by the method the code came
// from and the source block's ID in that method. A synthetic source block
// carries a placeholder ID (`SourceBlock::kSyntheticId`) instead of a real one,
// so `InstrumentPass` leaves it out.
//
// - Hoisting stops before any instruction whose opcode can throw, such as an
//   instance field read. The check looks only at the opcode, so the read stays
//   in its arm even if the object is known to be non-null or no arm has a
//   source block.
//
//   Suppose each arm has its own non-synthetic source block just before the
//   field read, and suppose the read moved before the branch. Hoisting could
//   also copy the arms' source blocks into the block before the branch. Under
//   the `--enable-instrument-pass` flag, `redex-all` keeps the IDs of adjacent
//   source blocks unless the `sb_consecutive_style` config option is set to
//   `drop` or `max`. If the block before the branch kept a copied ID from each
//   arm, one reported hit there would count for every arm. `InstrumentPass`
//   puts code at the start of each profiled arm to record that it ran. If the
//   read moved but the source blocks stayed in the arms, it could throw before
//   any arm ran its profiling code. That run would leave no arm hit to show
//   which path the original code would have taken.
//
// - Suppose hoisting reaches the same return instruction in every arm. If even
//   one arm has a non-synthetic source block, every arm keeps its return.
//   Moving the return before the branch would make the arms unreachable. Redex
//   would then delete the arms and their source blocks, so the profile could no
//   longer tell which arm ran at this branch. When the returns must stay,
//   earlier matching instructions whose opcode cannot throw can still move. For
//   example, hoisting can move a common integer constant load before the branch
//   while leaving each arm's return and source blocks in place. With only
//   synthetic source blocks, or none, the matching return can move too.
//
// `is_insn_eligible` enforces the first limit and `get_insns_to_hoist` the
// second, both in `BranchPrefixHoisting.cpp`.

// When non-null, `join_stats` counts fidelity changes and throwing instructions
// for which hoisting could not copy a governing position. Marking does not
// depend on whether stats are requested.
size_t process_code(IRCode*,
                    DexMethod*,
                    bool can_allocate_regs = true,
                    positions::JoinStats* join_stats = nullptr);
size_t process_cfg(cfg::ControlFlowGraph&,
                   Lazy<const constant_uses::ConstantUses>&,
                   bool can_allocate_regs = true,
                   positions::JoinStats* join_stats = nullptr);
} // namespace branch_prefix_hoisting_impl
