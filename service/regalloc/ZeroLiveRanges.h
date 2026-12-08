/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>

namespace cfg {
class ControlFlowGraph;
} // namespace cfg

namespace regalloc {

// Both run after live-range renumbering, before the interference graph is
// built, in this order; ZeroLiveRanges.cpp states their design.

// Turns each `move` or `move-object` whose source only `const 0`s define,
// looking through moves, and whose destination's live range has no single
// RegisterType, into `const 0`,
// and deletes each copy or `const 0` of a zero this leaves without a read.
// Returns the number of moves turned into `const 0`.
size_t turn_zero_copies_into_constants(cfg::ControlFlowGraph& cfg);

// Splits each live range whose uses need both a non-reference (NORMAL: an int
// or a float) and a reference (OBJECT) register (see
// interference::Node::type()), where only `const 0`s and definitions of the
// matching kind reach each use, into a NORMAL part and an OBJECT part, and
// leaves every other live range unchanged. Returns the number of live ranges
// split.
size_t split_zero_live_ranges(cfg::ControlFlowGraph& cfg);

} // namespace regalloc
