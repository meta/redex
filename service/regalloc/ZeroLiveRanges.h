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

// Runs after live-range renumbering, before the interference graph is built;
// ZeroLiveRanges.cpp states the design.

// Splits each live range whose uses need both a non-reference (NORMAL: an int
// or a float) and a reference (OBJECT) register (see
// interference::Node::type()), where only `const 0`s and definitions of the
// matching kind reach each use, into a NORMAL part and an OBJECT part, and
// leaves every other live range unchanged. Returns the number of live ranges
// split.
size_t split_zero_live_ranges(cfg::ControlFlowGraph& cfg);

} // namespace regalloc
