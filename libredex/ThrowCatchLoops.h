/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <vector>

namespace cfg {
class ControlFlowGraph;
class Edge;
} // namespace cfg

/*
 * A throw-catch loop is a loop that ART takes to be headed by a catch block.
 * ART compiles no method that has one (`kAnalysisFailThrowCatchLoop`), so the
 * method always runs in the interpreter. Constant propagation makes one here
 * when it sends the first attempt, where `tries` is 0, straight to `open()`:
 *
 *   for (int tries = 0; tries <= 10; tries++) {
 *     try { if (tries > 5) onSoftLimit(); open(); break; }
 *     catch (RuntimeException e) { log(e); }
 *   }
 *
 * Only the handler then leads to `onSoftLimit()`, which throws back into it.
 *
 * A thrower of a catch block C is a block with a throw edge into C and an
 * instruction that ART treats as throwing: any that can throw except
 * `monitor-exit` (ART's `IsThrowingDexInstruction`). C may head a loop when it
 * has throwers `u0` and `u` such that C does not dominate `u0`, and C reaches
 * `u` without entering a block that dominates `u0`: ART's depth-first walk can
 * then enter C from `u0` and come back to it from `u`. Whether it does depends
 * on the block order Redex emits. The rule ignores that order, so it may flag a
 * catch block that ART accepts. It misses none that ART rejects, assuming that
 * ART builds its graph as follows: the edges into a catch block start where a
 * try block begins or ends, every way into a try block passes the one point
 * where it begins, and ART puts a catch block of its own in front of a handler
 * that normal code can also reach. So only throws close such a loop, and one
 * thrower alone closes none: every path back to that thrower passes its try
 * block's beginning, which the walk entered before the catch block.
 */
namespace throw_catch_loops {

// Finds the catch blocks of `cfg` that may head a throw-catch loop, and returns
// for each the throw edges into it that may close a loop. The edges of at least
// one thrower are always left out, since a single thrower closes no loop.
//
// Catch blocks that may share an address count as one, as they do for ART: an
// empty catch block, or one with only an `if` that `IRCode::try_sync` drops,
// shares the address of the block it goes to.
//
// `cfg` must have no unreachable blocks: building a CFG removes them, and so
// does the pass manager after each pass.
std::vector<std::vector<cfg::Edge*>> find_loop_headers(
    const cfg::ControlFlowGraph& cfg);

} // namespace throw_catch_loops
