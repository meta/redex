/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <limits>

#include "IRList.h"

class DexMethod;

namespace source_blocks {

// The smallest strictly-positive `val` the count pipeline manufactures or
// preserves: the smallest NORMAL float, so that arithmetic which keeps a value
// positive in exact math also keeps it positive in float. Deliberately not
// denorm_min(), which FTZ/DAZ builds may flush to zero and thus fail to guard.
//
// Two places need this bound, and each used to hard-code 1e-3 with the same
// rationale: SyntheticBlockCountsPass's `epsilon` (the floor for a covered
// block whose solved frequency underflowed) and the post-scaling guard in
// source_blocks::normalize. Sharing one constant is the point -- when the
// rationale changed, only one of the two copies would otherwise get updated.
//
// That rationale was "dominate every configured non-zero val threshold, so a
// synthesized or scaled count can never flip a supported block below one". It
// no longer binds: the only such threshold is
// PerfMethodInlinePass.min_block_hits (1e-8, facebook/config/fb4a.refig.inc),
// and that pass is disabled everywhere (facebook/config-lib/module_core.refig,
// "No DS support, on ice"); the other threshold it named, block_profiles_hits,
// is 0.0 in every config, which any positive val clears. Meanwhile 1e-3 is a
// large distortion once vals carry counts -- it fires on ordinary cold blocks
// and pins them orders of magnitude above their true count.
//
// If PerfMethodInlinePass is re-enabled with a non-zero min_block_hits, this
// bound must be revisited.
//
// The smallest positive normal float is what is wanted here, so `min()` is
// correct and `lowest()` -- what the lint rule assumes is meant -- would be the
// bug: it is the most negative float, and a negative floor would let a count go
// below zero.
// NOLINTNEXTLINE(facebook-hte-FloatingPointMin)
constexpr float kMinPositiveCount = std::numeric_limits<float>::min();

std::unique_ptr<SourceBlock> clone_as_synthetic(SourceBlock* sb,
                                                const DexMethod* ref,
                                                const SourceBlock::Val& val);

std::unique_ptr<SourceBlock> clone_as_synthetic(
    SourceBlock* sb,
    const DexMethod* ref = nullptr,
    const std::optional<SourceBlock::Val>& opt_val = std::nullopt);

std::unique_ptr<SourceBlock> clone_as_synthetic(
    SourceBlock* sb,
    const DexMethod* ref,
    const std::vector<SourceBlock*>& many);

// Like the `many` overload above, but SUMS the inputs' `val` instead of maxing
// (appear100 still maxes). Use for an N:1 OUTLINE where a body shared by N call
// sites runs about the sum of those sites' counts; use the `max` overload only
// when stamping a single representative onto many blocks (TEMPLATE-CLONE).
// The result has `sb`'s interactions; it sums each of them with
// `SourceBlock::add` of several, so the summed values do not depend on the
// order of `many`.
std::unique_ptr<SourceBlock> clone_as_synthetic_summing(
    SourceBlock* sb,
    const DexMethod* ref,
    const std::vector<SourceBlock*>& many);

// Gives `method`, a method created to serve several call sites, synthetic
// source blocks that add up the given call sites' source blocks: it runs once
// for each time one of those sites runs, and its appear100 is the largest
// among the calls that ran there. The method runs only when one of its calls
// does, so a call that never ran is no evidence that it appeared, however
// often the call's caller appears. The call sites are summed at once with
// `clone_as_synthetic_summing`, over the first call site's interactions, so
// the summed values do not depend on the order of the call sites. With
// `disable_violation_fixes`, the appear100 is the largest among all of the
// calls. Does nothing when `call_site_source_blocks` is empty.
void insert_source_blocks_summing_call_sites(
    DexMethod* method,
    const std::vector<SourceBlock*>& call_site_source_blocks);

// Like `insert_source_blocks_summing_call_sites`, for a created method whose
// code branches or loops: its entry block runs once per call, so its source
// blocks get the sum, but the calls do not tell which way the method branches
// or how often it loops, so the source blocks of its other blocks get no
// values. Does nothing when `call_site_source_blocks` is empty.
void insert_source_blocks_summing_call_sites_at_entry(
    DexMethod* method,
    const std::vector<SourceBlock*>& call_site_source_blocks);

// Gives `method`, a generated method that runs at most once, at whichever of
// several places that can make it run comes first (such as a `<clinit>`),
// synthetic source blocks with the largest count among the given source blocks
// of those places and, separately, the largest share of profiles. Its counts
// then say how hot the code that triggers it is; their sum would grow with
// every extra trigger. Does nothing when `source_blocks` is empty.
void insert_source_blocks_maxing(
    DexMethod* method, const std::vector<SourceBlock*>& source_blocks);

} // namespace source_blocks
