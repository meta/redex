/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Tests that combine region-splitting options.
//
// Each per-option test exercises one feature on a shape built for it. Real cold
// code mixes them: a loop sits inside a try, or a block no region can take sits
// on one arm of a cold branch. These tests apply two features to the same code,
// because two rules that are each sound on their own can still disagree there.
//
// When the outcome with one option off is known, a test also runs its shape
// with that option off, so a test that passes for the wrong reason, with one
// flag doing all the work, shows up. `ColdLoopInsideTryNest` carries those
// controls; the others run only with the full set.
//
// The tests start from every option on (`mt::regionTestConfig()`), so a test
// never fails merely because an option it depends on was left off. Individual
// tests switch one off as a control. Every arm that no region may take holds
// the monitor ops of a `synchronized` block, so the step that shrinks a region
// to leave such blocks out always has something to work around.

#include <gtest/gtest.h>

#include <sstream>
#include <string>
#include <vector>

#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

namespace {

// Loosens the suffix candidates that compete with a test's regions, so that its
// outcome holds with many suffixes in play, not only the few that the default
// ratios admit. The overhead ratios gate suffixes only; regions are judged by
// net saving. The sweep doubles from `max_overhead_ratio` up to the method's
// cap, so all three ratios move together: raising only the first leaves the
// sweep empty and no suffix is scored.
void relaxCost(msi::Config& c) {
  c.max_overhead_ratio = 10.0;
  c.max_hot_overhead_ratio = 10.0;
  c.max_huge_overhead_ratio = 10.0;
}

size_t inSplits(const mt::SplitResult& res, const char* marker) {
  return mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
}

} // namespace

class MethodSplitterRegionCombinationTest : public RedexTest {};

// A cold loop inside a `try`. A loop moves whole (the reduced CFG collapses
// each loop into one node), while a `try` and its handler must move together so
// that no throw edge crosses the region boundary. If those two rules disagree,
// this test shows it.
TEST_F(MethodSplitterRegionCombinationTest, ColdLoopInsideTryNest) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (const v4 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "loopa", "v4")
      // Two-arm loop body. The branch target must be distinct from its
      // fall-through. An `if` whose taken and fall-through edges both land on
      // the next block is degenerate; a CFG that folds it away would leave a
      // single-block loop, not the cold loop of several blocks this test needs.
      << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "loopb", "v4") << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << "  (move-exception v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v4")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"loopa", "loopb", "handler"};
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  for (const auto& marker : markers) {
    EXPECT_GT(inSplits(res, marker.c_str()), 0u)
        << "the split is missing '" << marker
        << "'. A cold loop under a uniform handler must travel as one unit: "
           "the loop is one reduced node, and the handler is inside the "
           "region, so no throw edge crosses the boundary."
        << mt::describeSeeds(res) << mt::describeSelection(res)
        << mt::describePlacement(res, markers);
  }

  // Neither option alone moves the loop: with only `region_cyclic`, the throw
  // edges still refuse it, and with only `region_try_with_handler`, the loop
  // itself is still refused.
  auto cyclic_only = mt::without({"region_try_with_handler"});
  EXPECT_EQ(inSplits(mt::runSplitter("(I)V", oss.str(), cyclic_only, "LComboA"),
                     "loopa"),
            0u)
      << "the loop came out with region_try_with_handler off, so this row is "
         "not testing the interaction it claims to";
  auto throw_only = mt::without({"region_cyclic"});
  EXPECT_EQ(inSplits(mt::runSplitter("(I)V", oss.str(), throw_only, "LComboB"),
                     "loopa"),
            0u)
      << "the loop came out with region_cyclic off, so this row is not testing "
         "the interaction it claims to";
}

// A `try` holding a branch with a block no region may take on one arm. The
// single-entry rule and the throw-boundary rule together refuse the shape. That
// arm also reaches the shared tail, a second way in, so the tail leaves the
// region. The arm throws into the handler from outside the region, so the
// handler leaves too. Then the head's own throw edge escapes the region, so
// growing the largest region gives up. The single-exit region from the head to
// its continuation is refused as well: control leaves it at the refused arm
// first.
TEST_F(MethodSplitterRegionCombinationTest, BranchingOffenderInTryNest) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head", "v1")
      << "  (if-eqz v0 :offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean", "v1")
      << "  (goto :join)\n"
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v2 0)\n"
      << "  (monitor-enter v2)\n"
      << "  (monitor-exit v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender", "v1")
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (move-exception v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"head", "clean", "offender", "tail",
                                         "handler"};
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  EXPECT_EQ(inSplits(res, "head") + inSplits(res, "clean") +
                inSplits(res, "tail") + inSplits(res, "handler"),
            0u)
      << "a region came out of a try nest with an offender, but the shrink "
         "must evict the tail and the handler, after which the seed's own "
         "throw edge crosses the boundary"
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, markers);
  // "Nothing split" is satisfied by any refusal, including one that never
  // reached this shape's hazard. Check that the head was considered and refused
  // because its throw edge escapes: the handler cannot join the region, since
  // the refused arm's monitor ops throw into it. So the test cannot pass
  // because discovery stopped earlier.
  EXPECT_EQ(mt::seedRefusalProblem(res, "head",
                                   msi::CandidateFate::Discovery_ThrowEscapes),
            "");
  // Kept as its own claim rather than folded into the sum above: "nothing
  // survives" and "the ineligible arm never moves" fail for different
  // reasons, and only this one stays meaningful if the shape ever splits.
  EXPECT_EQ(inSplits(res, "offender"), 0u)
      << "the inadmissible arm was pulled into the split"
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
}

// A cold region with one entry and one exit inside a hot loop, with a block no
// region may take on one of its arms. Per-block hotness has to find the region,
// and the region has to be shrunk to leave that arm out, on the same shape.
TEST_F(MethodSplitterRegionCombinationTest, ColdInHotLoopWithOffender) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotbody")
      << "  (if-eqz v0 :latch)\n"
      // Cold region inside the hot loop, with an arm no region may take.
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldhead", "v0")
      << "  (if-eqz v0 :bad)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldclean", "v0")
      << "  (goto :latch)\n"
      << "  (:bad)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (monitor-enter v3)\n"
      << "  (monitor-exit v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldbad", "v0")
      << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hotlatch")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"coldhead", "coldclean", "coldbad",
                                         "hotbody", "hotlatch"};
  auto cfg = mt::regionTestConfig();
  // Suffix splitting otherwise takes the whole loop first -- see
  // `ColdBodyInsideHotLoopIsSplit`.
  cfg.min_hot_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  // Only blocks with a hot predecessor can be heads, so this shape has exactly
  // one candidate and nothing competes for its blocks. What the test checks is
  // the combination below: per-block hotness finds the cold region and the
  // shrink leaves the refused arm out.
  EXPECT_EQ(mt::admittedSeeds(res), 1u)
      << "the hot-fed seed policy changed for this combination fixture"
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Selection_Displaced],
            0u);

  // Check the property, not where the code lands: cold code inside the hot loop
  // is moved despite the refused arm, and the refused arm is not.
  EXPECT_GT(inSplits(res, "coldhead") + inSplits(res, "coldclean"), 0u)
      << "no cold code was recovered from a hot loop containing an offender: "
         "per-block hotness must find the cold arms and the shrink must leave "
         "the offender out, on the same shape"
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, markers);
  EXPECT_EQ(inSplits(res, "coldbad"), 0u)
      << "the inadmissible arm was pulled in"
      << mt::describePlacement(res, markers);
  EXPECT_EQ(inSplits(res, "hotbody") + inSplits(res, "hotlatch"), 0u)
      << "hot loop code was pulled into the split"
      << mt::describePlacement(res, markers);
}

// A cold loop is the block no region may take, on one arm of a cold branch. It
// holds monitor ops, so it can neither be cut nor moved whole; the region must
// be shrunk to leave it in the host and keep the rest.
TEST_F(MethodSplitterRegionCombinationTest, LoopAsTheOffender) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "head", "v0")
      << "  (if-eqz v0 :badloop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean", "v0")
      << "  (goto :join)\n"
      // A cold loop holding monitor ops: no region can take it, and it is a
      // loop.
      << "  (:badloop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (monitor-enter v3)\n"
      << "  (monitor-exit v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "badloop", "v0")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :badloop)\n"
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail", "v0")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin()
      << "\n"
      // The rest of the method: without it a suffix from the head takes the
      // loop's cold code too and outranks the region.
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"head", "clean", "badloop", "tail"};
  auto cfg = mt::regionTestConfig();
  relaxCost(cfg);
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_GT(
      inSplits(res, "head") + inSplits(res, "clean") + inSplits(res, "tail"),
      0u)
      << "an inadmissible cold loop cost the admissible code around it"
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, markers);
  EXPECT_EQ(inSplits(res, "badloop"), 0u)
      << "the inadmissible loop was extracted"
      << mt::describePlacement(res, markers);
}

// A cold loop with a preamble, a branching arm no region may take, and a `try`
// in one method. As in `BranchingOffenderInTryNest`, the `tail` block, which
// that arm also reaches, leaves the region and takes the rest of the region
// with it, so nothing splits.
TEST_F(MethodSplitterRegionCombinationTest, LoopOffenderAndTryNestInOneMethod) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 2)\n"
      << "  (const v2 1)\n"
      << "  (const v4 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      // A cold loop with a preamble, not a loop nest: `:outer` runs once and
      // falls into `:inner` (both of its `if-eqz` edges target `:inner`), and
      // the only back edge is `:inner -> :inner`.
      << "  (:outer)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "outerhead", "v4")
      << "  (if-eqz v0 :inner)\n"
      << "  (:inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innerbody", "v4")
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :inner)\n"
      // Branching arm no region may take, after the loop.
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "afterloop", "v4")
      << "  (if-eqz v0 :offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "clean", "v4")
      << "  (goto :done)\n"
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (monitor-enter v3)\n"
      << "  (monitor-exit v3)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "offender", "v4")
      << "  (goto :done)\n"
      << "  (:done)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail", "v4")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kColdWeights << ")\n"
      << "  (move-exception v5)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v4")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 8 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"outerhead", "innerbody", "afterloop",
                                         "clean",     "offender",  "tail",
                                         "handler"};
  auto cfg = mt::regionTestConfig();
  relaxCost(cfg);
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(inSplits(res, "outerhead") + inSplits(res, "innerbody") +
                inSplits(res, "afterloop") + inSplits(res, "clean") +
                inSplits(res, "tail") + inSplits(res, "handler"),
            0u)
      << "a loop, an offender and a try nest in one method yielded a "
         "split, but the tail the offender's arm also reaches must be "
         "evicted, and it takes the region with it"
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, markers);
  // The outer head was considered and refused; otherwise "nothing split" would
  // also hold for a discovery that never reached the hazard.
  EXPECT_EQ(mt::seedRefusalProblem(res, "outerhead"), "");
  EXPECT_EQ(inSplits(res, "offender"), 0u)
      << "the inadmissible arm was extracted"
      << mt::describePlacement(res, markers);
}

// A `try` with a block no region can take and a hot handler that reads a value
// the `try` body defines. Anything that takes the `try` must still be rejected.
// `MethodSplitterRegionThrowTest.HotHandlerKeepsItsTryBodyInTheHost` tests that
// hazard, and the rejection must survive a shrink that would otherwise work
// around the bad block.
TEST_F(MethodSplitterRegionCombinationTest, HandlerReadingDefStaysRejected) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (const v3 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (const v3 7)\n"
      << "  (if-eqz v0 :bad)\n"
      << "  (:bad)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v4 0)\n"
      << "  (monitor-enter v4)\n"
      << "  (monitor-exit v4)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "bad", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      // Hot handler that reads v3, defined inside the try.
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  (move-exception v2)\n"
      << "  (sput v3 \"LFoo;.observed:I\")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hothandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  const std::vector<std::string> markers{"body", "bad", "hothandler"};
  auto cfg = mt::regionTestConfig();
  relaxCost(cfg);
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  // Positive control: the zero below shows the hazard was respected only if a
  // candidate taking the body was actually offered and turned down. The
  // expected refusal is the one this configuration gives.
  EXPECT_EQ(mt::seedRefusalProblem(res, "body",
                                   msi::CandidateFate::Discovery_ThrowEscapes),
            "");
  EXPECT_EQ(inSplits(res, "body"), 0u)
      << "a try body whose hot handler reads a value the body defines was "
         "extracted: the handler would read the host's pre-region value"
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, markers);
}

// The combination at realistic size, under the default floors and ratios.
//
// The tests above use `kOversizeCodeUnits`, so cost can never be why one fails,
// and a failure points at a missing feature. That says nothing about whether an
// option pays at the size real cold regions have. Not paying is a different
// claim from not working, and a passing test speaks only for the shape it
// builds.
//
// The `Realistic_*` tests run every option at its default value, so they
// measure the whole set. Crediting a pass to one option would need a config
// narrowed to it, or a flag-off control like those in `ColdLoopInsideTryNest`.

namespace {
// Restores the default region size floors and the three overhead ratios
// (which gate only the competing suffixes), so a test faces the cost gates
// production uses. Every other setting `regionTestConfig()` relaxes keeps its
// test value. Those settings decide whether a fixture is considered at all,
// or set the cost of the competing suffixes, and a unit fixture cannot make
// either realistic anyway. A passing test therefore shows that the shape pays
// against production's cost gates, not that production would reach the
// shape.
msi::Config defaultGates(msi::Config c) {
  msi::Config defaults;
  c.min_region_evicted_code_units = defaults.min_region_evicted_code_units;
  c.min_region_remaining_code_units = defaults.min_region_remaining_code_units;
  c.max_overhead_ratio = defaults.max_overhead_ratio;
  c.max_hot_overhead_ratio = defaults.max_hot_overhead_ratio;
  c.max_huge_overhead_ratio = defaults.max_huge_overhead_ratio;
  return c;
}
} // namespace

TEST_F(MethodSplitterRegionCombinationTest, Realistic_ColdLoop) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 3)\n"
      << "  (const v2 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "colda", "v0")
      << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "coldb", "v0")
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (sub-int v1 v1 v2)\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = defaultGates(mt::regionTestConfig());
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_GT(inSplits(res, "colda") + inSplits(res, "coldb"), 0u)
      << "the default capability set does not extract a cold loop at "
         "realistic size under the default gates"
      << mt::describeSelection(res);
}

TEST_F(MethodSplitterRegionCombinationTest, Realistic_ThrowNest) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "body", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = defaultGates(mt::regionTestConfig());
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_GT(inSplits(res, "body"), 0u)
      << "the default capability set does not extract a throw nest at "
         "realistic size under the default gates."
      << mt::describeSelection(res);
}

// The shrink pays at realistic size under the default floors. The blocks it
// keeps leave the host entirely, and none stays behind as a copy beside the
// split, so the saving pays for the call block and the net saving is positive.
// One fixture at one size is not an app-level verdict.
TEST_F(MethodSplitterRegionCombinationTest, Realistic_ShrunkRegionPays) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "head")
      << "  (if-eqz v0 :offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "clean") << "  (goto :join)\n"
      << "  (:offender)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "offender")
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "tail") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::hotContinuation(12 * mt::kRealisticCodeUnits)
      << "  (return-void)\n"
      << ")\n";
  auto cfg = defaultGates(mt::regionTestConfig());
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_GT(
      inSplits(res, "head") + inSplits(res, "clean") + inSplits(res, "tail"),
      0u)
      << "nothing came out of a cold branch around an offender at realistic "
         "size under the default gates"
      << mt::describeSelection(res);
}
