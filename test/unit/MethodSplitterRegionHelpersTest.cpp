/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Tests of the region test helpers and of the per-candidate readout.
//
// The option tests read a refusal as "the splitter cannot move this shape".
// That holds only if the fixture clears every size floor and the cost model is
// not what refused it. These tests check that the sizing helpers measure what
// they claim, that hot filler adds no candidate of its own, that a plain cold
// region splits at the oversize scale and the cost table decides whether it
// splits, and that the per-candidate readout (outcome names and evaluation
// records) reports what happened.

#include <array>
#include <gtest/gtest.h>
#include <sstream>

#include "IRAssembler.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "SplitNetSaving.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionHelpersTest : public RedexTest {};

// The helpers are in code units because every floor in the splitter is. If the
// conversion is wrong, fixtures land under a floor and fail as though the
// feature were missing.
TEST_F(MethodSplitterRegionHelpersTest, SizedChainMeasuresWhatItClaims) {
  for (size_t want :
       {size_t{20}, mt::kRealisticCodeUnits, mt::kOversizeCodeUnits}) {
    size_t got = mt::measureCodeUnits(mt::sizedChain(want));
    EXPECT_GE(got, want)
        << "sizedChain(" << want << ") produced " << got
        << " code units, under the request: rounding must go up";
    EXPECT_LT(got, want + mt::kSputCodeUnits)
        << "sizedChain(" << want << ") produced " << got
        << " -- overshoot beyond one instruction means the arithmetic drifted";
  }
}

TEST_F(MethodSplitterRegionHelpersTest,
       SizedChainAsHotFillerMeasuresWhatItClaims) {
  size_t want = mt::kOversizeCodeUnits;
  size_t got = mt::measureCodeUnits(mt::sizedChain(want, "hf"));
  EXPECT_GE(got, want);
  EXPECT_LT(got, want + mt::kSputCodeUnits);
}

// A plain cold region of the oversize scale between hot filler and its hot
// continuation.
static std::string plainColdRegion() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

// Filler exists to lift a method over the remaining-size floor. If it also
// created a cold candidate of its own, the split under test would sometimes be
// the filler's, and the assertion would be nondeterministic in a way that looks
// like flakiness rather than a fixture bug.
TEST_F(MethodSplitterRegionHelpersTest, HotFillerCreatesNoColdSeed) {
  auto res = mt::runSplitter("(I)V", plainColdRegion(), mt::regionTestConfig());
  ASSERT_GE(res.region_splits.size(), 1u)
      << "the cold region did not split, so this test cannot say anything "
         "about the filler";
  // The filler is no candidate head at all, not merely one that lost.
  EXPECT_FALSE(mt::dispositionOfSeedWith(res, "hf").has_value())
      << mt::describeSeeds(res);

  const size_t cold_in_split =
      mt::countFieldRefsIn(res, "cold", mt::Where::RegionSplits);
  const size_t filler_in_split =
      mt::countFieldRefsIn(res, "hf", mt::Where::RegionSplits);
  EXPECT_GT(cold_in_split, 0u) << "the split does not contain the cold body";
  EXPECT_EQ(filler_in_split, 0u) << "hot filler was pulled into the split";
}

// Calibration: a plain cold region of the oversize scale splits, at the test
// floor and at the default floor. If this fails, the oversize constant or the
// fixture is wrong, and a refusal elsewhere in the suite proves nothing.
TEST_F(MethodSplitterRegionHelpersTest,
       Calibration_PlainColdRegionSplitsAtOversize) {
  for (uint64_t floor : {mt::regionTestConfig().min_region_evicted_code_units,
                         msi::Config{}.min_region_evicted_code_units}) {
    auto cfg = mt::regionTestConfig();
    cfg.min_region_evicted_code_units = floor;
    cfg.min_region_remaining_code_units = floor;

    auto res = mt::runSplitter("(I)V", plainColdRegion(), cfg);
    // It is the region with head `cold` that is admitted and whose code is
    // split out.
    const auto cold = mt::dispositionOfSeedWith(res, "cold");
    ASSERT_TRUE(cold.has_value()) << mt::describeSeeds(res);
    EXPECT_TRUE(cold->admitted()) << mt::describeSeeds(res);
    EXPECT_GT(mt::countFieldRefsIn(res, "cold", mt::Where::RegionSplits), 0u);
  }
}

// The same region is refused once the split's wrapper costs more than any
// eviction can pay, which shows that the cost model decides. Without this
// check, a suite whose fixtures sit far from the cost threshold and a suite
// whose cost model is ignored would both pass. The refused candidate keeps its
// net saving in its evaluation record, and its cost also includes the call
// block's invoke in the compiled host.
TEST_F(MethodSplitterRegionHelpersTest, Calibration_CostTableReachesAdmission) {
  auto cfg = mt::regionTestConfig();
  cfg.net_cu_method_metadata = 100000;

  auto res = mt::runSplitter("(I)V", plainColdRegion(), cfg);
  EXPECT_EQ(res.region_splits.size(), 0u)
      << "the calibration region still split with a wrapper costing 100000 "
         "code units, so the cost model does not decide admission";
  const auto refused =
      mt::evaluationsOf(res, msi::SplitKind::Region,
                        msi::CandidateFate::Evaluation_NetNotPositive);
  ASSERT_EQ(refused.size(), 1u) << mt::describeSelection(res);
  ASSERT_TRUE(refused.front().terms.has_value());
  // The call block of a region that returns nothing adds only its invoke to the
  // compiled host; its `goto` to the continuation is not compiled code.
  EXPECT_EQ(refused.front().terms->added_ccuc,
            static_cast<int64_t>(msi::opcode_code_units(OPCODE_INVOKE_STATIC)));
  EXPECT_GT(refused.front().terms->dex_added, 100000);
  EXPECT_GT(refused.front().terms->saved, 0)
      << "`Calibration_PlainColdRegionSplitsAtOversize` admits this region, "
         "which requires a positive saving";
  EXPECT_LE(refused.front().terms->net, 0);
  EXPECT_EQ(res.stats.region_emitted_predicted_dex_added, 0)
      << "nothing was emitted, so the emitted sums must stay zero";
}

// The readout must attribute per candidate. A method routinely has several
// candidate heads, so "some region was rejected for X" can report the reason a
// test wanted while the candidate under test failed for a different one. This
// fixture has two cold regions that fail differently on purpose, and the test
// asks about each by name.
TEST_F(MethodSplitterRegionHelpersTest, DiagnosticsAttributePerCandidate) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :second)\n"
      // Splittable: a plain cold single-entry, single-exit region.
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "good") << "  (goto :rejoin)\n"
      << "  (:second)\n"
      // Not splittable: a region cannot take a block that holds monitor ops.
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (monitor-enter v1)\n"
      << "  (monitor-exit v1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "bad") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  auto good = mt::dispositionOfSeedWith(res, "good");
  ASSERT_TRUE(good.has_value())
      << "no seed disposition for the splittable region"
      << mt::describeSeeds(res);
  EXPECT_TRUE(good->admitted())
      << "the splittable region should be admitted" << mt::describeSeeds(res);

  auto bad = mt::dispositionOfSeedWith(res, "bad");
  ASSERT_TRUE(bad.has_value())
      << "no seed disposition for the inadmissible region"
      << mt::describeSeeds(res);
  EXPECT_EQ(bad->refused, msi::CandidateFate::Discovery_Monitor)
      << mt::describeSeeds(res);
  ASSERT_TRUE(bad->reason.has_value());
  EXPECT_EQ(*bad->reason, msi::BlockRefusal::Monitor)
      << "the inadmissible region must carry its own refusal reason"
      << mt::describeSeeds(res);
}

// Every block refusal has its own name. A refusal that can refuse a head lends
// that name to the discovery outcome it records (`discovery_<name>`), so the
// readout uses one vocabulary.
TEST_F(MethodSplitterRegionHelpersTest, EveryRefusalReasonIsNameable) {
  UnorderedSet<std::string_view> seen;
  for (const auto& [refusal, name] : msi::kBlockRefusalNames) {
    EXPECT_TRUE(seen.insert(name).second) << "duplicate reason name: " << name;
    if (auto fate = msi::seed_refusal_fate(refusal)) {
      EXPECT_EQ(msi::describe(*fate), "discovery_" + std::string(name));
    }
  }
}

// Every outcome exports two metrics under its name, so two outcomes sharing a
// name would merge their counts.
TEST_F(MethodSplitterRegionHelpersTest, EveryFateHasItsOwnName) {
  UnorderedSet<std::string_view> seen;
  for (const auto& [fate, name] : msi::kCandidateFateNames) {
    EXPECT_TRUE(seen.insert(name).second) << "duplicate fate name: " << name;
  }
}

// The `region_emitted_predicted_*` stats hold the terms the model predicted
// for the emitted splits. With one emitted split, they must reproduce that
// split's admission: a positive net saving.
TEST_F(MethodSplitterRegionHelpersTest,
       EmittedPredictedTermsReproduceTheAdmission) {
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", plainColdRegion(), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u);

  const auto& s = res.stats;
  EXPECT_GT(s.region_emitted_predicted_dex_added, 0)
      << "every emitted split pays a wrapper; dex_added cannot be zero";
  const double net = (double)cfg.net_oat_weight *
                         ((double)s.region_emitted_predicted_saved -
                          (double)s.region_emitted_predicted_added_ccuc) -
                     (double)s.region_emitted_predicted_dex_added;
  EXPECT_GT(net, 0)
      << "the recorded terms must reproduce the admission that happened: "
      << "saved=" << s.region_emitted_predicted_saved
      << " added_ccuc=" << s.region_emitted_predicted_added_ccuc
      << " dex_added=" << s.region_emitted_predicted_dex_added;
  auto emitted = mt::evaluationsOf(res, msi::SplitKind::Region,
                                   msi::CandidateFate::Emitted);
  ASSERT_EQ(emitted.size(), 1u);
  ASSERT_TRUE(emitted.front().terms.has_value());
  EXPECT_EQ(emitted.front().terms->dex_added,
            s.region_emitted_predicted_dex_added);
}

// The synthetic exit block that `calculate_exit_block` adds to a method with
// two returns holds no code, so it is no candidate head and the readout must
// not answer for it. The absence of a record is only meaningful next to a
// record that is present, so the method also holds one cold block fed by a hot
// one, and its record has to be there. Every record must name one of the
// method's own blocks, none may name the synthetic exit, and none may be
// refused for having no continuation.
TEST_F(MethodSplitterRegionHelpersTest, GhostExitIsNotASeed) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << "  (sput v0 \"LFoo;.a:I\")\n"
      << "  (if-nez v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v0 \"LFoo;.b:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  const auto code = oss.str();
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());

  ASSERT_TRUE(mt::dispositionOfSeedWith(res, "cold").has_value())
      << "the hot-fed cold block has no seed disposition, so the readout says "
         "nothing about this method and no missing record below means "
         "anything"
      << mt::describeSeeds(res);

  auto original = assembler::ircode_from_string(code);
  original->build_cfg();
  UnorderedSet<cfg::BlockId> real_blocks;
  for (const auto* b : original->cfg().blocks()) {
    real_blocks.insert(b->id());
  }
  original->cfg().calculate_exit_block();
  const auto ghost_exit = original->cfg().exit_block()->id();
  ASSERT_FALSE(real_blocks.contains(ghost_exit))
      << "the method has no ghost exit, so there is nothing to keep out";
  for (const auto& r : mt::seedDispositions(res)) {
    EXPECT_NE(r.seed, ghost_exit)
        << "the ghost exit B" << ghost_exit << " has a seed disposition"
        << mt::describeSeeds(res);
    EXPECT_TRUE(real_blocks.contains(r.seed))
        << "a seed disposition names B" << r.seed
        << ", which is not a block of the method" << mt::describeSeeds(res);
    EXPECT_NE(r.refused, msi::CandidateFate::Discovery_NoRejoin)
        << mt::describeSeeds(res);
  }
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_NoRejoin], 0u);
}

// A region that cuts cleanly but leaves more values live than a split can
// return is refused for its results, whether its end is the immediate
// post-dominator or the farthest one that fits. Finding no end with few enough
// live values is not a growth failure.
TEST_F(MethodSplitterRegionHelpersTest, TooManyLiveOutsAtEitherBoundary) {
  std::ostringstream oss;
  oss << "(\n";
  for (int i = 0; i < 6; i++) {
    oss << "  (load-param v" << i << ")\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "cold");
  for (int i = 1; i <= 5; i++) {
    oss << "  (add-int v" << i << " v" << i << " v0)\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IIIIII)V\" 2 " << mt::kHotWeights << ")\n";
  for (int i = 1; i <= 5; i++) {
    oss << "  (sput v" << i << " \"LFoo;.out" << i << ":I\")\n";
  }
  oss << "  (return-void)\n)\n";

  auto cfg = mt::regionTestConfig();
  // Fewer than the five results, so no split can return them all.
  cfg.max_region_outputs = 4;
  auto res = mt::runSplitter("(IIIIII)V", oss.str(), cfg);
  EXPECT_TRUE(res.region_splits.empty());
  auto seed = mt::dispositionOfSeedWith(res, "cold");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_TooManyLiveOuts)
      << mt::describeSeeds(res);
  EXPECT_FALSE(seed->reason.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_TooManyLiveOuts],
      1u);
}
