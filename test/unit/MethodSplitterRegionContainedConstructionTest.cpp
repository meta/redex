/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Regions that construct objects. A region may hold any construction its host
// holds: the split runs the instructions the host was verified with, and from
// API 21 on ART lets a superclass's `<init>` initialize a `new-instance` in any
// method. What a split must not do is take an uninitialized object across its
// boundary, as an argument or as a result, because the split cannot reconstruct
// that state.

#include <gtest/gtest.h>

#include <sstream>
#include <string>

#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

namespace {

// `new Object()` and its own `<init>`, then `sputs` stores of the int
// parameter. The object dies in the region.
std::string ownInitBody(size_t sputs) {
  std::ostringstream oss;
  oss << "  (new-instance \"Ljava/lang/Object;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (invoke-direct (v1) \"Ljava/lang/Object;.<init>:()V\")\n"
      << mt::sputChain(sputs, "");
  return oss.str();
}

} // namespace

class MethodSplitterRegionContainedConstructionTest : public RedexTest {};

TEST_F(MethodSplitterRegionContainedConstructionTest, OwnInitMoves) {
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(ownInitBody(20)),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_TRUE(mt::hasOpcode(res.region_splits.front(), OPCODE_NEW_INSTANCE));
}

// What constructor inlining leaves when it inlines a `Sub.<init>` that only
// calls `super()`: `new-instance Sub; invoke-direct Base.<init>`. The split
// holds the pair as its host did.
TEST_F(MethodSplitterRegionContainedConstructionTest, SuperclassInitMoves) {
  auto* base = mt::defineInStoreClass("LBaseInlined;");
  auto* sub = mt::defineInStoreClass("LSubInlined;", base->get_type());
  std::ostringstream body;
  body << "  (new-instance \"LSubInlined;\")\n"
       << "  (move-result-pseudo-object v1)\n"
       << "  (invoke-direct (v1) \"LBaseInlined;.<init>:()V\")\n"
       << "  (sput-object v1 \"LFoo;.inlined:LBaseInlined;\")\n"
       << mt::sputChain(20, "");
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(body.str()),
                             mt::regionTestConfig(), "LFoo", {base, sub});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_TRUE(mt::hasOpcode(split, OPCODE_NEW_INSTANCE));
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

// An object allocated in one region block and initialized on both arms of a
// branch inside the region: it is uninitialized on edges inside the region,
// and on none across its boundary.
TEST_F(MethodSplitterRegionContainedConstructionTest,
       ConstructionAcrossRegionBlocksMoves) {
  const std::string init =
      "  (invoke-direct (v1) \"Ljava/lang/Object;.<init>:()V\")\n";
  auto res = mt::runSplitter(
      "(I)V",
      mt::multiBlockHammockCfg("  (new-instance \"Ljava/lang/Object;\")\n"
                               "  (move-result-pseudo-object v1)\n" +
                                   mt::sputChain(8, "a"),
                               init + mt::sputChain(8, "b"),
                               init + mt::sputChain(8, "c")),
      mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_TRUE(mt::hasOpcode(split, OPCODE_NEW_INSTANCE));
  EXPECT_EQ(mt::countOpcode(split, OPCODE_INVOKE_DIRECT), 2u);
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

// An allocation that is never initialized moves too: ART accepts an
// uninitialized object that nothing reads.
TEST_F(MethodSplitterRegionContainedConstructionTest,
       UninitializedObjectNothingReadsMoves) {
  std::ostringstream body;
  body << "  (new-instance \"Ljava/lang/Object;\")\n"
       << "  (move-result-pseudo-object v1)\n"
       << "  (const v1 0)\n"
       << mt::sputChain(20, "");
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(body.str()),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_TRUE(mt::hasOpcode(res.region_splits.front(), OPCODE_NEW_INSTANCE));
}

// An object allocated before the region and initialized in it would enter the
// split uninitialized: the region is refused.
TEST_F(MethodSplitterRegionContainedConstructionTest,
       ObjectAllocatedBeforeTheRegionStays) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (new-instance \"Ljava/lang/Object;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (if-eqz v0 :hot)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (invoke-direct (v1) \"Ljava/lang/Object;.<init>:()V\")\n"
      << mt::sputChain(20, "") << "  (goto :rejoin)\n"
      << "  (:hot)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  (invoke-direct (v1) \"Ljava/lang/Object;.<init>:()V\")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput-object v1 \"LFoo;.o:Ljava/lang/Object;\")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats
          .region_fates[msi::CandidateFate::Evaluation_LiveInUninitialized],
      1u)
      << mt::describeSelection(res);
}

// An object the region constructs and initializes is a value like any other
// once its constructor has run: the split returns it to the host.
TEST_F(MethodSplitterRegionContainedConstructionTest,
       InitializedObjectIsReturned) {
  auto* built = mt::defineInStoreClass("LBuilt;");
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (sget-object \"LFoo;.fallback:LBuilt;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (new-instance \"LBuilt;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (invoke-direct (v1) \"LBuilt;.<init>:()V\")\n"
      << mt::sputChain(20, "") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput-object v1 \"LFoo;.o:LBuilt;\")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig(), "LFoo",
                             {built});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), built->get_type());
  EXPECT_EQ(mt::typeCheckFailure(split), "");
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

TEST_F(MethodSplitterRegionContainedConstructionTest,
       OwnInit_DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", mt::hotColdHotCfg(ownInitBody(20)),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}
