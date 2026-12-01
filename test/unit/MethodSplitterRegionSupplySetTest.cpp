/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "DexClass.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionSupplySetTest : public RedexTest {};

// ---------------------------------------------------------------------------
// How an integral argument is typed.
// ---------------------------------------------------------------------------

namespace {

// `v3` reaches the cold region from three hot paths -- `v4`, `v0` and a
// constant -- and the region passes it to `use`.
std::string liveInFromThreePaths(const std::string& sig,
                                 const std::string& constant,
                                 const std::string& use) {
  return R"(
    (
      (load-param v0)
      (load-param v4)
      (load-param v5)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 0 (1.0 1.0))
      (move v3 v4)
      (if-eqz v5 :join)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 1 (1.0 1.0))
      (move v3 v0)
      (if-ltz v5 :join)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 2 (1.0 1.0))
      (const v3 )" +
         constant + R"()
      (:join)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 3 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 4 (0.0 0.0))
      )" +
         mt::sputChain(20, "", "v1") + R"(
      (invoke-static (v3) ")" +
         use + R"(")
      (:rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 5 (1.0 1.0))
      )" +
         mt::nonMergeableRejoin() + R"(
      (return-void)
    ))";
}

} // namespace

// A `boolean`, a `char` and the constant 2 reach the region, which passes the
// register to a `(C)` call. ART merges the paths in the order the original
// layout visits them, and the original verified. In a different order, merging
// the boolean with 2 first gives `byte`, which the `char` then takes to `int`.
// The split's layout need not keep the original order, so the value's type is
// the least type above every order: `int`. Declaring the `char` the use
// requires would rely on the original order, so the candidate is refused.
TEST_F(MethodSplitterRegionSupplySetTest,
       LiveIn_ValueTheMeetDoesNotHoldIsRefused) {
  auto res = mt::runSplitter(
      "(ZCI)V", liveInFromThreePaths("(ZCI)V", "2", "LFoo;.takeChar:(C)V"),
      mt::regionTestConfig(), "LSupLiveInOrder");
  EXPECT_TRUE(res.region_splits.empty());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      1u);
}

// The control: with 40000 instead of 2, every order gives `char`, which the
// `(C)` call requires, so the split takes a `char`.
TEST_F(MethodSplitterRegionSupplySetTest, LiveIn_ValueTheMeetHoldsIsDeclared) {
  auto res = mt::runSplitter(
      "(ZCI)V", liveInFromThreePaths("(ZCI)V", "40000", "LFoo;.takeChar:(C)V"),
      mt::regionTestConfig(), "LSupLiveInHeld");
  ASSERT_EQ(res.region_splits.size(), 1u);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), type::_char()), args->end())
      << show(res.region_splits.front());
}

// Uses that require both a `byte` and a `char` have no single declared type
// that satisfies them: only a boolean or a constant in [0, 127] fits both. Two
// such constants reach the region; typing the parameter by its value, `int` for
// constants, would pass an `int` to the `(B)` call.
TEST_F(MethodSplitterRegionSupplySetTest, LiveIn_IntegralDemandsWithNoMeet) {
  auto res = mt::runSplitter("(I)V", R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v3 65)
      (if-eqz v0 :join)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (const v3 66)
      (:join)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") + R"(
      (invoke-static (v3) "LFoo;.takeByte:(B)V")
      (invoke-static (v3) "LFoo;.takeChar:(C)V")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      )" + mt::nonMergeableRejoin() + R"(
      (return-void)
    ))",
                             mt::regionTestConfig(), "LSupLiveInNoMeet");
  EXPECT_TRUE(res.region_splits.empty());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      1u);
}

// A `byte` reaches the region, whose only use stores it to an `int` field. The
// use requires `int`, which holds the byte, so the parameter is declared at the
// `byte` the call block passes rather than widened to `int`.
TEST_F(MethodSplitterRegionSupplySetTest,
       LiveIn_ValueNarrowerThanTheMeetIsDeclared) {
  auto res = mt::runSplitter("(BI)V", R"(
    (
      (load-param v3)
      (load-param v0)
      (.src_block "LFoo;.bar:(BI)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(BI)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") + R"(
      (sput v3 "LFoo;.wide:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(BI)V" 2 (1.0 1.0))
      )" + mt::nonMergeableRejoin() + R"(
      (return-void)
    ))",
                             mt::regionTestConfig(), "LSupLiveInNarrower");
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), type::_byte()), args->end())
      << show(res.region_splits.front());
}

// The constants 0 and 1 reach the region, which only copies the register. No
// use constrains its type, and a register only constants define has no single
// type: ART types it by the constants' range, so the parameter is `int`, not
// the `boolean` the constants also fit.
TEST_F(MethodSplitterRegionSupplySetTest, LiveIn_ConstantsWithNoDemandAreInt) {
  auto res = mt::runSplitter("(I)V", R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v3 0)
      (if-eqz v0 :join)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (const v3 1)
      (:join)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") + R"(
      (move v5 v3)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (sput-boolean v3 "LFoo;.flag:Z")
      (return-void)
    ))",
                             mt::regionTestConfig(), "LSupLiveInConstants");
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), type::_int()), args->end())
      << show(res.region_splits.front());
  EXPECT_EQ(std::find(args->begin(), args->end(), type::_boolean()),
            args->end())
      << show(res.region_splits.front());
}
