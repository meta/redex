/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold regions with one WIDE (long/double) result. The split returns it with
// `return-wide`; the call block's `move-result-wide` stores it into the host's
// register pair. Gated on `region_wide_result`.

#include <gtest/gtest.h>

#include <sstream>
#include <string>
#include <string_view>

#include "DexClass.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;

class MethodSplitterRegionWideLiveOutTest : public RedexTest {};

namespace {

// A hot-cold-hot method whose region has a single WIDE result in the pair
// (v1,v2). v1 is defined wide on the hot prefix, so the path that bypasses the
// region defines it too. `producer` REDEFINES it wide in the cold region, and
// the continuation reads it wide with `rejoin_use`. `extra_rejoin`, when given,
// is an instruction outside the region placed in the continuation, for example
// a write of the high half.
std::string wideLiveOutFixture(
    std::string_view producer,
    size_t body_instrs = 40,
    std::string_view extra_rejoin = "",
    std::string_view rejoin_use = "add-long v3 v1 v1") {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const-wide v1 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (" << producer << ")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << extra_rejoin << "  (" << rejoin_use << ")\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionWideLiveOutTest, FlagOffRejectsWideLiveOut) {
  auto off = mt::regionTestConfig();
  off.region_wide_result = false;
  auto res =
      mt::runSplitter("(I)V", wideLiveOutFixture("add-long v1 v1 v1"), off);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, AdmitsLongReturnsWide) {
  auto res = mt::runSplitter("(I)V", wideLiveOutFixture("add-long v1 v1 v1"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_long());
  EXPECT_EQ(mt::countOpcode(split, OPCODE_RETURN_WIDE), 1u);
  // The call block receives the wide result via move-result-wide.
  EXPECT_EQ(mt::countOpcode(res.main_method, OPCODE_MOVE_RESULT_WIDE), 1u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, WideZeroProducerDroppedNotCrash) {
  // The producers of a wide result inside the region are NOT all wide. One cold
  // arm writes a real `const-wide`; the other writes a NARROW `const 0` into
  // the same register, which leaves the high half unwritten. No type holds a
  // one-register value beside a wide pair, so the result has no type and the
  // region is DROPPED (no split, no abort). Returned as a `long`, that arm
  // would trip the IRTypeChecker run before emission with `(ZERO, TOP)` where
  // `(SCALAR1, SCALAR2)` is required.
  std::string code =
      "(\n  (load-param v0)\n"
      "  (const-wide v1 0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(40, "") +
      "  (if-eqz v0 :cold2)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      "  (const-wide v1 0x100000000)\n"
      "  (goto :rejoin)\n"
      "  (:cold2)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      "  (const v1 0)\n"
      "  (goto :rejoin)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      "  (add-long v3 v1 v1)\n"
      "  (return-void)\n)\n";
  // Must not abort at emission; the mixed-width wide result is dropped.
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates
          [method_splitting_impl::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, AdmitsDouble) {
  // const-wide 0 disambiguates to double via the add-double use.
  auto res = mt::runSplitter(
      "(I)V",
      wideLiveOutFixture("add-double v1 v1 v1", 40, "", "add-double v5 v1 v1"),
      mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::_double());
}

TEST_F(MethodSplitterRegionWideLiveOutTest, HighHalfConflictRejected) {
  // A NARROW write of the high half (v2) outside the region comes before the
  // wide use of the pair, so the region must be dropped even though lo_reg (v1)
  // looks clean.
  auto res = mt::runSplitter(
      "(I)V", wideLiveOutFixture("add-long v1 v1 v1", 40, "  (const v2 7)\n"),
      mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates
          [method_splitting_impl::CandidateFate::Evaluation_RegisterClass],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, HighHalfReusedAfterTheLastUse) {
  // After the continuation's wide use of the pair (v1, v2), v2 holds an int.
  // The pair is dead by then, so the int is another live range, and the region
  // splits.
  std::string code = wideLiveOutFixture("add-long v1 v1 v1");
  const std::string use = "  (add-long v3 v1 v1)\n";
  const auto at = code.find(use);
  ASSERT_NE(at, std::string::npos);
  code.insert(at + use.size(), "  (const v2 7)\n  (sput v2 \"LFoo;.hi:I\")\n");
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_long());
  EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
}

TEST_F(MethodSplitterRegionWideLiveOutTest, NarrowZeroOnTheBypassRejected) {
  // The path that skips the region brings a 32-bit `const v1 0` to the
  // continuation's `add-long`, which the region's wide result also reaches. A
  // zero suits an int or an object but not a wide pair, so that use's live
  // range has no one register class, and the region is refused. Only
  // unverifiable input has this shape.
  std::string code = wideLiveOutFixture("int-to-long v1 v0");
  const std::string wide_zero = "  (const-wide v1 0)\n";
  const auto at = code.find(wide_zero);
  ASSERT_NE(at, std::string::npos);
  code.replace(at, wide_zero.size(), "  (const v1 0)\n");
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates
          [method_splitting_impl::CandidateFate::Evaluation_RegisterClass],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, LowHalfReadApartRejected) {
  // An `if-eqz` reads v1, the low half of the wide result, as a 32-bit value
  // before the pair's wide use. `if-eqz` accepts an int or a reference, so its
  // register class says nothing, but reading half of a live pair is refused.
  // Only unverifiable input has this shape.
  auto res = mt::runSplitter("(I)V",
                             wideLiveOutFixture("add-long v1 v1 v1", 40,
                                                "  (if-eqz v1 :skip)\n"
                                                "  (sput v0 \"LFoo;.x:I\")\n"
                                                "  (:skip)\n"),
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates
          [method_splitting_impl::CandidateFate::Evaluation_RegisterClass],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionWideLiveOutTest, IsRegionSplitNeverHot) {
  auto res = mt::runSplitter("(I)V", wideLiveOutFixture("add-long v1 v1 v1"),
                             mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

TEST_F(MethodSplitterRegionWideLiveOutTest, DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", wideLiveOutFixture("add-long v1 v1 v1"),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}
