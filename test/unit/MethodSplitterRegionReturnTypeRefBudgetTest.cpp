/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// A region split's proto return type is charged against the dex's type-ref
// budget, like its argument types. `DexState` counts every type a proto names,
// primitives included, and a dex need not reference the return type anywhere
// else: nothing in it names `char` until a split returns one.
//
// Each fixture pins the dex's type-ref ceiling just above the refs it already
// holds, so that the split's return type is the only ref that can cross it. A
// run with one slot must refuse the split for the type-ref limit, and the
// identical run with two slots must emit it. Together they show that the
// return type is what is charged.

#include <gtest/gtest.h>

#include <string>

#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionReturnTypeRefBudgetTest : public RedexTest {};

namespace {

// A hot-cold-hot method whose cold region writes int-family `v0`, which the
// continuation reads. `producer` writes it: `int-to-char` makes the split
// return a `char`, a type nothing else in the dex names (`int-to-char` has no
// type operand). `v1` is a constant the sputs read.
std::string intFamilyLiveOutFixture(const std::string& producer) {
  return R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" +
         mt::sputChain(20, "", "v1") + producer + R"(
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v2 v0 v0)
      (return-void)
    ))";
}

} // namespace

TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       PrimitiveReturnTypeRefChargedAgainstCeiling) {
  const auto code = intFamilyLiveOutFixture("(int-to-char v0 v0)");

  // With two slots the split is emitted, and it returns the `char` no other
  // ref in the dex names.
  auto loose = mt::runSplitterWithTypeRefSlack(
      "(I)V", code, mt::regionTestConfig(), "LBudgetCharLoose",
      /* type_ref_slack */ 2);
  ASSERT_EQ(loose.region_splits.size(), 1u) << mt::describeSelection(loose);
  EXPECT_EQ(loose.region_splits.front()->get_proto()->get_rtype(),
            type::_char());
  EXPECT_EQ(loose.stats.region_fates[msi::CandidateFate::Emission_DexLimit],
            0u);

  // With one slot, the new `char` type-ref would reach the ceiling.
  auto tight = mt::runSplitterWithTypeRefSlack(
      "(I)V", code, mt::regionTestConfig(), "LBudgetCharTight",
      /* type_ref_slack */ 1);
  EXPECT_EQ(tight.region_splits.size(), 0u);
  EXPECT_EQ(tight.stats.region_fates[msi::CandidateFate::Emission_DexLimit], 1u)
      << mt::describeSelection(tight);
}

TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       ReturnTypeTheDexAlreadyReferencesFitsInOneSlot) {
  // The control: an `int` return is a type the host's own proto names, so it
  // adds no type-ref and the split is emitted with one slot.
  auto res = mt::runSplitterWithTypeRefSlack(
      "(I)V", intFamilyLiveOutFixture("(add-int v0 v0 v0)"),
      mt::regionTestConfig(), "LBudgetInt", /* type_ref_slack */ 1);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_int());
}
