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

#include <limits>
#include <string>
#include <string_view>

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

// A hot-cold-hot method whose cold region has one OBJECT result. The result
// `v0` is produced by `const-string`, so its type (`java.lang.String`) is
// referenced NOWHERE else in the dex: `const-string` carries a string operand,
// not a type operand, and nothing else here names `String`. So `String` is a
// new type-ref that only the split's proto return type adds. `v1` is a constant
// the sputs read.
std::string constStringObjLiveOutFixture() {
  return std::string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )") +
         mt::sputChain(20, "", "v1") +
         R"(
      (const-string "hello")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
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

TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       ObjectReturnTypeRefChargedAgainstCeiling) {
  const std::string_view sig = "(Ljava/lang/Object;)V";
  const std::string code = constStringObjLiveOutFixture();

  // With two slots the split is emitted, and it returns the `String` no other
  // ref in the dex names.
  auto loose = mt::runSplitterWithTypeRefSlack(
      sig, code, mt::regionTestConfig(), "LBudgetLoose",
      /* type_ref_slack */ 2);
  ASSERT_EQ(loose.region_splits.size(), 1u) << mt::describeSelection(loose);
  EXPECT_EQ(loose.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_String());
  EXPECT_EQ(loose.stats.region_fates[msi::CandidateFate::Emission_DexLimit],
            0u);

  // With one slot, the new `String` type-ref would reach the ceiling.
  auto tight = mt::runSplitterWithTypeRefSlack(
      sig, code, mt::regionTestConfig(), "LBudgetTight",
      /* type_ref_slack */ 1);
  EXPECT_EQ(tight.region_splits.size(), 0u);
  EXPECT_EQ(tight.stats.region_fates[msi::CandidateFate::Emission_DexLimit], 1u)
      << mt::describeSelection(tight);
}

namespace {

// A cold region that writes a `char` `v0` and an `int` `v3`, which the
// continuation reads. No array holds both, so the split boxes them into an
// `Object[]`: `v0` is a `char` on the path that skips the region too, so an
// `int[]`, which would give it back as an `int`, may not carry it. Boxing calls
// `Character.valueOf:(C)` and `Character.charValue:()C`, which name `char`, a
// type nothing else in the dex names.
std::string boxedCharLiveOutFixture() {
  return R"(
    (
      (load-param v0)
      (int-to-char v0 v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" +
         mt::sputChain(20, "", "v1") + R"(
      (int-to-char v0 v1)
      (add-int v3 v1 v1)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v2 v0 v3)
      (return-void)
    ))";
}

} // namespace

// The boxing method-refs' prototypes are charged too. The split adds four
// type-refs: `Object[]`, the wrappers `Character` and `Integer`, and the `char`
// that only `Character.valueOf:(C)` and `Character.charValue:()C` name. Four
// slots must refuse it and five must emit it.
TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       BoxingMethodPrototypeTypeRefsChargedAgainstCeiling) {
  const auto code = boxedCharLiveOutFixture();
  // No suffix may take the cold block and its continuation.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto loose = mt::runSplitterWithTypeRefSlack(
      "(I)V", code, cfg, "LBudgetBoxLoose", /* type_ref_slack */ 5);
  ASSERT_EQ(loose.region_splits.size(), 1u) << mt::describeSelection(loose);
  EXPECT_EQ(loose.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  auto tight = mt::runSplitterWithTypeRefSlack(
      "(I)V", code, cfg, "LBudgetBoxTight", /* type_ref_slack */ 4);
  EXPECT_EQ(tight.region_splits.size(), 0u) << mt::describeSelection(tight);
  EXPECT_EQ(tight.stats.region_fates[msi::CandidateFate::Emission_DexLimit], 1u)
      << mt::describeSelection(tight);
}

namespace {

// A hot method with two cold regions in a row, `first_sputs` (`a_`) and
// `second_sputs` (`b_`) long. Each writes a `char` `v0` and an `int` `v3` that
// its continuation reads, so each split boxes both into an `Object[]`, as in
// `boxedCharLiveOutFixture`.
std::string twoRegionFixture(size_t first_sputs, size_t second_sputs) {
  const std::string box_writes = R"(
      (int-to-char v0 v1)
      (add-int v3 v1 v1)
  )";
  return R"(
    (
      (load-param v0)
      (int-to-char v0 v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin1)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" +
         mt::sputChain(first_sputs, "a", "v1") + box_writes + R"(
      (:rejoin1)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v2 v0 v3)
      (if-eqz v1 :rejoin2)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      )" +
         mt::sputChain(second_sputs, "b", "v1") + box_writes + R"(
      (:rejoin2)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (add-int v2 v0 v3)
      (return-void)
    ))";
}

// `regionTestConfig` with no suffix split, so that each cold block can only
// leave as its own region.
msi::Config regionsOnlyConfig() {
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  return cfg;
}

} // namespace

// A method-ref an earlier split added counts as the dex's own. Both regions
// box a `char` and an `int`. The first adds five method-refs, its own and the
// four boxing ones, and the second only its own, so six to spare emit both.
// With five, the first takes them all and the second is refused.
TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       BoxingMethodRefsAddedByAnEarlierSplitCountOnce) {
  const auto code = twoRegionFixture(40, 30);
  auto loose = mt::runSplitterWithRefSlack("(I)V", code, regionsOnlyConfig(),
                                           "LBudgetBoxTwiceLoose",
                                           /* type_ref_slack */ 100,
                                           /* method_ref_slack */ 6);
  ASSERT_EQ(loose.region_splits.size(), 2u) << mt::describeSelection(loose);
  for (const auto* split : loose.region_splits) {
    EXPECT_EQ(split->get_proto()->get_rtype(),
              type::make_array_type(type::java_lang_Object()));
  }
  auto tight = mt::runSplitterWithRefSlack("(I)V", code, regionsOnlyConfig(),
                                           "LBudgetBoxTwiceTight",
                                           /* type_ref_slack */ 100,
                                           /* method_ref_slack */ 5);
  EXPECT_EQ(tight.region_splits.size(), 1u) << mt::describeSelection(tight);
  EXPECT_EQ(tight.stats.dex_limits_hit, 1u);
}

namespace {

// A hot method with two cold regions in a row. The first, 40 sputs long, writes
// a `char` `v0` and an `int` `v3` that its continuation reads, so its split
// boxes both into an `Object[]` as in `boxedCharLiveOutFixture`, and it ranks
// first. The second, 20 sputs long, runs `second_writes`: its split returns
// what that writes of `v0` and `v3`, which the method reads after it, or `void`
// when it writes neither.
std::string boxedRegionThenFixture(std::string_view second_writes) {
  return R"(
    (
      (load-param v0)
      (int-to-char v0 v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin1)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" +
         mt::sputChain(40, "a", "v1") + R"(
      (int-to-char v0 v1)
      (add-int v3 v1 v1)
      (:rejoin1)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v2 v0 v3)
      (if-eqz v1 :rejoin2)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      )" +
         mt::sputChain(20, "b", "v1") + std::string(second_writes) + R"(
      (:rejoin2)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (add-int v2 v0 v3)
      (return-void)
    ))";
}

// Where the outcome `fate` was first recorded among the first iteration's
// region records.
size_t firstRecordWithFate(const mt::SplitResult& res,
                           msi::CandidateFate fate) {
  for (size_t i = 0; i < res.evaluations.size(); ++i) {
    const auto& e = res.evaluations[i];
    if (e.kind == msi::SplitKind::Region && e.iteration == 0 &&
        e.fate == fate) {
      return i;
    }
  }
  return res.evaluations.size();
}

} // namespace

// Boxing makes a split's method-refs differ per candidate. The boxed region
// ranks first and needs five: its own, `Character.valueOf`,
// `Character.charValue`, `Integer.valueOf` and `Integer.intValue`. With four
// to spare it is refused, and the `void` region after it, which needs only its
// own, is still emitted. The dex is refused a split once.
TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       BoxedRegionRefusedForMethodRefsKeepsLaterRegions) {
  auto res = mt::runSplitterWithRefSlack(
      "(I)V", boxedRegionThenFixture(""), regionsOnlyConfig(),
      "LBudgetBoxRefusedFirst", /* type_ref_slack */ 100,
      /* method_ref_slack */ 4);
  const auto refused =
      firstRecordWithFate(res, msi::CandidateFate::Emission_DexLimit);
  const auto emitted = firstRecordWithFate(res, msi::CandidateFate::Emitted);
  ASSERT_LT(refused, emitted) << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_void());
  EXPECT_EQ(res.stats.dex_limits_hit, 1u);
}

// A refused split charges nothing, so a later one can take what it would have
// taken. The boxed region ranks first. Its five method-refs fit, but it needs
// four new type-refs, `Object[]`, `Character`, `Integer` and `char`, with room
// for one, so it is refused. The region after it returns a `char`, and takes
// that type-ref and one of the five method-refs.
TEST_F(MethodSplitterRegionReturnTypeRefBudgetTest,
       RefusedBoxedRegionChargesNothingAndKeepsLaterRegions) {
  auto res = mt::runSplitterWithRefSlack(
      "(I)V", boxedRegionThenFixture("(int-to-char v0 v0)"),
      regionsOnlyConfig(), "LBudgetBoxRefusedChar", /* type_ref_slack */ 2,
      /* method_ref_slack */ 5);
  const auto refused =
      firstRecordWithFate(res, msi::CandidateFate::Emission_DexLimit);
  const auto emitted = firstRecordWithFate(res, msi::CandidateFate::Emitted);
  ASSERT_LT(refused, emitted) << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_char());
  EXPECT_EQ(res.stats.dex_limits_hit, 1u);
}
