/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// A region split's return type must hold the value the split RETURNS, and that
// value is not always one the region produced.
//
// A result register can still hold the value the split was HANDED. That happens
// when no path wrote it, when a path copied a parameter into it, or when the
// only writer is skipped on a throw edge. Inside the split that value's static
// type is the DECLARED PARAMETER type. So a return type joined from the
// in-region writers alone can be too narrow for what `return` presents.
//
// `IRTypeChecker` never compares an integral return against the declared return
// type: `OPCODE_RETURN` does `assume_scalar` and never reads the proto. So a
// wrong integral return type is silent. The analysis is the only thing standing
// behind it, which is exactly why it is tested rather than assumed.

#include <gtest/gtest.h>

#include "ArtTypeCheck.h"
#include "DexClass.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionSupplySetTest : public RedexTest {};

namespace {

// Every case must show that a region candidate reached the typing of its
// result. A case whose region was refused before that, or which produced no
// candidate at all, asserts nothing about the return type.
void expectSupplySetWasExercised(const mt::SplitResult& res) {
  using F = msi::CandidateFate;
  const auto& f = res.stats.region_fates;
  const size_t typed = f[F::Evaluation_NetNotPositive] +
                       f[F::Selection_Displaced] + f[F::Emission_DexLimit] +
                       f[F::Emitted];
  EXPECT_GT(typed + mt::typingRefusals(res), 0u)
      << "no region candidate in this fixture reached live-out typing, so the "
         "row is not exercising supply completion"
      << mt::describeSelection(res);
}

// The rule, read off the split's OWN proto rather than guessed per case: when a
// parameter's value can still be in the result register at an exit, the split
// can `return` a value whose static type is that PARAMETER's declared type, so
// the declared return type must hold it. `IRTypeChecker` never compares a
// primitive `return` against the proto, so this assertion is the only check.
//
// It checks EVERY integral parameter, while the rule is about the parameters
// whose value may be returned. Nothing visible from a test tells those apart,
// so this deliberately over-approximates: it is exact for every fixture here,
// where each case's parameters can all be returned. A case that gains a
// parameter that cannot be returned must assert the expected return type
// directly instead of calling this, or it will report a false failure.
void expectReturnCoversIntParams(DexMethod* split) {
  const auto* rtype = split->get_proto()->get_rtype();
  ASSERT_NE(rtype, nullptr);
  ASSERT_TRUE(type::is_integral(rtype))
      << "split declares non-integral return " << show(rtype)
      << "; a row whose split returns outside the integral family is outside "
         "what this helper can speak about";
  bool saw_integral_param = false;
  for (const auto* arg : *split->get_proto()->get_args()) {
    if (type::is_object(arg) || type::is_wide_type(arg)) {
      continue;
    }
    saw_integral_param = true;
    // The parameter's type must be assignable to the declared return on ART's
    // integral order (Z < B < S < I, Z < C < I); a return of any other type
    // cannot carry a value of that parameter's type back out.
    EXPECT_TRUE(mt::art_types::accepts(rtype, arg))
        << "split declares return " << show(rtype)
        << " while taking integral parameter " << show(arg)
        << "; a handed-in value of that parameter's type must be covered";
  }
  EXPECT_TRUE(saw_integral_param)
      << "split has no integral parameter for the asserted supply relation";
}

} // namespace

// ---------------------------------------------------------------------------
// Shape 1: a path reaches the continuation without writing the result
// register.
// ---------------------------------------------------------------------------

TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_Int) {
  // `v0` enters as `I`, and the only in-region writer supplies `Z`. The value
  // can then be a `Z` or an `I`, and the integral family joins those to `I`,
  // so the split must declare `I`. Declaring `Z` would hand back a value
  // wider than the signature, which nothing checks for a primitive `return`.
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (add-int v2 v0 v0)
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sget-boolean "LFoo;.flag:Z")
      (move-result-pseudo v0)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v3 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()),
                             "LSupPassInt");
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    expectReturnCoversIntParams(split);
  }
}

// ---------------------------------------------------------------------------
// Shape 2: a write to the result register is a COPY of the parameter, so the
// argument still comes back out.
//
// The register is initialised on the hot path before the branch. Without that
// it is undefined on the path that skips the region, which is invalid bytecode
// and trips the reaching-defs replay rather than exercising anything.
// ---------------------------------------------------------------------------

TEST_F(MethodSplitterRegionSupplySetTest, CopyThroughMove_Int) {
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (move v3 v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v2 v3 v3)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LSupCopyInt");
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    expectReturnCoversIntParams(split);
  }
}

// ---------------------------------------------------------------------------
// Shape 4: an argument that is a constant without a dest. `is_a_const` matches
// two kinds of producer, and only one of them has a dest. The return typing
// must tell them apart before it can type anything.
// ---------------------------------------------------------------------------

// A literal const has a dest, and its width and type come from its uses.
// `value_of_assignments` must therefore type it by those uses and never hand it
// to `get_result_type_helper`, which `not_reached()`s on it. The split hands
// back either the constant 7, which it rematerializes, or the `boolean` it
// reads. ART merges the two into `byte`, the type `v0` has at the continuation
// in the original method.
TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_LiteralConstLiveIn) {
  std::string code = R"(
    (
      (const v0 7)
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:()V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0))
      (sget-boolean "LFoo;.flag:Z")
      (move-result-pseudo v0)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0))
      (add-int v3 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("()V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()),
                             "LSupLitConst");
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    const auto* rtype = split->get_proto()->get_rtype();
    ASSERT_NE(rtype, nullptr);
    EXPECT_EQ(type::_byte(), rtype)
        << "a literal const and a boolean should produce a byte return, got "
        << show(rtype);
  }
}

// ---------------------------------------------------------------------------
// Narrow integral parameters. Suppose the host holds a `C` or `Z` but the
// split declares the parameter `I`. Joined with everything else the paths
// give, the return then widens to `I`. The host's narrow use after the region
// (an invoke taking `C` or `Z`) rejects that at verification, and no Redex
// checker looks. So a region parameter carries the host's narrow type whenever
// the uses in the region accept it. The join of what the paths deliver follows
// ART's register merge, which keeps a narrow type wherever the paths allow one
// (`Z` with `C` is `C`). These cases check the resulting return type.
// ---------------------------------------------------------------------------

namespace {

// `v0` enters as `narrow`, is read by an `add-int` in the region (a use that
// requires `I`), is overwritten by `writer` on one arm only, and in the
// continuation is passed to `<Box>.valueOf(narrow)`, which accepts exactly
// `narrow`.
std::string narrowPassThrough(const std::string& sig,
                              const std::string& writer,
                              const std::string& box_call) {
  return R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 1 (0.0 0.0))
      )" +
         mt::sputChain(20, "", "v1") +
         R"(
      (add-int v2 v0 v0)
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 3 (0.0 0.0))
      )" +
         writer +
         R"(
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 2 (1.0 1.0))
      (invoke-static (v0) ")" +
         box_call + R"(")
      (move-result-object v3)
      (return-void)
    ))";
}

void expectSplitReturns(const mt::SplitResult& res, const DexType* expected) {
  ASSERT_FALSE(res.region_splits.empty());
  for (auto* split : res.region_splits) {
    EXPECT_EQ(split->get_proto()->get_rtype(), expected)
        << "split " << show(split) << " widens the host's narrow value";
  }
}

} // namespace

TEST_F(MethodSplitterRegionSupplySetTest, NarrowParam_CharWithIntToCharWriter) {
  auto res = mt::runSplitter(
      "(C)V",
      narrowPassThrough("(C)V", "(int-to-char v0 v2)",
                        "Ljava/lang/Character;.valueOf:(C)Ljava/lang/"
                        "Character;"),
      mt::regionTestConfig(), "LSupNarrowC");
  expectSplitReturns(res, type::_char());
}

TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParam_BooleanWithSgetBooleanWriter) {
  auto res = mt::runSplitter(
      "(Z)V",
      narrowPassThrough("(Z)V",
                        "(sget-boolean \"LFoo;.flag:Z\")\n"
                        "      (move-result-pseudo v0)",
                        "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;"),
      mt::regionTestConfig(), "LSupNarrowZ");
  expectSplitReturns(res, type::_boolean());
}

// A `const` writer has no type of its own; it is typed by the uses its value
// reaches, here the continuation's first instruction.
TEST_F(MethodSplitterRegionSupplySetTest, NarrowParam_CharWithConstWriter) {
  auto res = mt::runSplitter(
      "(C)V",
      narrowPassThrough("(C)V", "(const v0 65)",
                        "Ljava/lang/Character;.valueOf:(C)Ljava/lang/"
                        "Character;"),
      mt::regionTestConfig(), "LSupNarrowConst");
  expectSplitReturns(res, type::_char());
}

namespace {

// `v3` takes parameter `v0` on one region path and parameter `v4` on the other,
// and the continuation passes it to `use`.
std::string narrowParamsJoinedAtRejoin(const std::string& sig,
                                       const std::string& use) {
  return R"(
    (
      (load-param v0)
      (load-param v4)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 0 (1.0 1.0))
      (const v1 0)
      (move v3 v4)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 1 (0.0 0.0))
      )" +
         mt::sputChain(20, "", "v1") +
         R"(
      (if-eqz v1 :b)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 3 (0.0 0.0))
      (move v3 v0)
      (goto :rejoin)
      (:b)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 4 (0.0 0.0))
      (move v3 v4)
      (:rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 2 (1.0 1.0))
      (invoke-static (v3) ")" +
         use + R"(")
      (return-void)
    ))";
}

} // namespace

// Two parameters, `Z` and `C`, reach the result register on different paths.
// ART merges boolean with char to char, so the continuation's `(C)V` call
// verifies in the original method, and the split must return `C`: an `I` return
// is rejected at that call.
TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParam_BooleanAndCharJoinToChar) {
  auto res = mt::runSplitter(
      "(ZC)V", narrowParamsJoinedAtRejoin("(ZC)V", "LFoo;.takeChar:(C)V"),
      mt::regionTestConfig(), "LSupNarrowZC");
  expectSplitReturns(res, type::_char());
}

// The same shape with `Z` and `B`: boolean with byte merges to byte, which the
// continuation's `(B)V` call takes.
TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParam_BooleanAndByteJoinToByte) {
  auto res = mt::runSplitter(
      "(ZB)V", narrowParamsJoinedAtRejoin("(ZB)V", "LFoo;.takeByte:(B)V"),
      mt::regionTestConfig(), "LSupNarrowZB");
  expectSplitReturns(res, type::_byte());
}

// The same shape with `B` and `S`: byte with short merges to short, which the
// continuation's `(S)V` call takes.
TEST_F(MethodSplitterRegionSupplySetTest, NarrowParam_ByteAndShortJoinToShort) {
  auto res = mt::runSplitter(
      "(BS)V", narrowParamsJoinedAtRejoin("(BS)V", "LFoo;.takeShort:(S)V"),
      mt::regionTestConfig(), "LSupNarrowBS");
  expectSplitReturns(res, type::_short());
}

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
