/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// A region split's return type must hold the value the split RETURNS, and that
// value is not always one the region produced.
//
// A result register can still hold the argument the split was passed. That
// happens when no path wrote it, when a path copied a parameter into it, or
// when the only writer is skipped on a throw edge. Inside the split that
// value's static type is the DECLARED PARAMETER type. So a return type joined
// from the writers inside the region alone can be too narrow for what `return`
// presents.
//
// `IRTypeChecker` never compares an integral return against the declared return
// type: `OPCODE_RETURN` does `assume_scalar` and never reads the proto. So a
// wrong integral return type is silent, and these tests are the only check on
// it. Each shape also has an object case. `IRTypeChecker` does compare
// `OPCODE_RETURN_OBJECT` against the proto, so a wrong object return is loud.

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

// `LSupBase;` and `LSupSub;` (a subtype), placed in the store so that the type
// checker and `RefChecker` can both resolve them (see `defineInStoreClass`).
std::vector<DexClass*> hierarchy() {
  auto* base = mt::defineInStoreClass("LSupBase;");
  return {base, mt::defineInStoreClass("LSupSub;", base->get_type())};
}

// Every case must show that a region candidate reached the typing of its
// result. A case whose region was refused before that, or which produced no
// candidate at all, asserts nothing about the return type.
void expectSupplySetWasExercised(const mt::SplitResult& res) {
  using F = msi::CandidateFate;
  const auto& f = res.stats.region_fates;
  const size_t typed = f[F::Evaluation_NetNotPositive] +
                       f[F::Selection_Displaced] +
                       f[F::Emission_StaleContinuation] +
                       f[F::Emission_DexLimit] + f[F::Emitted];
  EXPECT_GT(typed + mt::typingRefusals(res), 0u)
      << "no region candidate in this fixture reached live-out typing, so the "
         "row is not exercising supply completion"
      << mt::describeSelection(res);
}

// The object twin of `expectReturnCoversIntParams` below, which explains the
// rule. Reading BOTH ends from the emitted proto is what lets these cases see a
// missing parameter type at all. Asserting against a type the fixture gives
// does not: in a `Sub` parameter / `Base` writer shape, the join of the writers
// alone already holds it, so such a case passes even when the parameter's type
// is dropped from the join. Like its twin, it checks every parameter of its
// family.
void expectReturnCoversObjectParams(DexMethod* split) {
  const auto* rtype = split->get_proto()->get_rtype();
  ASSERT_NE(rtype, nullptr);
  ASSERT_TRUE(type::is_object(rtype))
      << "split declares non-object return " << show(rtype);
  bool saw_object_param = false;
  for (const auto* arg : *split->get_proto()->get_args()) {
    if (!type::is_object(arg)) {
      continue;
    }
    saw_object_param = true;
    EXPECT_TRUE(type::check_cast(arg, rtype))
        << "split declares return " << show(rtype) << " but takes parameter "
        << show(arg)
        << " whose value can be what it returns; the supply set is incomplete";
  }
  EXPECT_TRUE(saw_object_param)
      << "split has no object parameter for the asserted supply relation";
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

TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_Object) {
  // `v0` enters as `LSupSub;`. The cold region writes it on one arm only, so
  // the other arm returns the argument unchanged.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(LSupSub;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:(LSupSub;)V" 3 (0.0 0.0))
      (sget-object "LFoo;.base:LSupBase;")
      (move-result-pseudo-object v0)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res = mt::runSplitter("(LSupSub;)V", code, mt::regionTestConfig(),
                             "LSupPassObj", hierarchy());
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  expectReturnCoversObjectParams(res.region_splits.front());
}

TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_Int) {
  // The integral twin, where nothing in Redex would report a wrong answer. `v0`
  // enters as `I`, and the only writer in the region gives `Z`. The result can
  // then be a `Z` or an `I`, and the integral family joins those to `I`, so the
  // split must declare `I`. Declaring `Z` would return a value wider than the
  // signature, which nothing checks for a primitive `return`.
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

TEST_F(MethodSplitterRegionSupplySetTest, CopyThroughMove_Object) {
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(LSupSub;)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (move-object v3 v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 2 (1.0 1.0))
      (invoke-virtual (v3) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res = mt::runSplitter("(LSupSub;)V", code, mt::regionTestConfig(),
                             "LSupCopyObj", hierarchy());
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    expectReturnCoversObjectParams(split);
  }
}

TEST_F(MethodSplitterRegionSupplySetTest,
       CheckCastDefinesRefinedSupply_Object) {
  // A `check-cast` keeps the object's identity but refines the value's static
  // type. The cast result is therefore an ordinary definition inside the
  // region; the broader parameter type must not flow through and widen the
  // split's return type.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(LSupBase;)V" 0 (1.0 1.0))
      (const v1 0)
      (const v3 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(LSupBase;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (check-cast v0 "LSupSub;")
      (move-result-pseudo-object v3)
      (:rejoin)
      (.src_block "LFoo;.bar:(LSupBase;)V" 2 (1.0 1.0))
      (invoke-virtual (v3) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto classes = hierarchy();
  auto res = mt::runSplitter("(LSupBase;)V", code, mt::regionTestConfig(),
                             "LSupCastObj", classes);
  ASSERT_EQ(res.region_splits.size(), 1u)
      << "the check-cast result did not remain a valid region supply";
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            DexType::make_type("LSupSub;"));
}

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
// Shape 3: the only writer in the region is a throwing instruction, so on the
// catch edge the write never happened and the argument is returned.
// ---------------------------------------------------------------------------

TEST_F(MethodSplitterRegionSupplySetTest, ThrowEdge_Object) {
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(LSupSub;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (.try_start t)
      (sget-object "LFoo;.base:LSupBase;")
      (move-result-pseudo-object v0)
      (.try_end t)
      (goto :rejoin)
      (.catch (t))
      (.src_block "LFoo;.bar:(LSupSub;)V" 4 (0.0 0.0))
      (move-exception v4)
      (:rejoin)
      (.src_block "LFoo;.bar:(LSupSub;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res = mt::runSplitter("(LSupSub;)V", code, mt::regionTestConfig(),
                             "LSupThrowObj", hierarchy());
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    expectReturnCoversObjectParams(split);
  }
}

TEST_F(MethodSplitterRegionSupplySetTest, ThrowEdge_Int) {
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (add-int v5 v0 v0)
      (.try_start t)
      (sget-boolean "LFoo;.flag:Z")
      (move-result-pseudo v0)
      (.try_end t)
      (goto :rejoin)
      (.catch (t))
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (move-exception v4)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v3 v0 v0)
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                     R"(
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LSupThrowInt");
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

TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_ConstStringLiveIn) {
  // `v0` is not a parameter: its single reaching def is a `const-string`. So
  // the split recreates the value instead of taking it as an argument, and
  // `ClosureArgument::def` holds the producer itself. A `const-string`
  // publishes its value through `move-result-pseudo-object`, so it has NO dest.
  // `value_of_assignments` peels through `get_defs`, which must therefore
  // accept an instruction without a dest.
  //
  // The region writes `v0` on one arm with an unrelated reference type, so the
  // join of the writers alone is `LSupBase;`. The other arm returns the string.
  // `LSupBase;` and `String` share only `java.lang.Object`, which has no
  // `DexClass` here, so their join is untypable and the region is refused. Had
  // the const been dropped rather than joined, the split would have returned
  // the writers' `LSupBase;`.
  std::string code = R"(
    (
      (const-string "s")
      (move-result-pseudo-object v0)
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:()V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0))
      (sget-object "LFoo;.base:LSupBase;")
      (move-result-pseudo-object v0)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res = mt::runSplitter("()V", code, mt::regionTestConfig(),
                             "LSupConstStr", hierarchy());
  expectSupplySetWasExercised(res);
  EXPECT_TRUE(res.region_splits.empty()) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
}

// The negative control for the test above. A literal const has a dest, and its
// width and type come from its uses. `value_of_assignments` must therefore type
// it by those uses and never hand it to `get_result_type_helper`, which
// `not_reached()`s on it. The split returns either the constant 7, which it
// recreates, or the `boolean` it reads. ART merges the two into `byte`, the
// type `v0` has at the continuation in the original method.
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
// Shape 5: several results. Array returns go through their own branch, which
// types each result register on its own, parameter included. Every other case
// here has exactly one result, so without this case that branch would go
// untested.
// ---------------------------------------------------------------------------

TEST_F(MethodSplitterRegionSupplySetTest, PassThrough_TwoLiveOuts_Int) {
  // Two results, returned together as an `int[]`. `v0` enters as `I`, and only
  // ONE arm writes it, with a `Z`. The types that reach its return are
  // therefore {I, Z}, which join to `I` only when the argument's `I` is
  // counted. `v3` is written with an exact `I` on every path through the
  // region. Without the argument's `I`, the results would be a `Z` and an `I`,
  // and an `int[]` rightly refuses that mix. Counting it, both are exact `I`,
  // so this case tests the several-result branch without weakening that
  // refusal.
  auto cfg = mt::regionTestConfig();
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
      (sget "LFoo;.value:I")
      (move-result-pseudo v3)
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sget-boolean "LFoo;.flag:Z")
      (move-result-pseudo v0)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v4 v0 v0)
      (add-int v5 v3 v3)
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                     R"(
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, cfg, "LSupTwoInt");
  expectSupplySetWasExercised(res);
  ASSERT_FALSE(res.region_splits.empty())
      << "the positive fixture exercised supply completion but emitted no "
         "region split";
  for (auto* split : res.region_splits) {
    const auto* rtype = split->get_proto()->get_rtype();
    ASSERT_NE(rtype, nullptr);
    EXPECT_EQ(rtype, type::make_array_type(type::_int()))
        << "split declares return " << show(rtype)
        << ", so a live-out whose handed-in value is `I` is being returned "
           "through a narrower element type";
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

// An `int[]` return stores and loads with plain `aput`/`aget`, which erases a
// narrow category, so a `C` result must never go through an `int[]`. It could
// reach one only if its parameter were widened to `I` first. Kept narrow, the
// `char` beside the `int` makes a mixed pair, which goes into a boxed
// `Object[]` that boxes the `char` as a `Character`.
TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParam_CharBesideIntIsBoxedNotIntArray) {
  auto cfg = mt::regionTestConfig();
  // A cold body large enough that boxing the results pays.
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(C)V" 0 (1.0 1.0))
      (const v1 0)
      (const v4 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(C)V" 1 (0.0 0.0))
      )" + mt::sputChain(200, "", "v1") +
                     R"(
      (add-int v2 v0 v0)
      (sget "LFoo;.value:I")
      (move-result-pseudo v4)
      (if-eqz v1 :skip)
      (.src_block "LFoo;.bar:(C)V" 3 (0.0 0.0))
      (int-to-char v0 v2)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:(C)V" 2 (1.0 1.0))
      (invoke-static (v0) "Ljava/lang/Character;.valueOf:(C)Ljava/lang/Character;")
      (move-result-object v3)
      (add-int v5 v4 v4)
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                     R"(
      (return-void)
    ))";
  auto res = mt::runSplitter("(C)V", code, cfg, "LSupNarrowK2");
  expectSplitReturns(res, type::make_array_type(type::java_lang_Object()));
}

// ---------------------------------------------------------------------------
// The integral merge with several results. Each is typed by the join of the
// types that reach it, and the array is chosen from the joined types: two `I`
// results share an `int[]`, while a narrow one beside an `I` goes into a boxed
// `Object[]`. Both tests below join a result from two narrow parameters on
// different paths, and check the host and split against ART's integral rules.
// ---------------------------------------------------------------------------

namespace {

// `v3` takes parameter `v0` on one path through the region and parameter `v4`
// on the other. `v5` is an `int` the region writes. Both are used in the
// continuation: `v3` by `use_v3`, `v5` by an `add-int`.
std::string twoLiveOutsJoinedFromParams(const std::string& sig,
                                        const std::string& use_v3) {
  return R"(
    (
      (load-param v0)
      (load-param v4)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 0 (1.0 1.0))
      (const v1 0)
      (const v5 0)
      (move v3 v4)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 1 (0.0 0.0))
      )" +
         mt::sputChain(200, "", "v1") +
         R"(
      (sget "LFoo;.value:I")
      (move-result-pseudo v5)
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
         use_v3 + R"(")
      (add-int v6 v5 v5)
      )" +
         mt::hotContinuation(3 * mt::kRealisticCodeUnits) + R"(
      (return-void)
    ))";
}

} // namespace

// `byte` with `char` merges to `int`, so both results are `I` and share an
// `int[]`.
TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParams_ByteAndCharJoinToIntArray) {
  auto res = mt::runSplitter(
      "(BC)V", twoLiveOutsJoinedFromParams("(BC)V", "LFoo;.takeInt:(I)V"),
      mt::regionTestConfig(), "LSupJoinBC");
  expectSplitReturns(res, type::make_array_type(type::_int()));
}

// `boolean` with `char` merges to `char`, which never shares an `int[]` with
// the `int` beside it: the pair is boxed, and the continuation's `(C)V` call
// still receives a `char`.
TEST_F(MethodSplitterRegionSupplySetTest,
       NarrowParams_BooleanAndCharJoinToCharAreBoxed) {
  auto res = mt::runSplitter(
      "(ZC)V", twoLiveOutsJoinedFromParams("(ZC)V", "LFoo;.takeChar:(C)V"),
      mt::regionTestConfig(), "LSupJoinZC");
  expectSplitReturns(res, type::make_array_type(type::java_lang_Object()));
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
