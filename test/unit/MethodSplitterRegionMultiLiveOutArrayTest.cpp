/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Returning two or more values from a region in an `int[]` or `float[]`
// (`region_multi_primitive_array`), and how such a region ranks against a
// suffix taking the same cold code.

#include <gtest/gtest.h>

#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "ControlFlow.h"
#include "DexClass.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "SplitNetSaving.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionMultiLiveOutArrayTest : public RedexTest {};

namespace {

// The rest of the method after the region. The host keeps it for the path that
// skips the region, so a suffix taking the region's cold code has to copy it.
std::string rest() { return mt::hotContinuation(3 * mt::kRealisticCodeUnits); }

// A hot prefix, a cold region and its continuation, with `n_lo` int results
// v1..v<n_lo>. Each is defined in the hot prefix, so it also has a value on the
// path that skips the region. The cold region redefines each one and the
// continuation reads it, which makes it a result. `producer` is the opcode of
// the cold redefinitions (default `add-int`).
std::string multiLiveOutFixture(size_t n_lo,
                                size_t body_instrs = 60,
                                std::string_view producer = "add-int",
                                bool with_rest = true) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (const v" << (1 + i) << " 0)\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
  oss << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (" << producer << " v" << (1 + i) << " v0 v0)\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (add-int v0 v0 v" << (1 + i) << ")\n";
  }
  if (with_rest) {
    oss << rest();
  }
  oss << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results: an int in v1 and a float in v2 (from
// `int-to-float`). No one primitive array holds both, so they must not be
// returned in one.
std::string mixedLiveOutFixture(size_t body_instrs = 20) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (int-to-float v2 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-float v2 v2 v2)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results, each the result of a call, so each has exactly
// the callee's return type `rtype`. After the region, each is passed to a call
// that takes that same type. With `I`, an `int[]` carries them; this is the
// control. With `Z`, the region must be refused: the array would hand the host
// an int where it needs a boolean.
std::string calledLiveOutFixture(std::string_view rtype,
                                 size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (invoke-static () \"LFoo;.make:()"
      << rtype << "\")\n"
      << "  (move-result v1)\n"
      << "  (invoke-static () \"LFoo;.make:()" << rtype << "\")\n"
      << "  (move-result v2)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (invoke-static (v1) \"LFoo;.take:(" << rtype << ")V\")\n"
      << "  (invoke-static (v2) \"LFoo;.take:(" << rtype << ")V\")\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// `multiLiveOutFixture(2)`, but once its int value is dead, the result register
// v1 is reused outside the region to hold an object: the reused-spill-slot
// shape. The two live ranges do not overlap, and register allocation renumbers
// them apart before it gives each one a class.
std::string intLiveOutReusedAsObjectFixture(size_t body_instrs = 60) {
  std::string code = multiLiveOutFixture(2, body_instrs);
  const std::string tail = rest() + "  (return-void)\n)\n";
  auto at = code.rfind(tail);
  always_assert(at != std::string::npos);
  return code.substr(0, at) +
         "  (sget-object \"LFoo;.s:Ljava/lang/String;\")\n"
         "  (move-result-pseudo-object v1)\n"
         "  (invoke-virtual (v1) \"Ljava/lang/Object;.hashCode:()I\")\n"
         "  (move-result v3)\n" +
         tail;
}

// TWO cold regions that share one entry block, and so share the one hot-cold
// suffix that starts there.
//
// A hot prefix branches on v0 into two separate cold bodies that both continue
// at the same label. Each cold body redefines the same two ints its
// continuation reads, so each is a region candidate of its own with two
// results.
std::string sameEntryTwoRegionFixture(size_t body_instrs = 60,
                                      size_t tail_instrs = 0) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :second)\n"
      // first cold region
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (goto :rejoin)\n"
      // second cold region, same two results, same continuation
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-int v0 v0 v2)\n"
      // A COLD tail after the regions, shared by both paths. Empty by default;
      // `tail_instrs` adds code only the suffix takes.
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(tail_instrs, "") << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results: v1 gets a `byte` from a call in the region and v2
// an `int`. On the path that skips the region, v1 holds what `host` returns, a
// value of type `host_rtype`. After the region, both are added as `int`s.
std::string narrowLiveOutFixture(std::string_view host_rtype) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (invoke-static () \"LFoo;.host:()" << host_rtype << "\")\n"
      << "  (move-result v1)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "") << "  (invoke-static () \"LFoo;.make:()B\")\n"
      << "  (move-result v1)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-int v0 v0 v2)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       FlagOffRejectsMultipleLiveOuts) {
  // Without the flag, a region with two results is refused (no split).
  auto off = mt::without({"region_multi_primitive_array"});
  auto res = mt::runSplitter("(I)V", multiLiveOutFixture(2), off);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, AdmitsTwoIntReturnsIntArray) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

// The region returning two values competes on net saving with the terminal
// suffix that takes the same cold body. The host keeps the code after the
// region for the path that skips it, so the suffix's split has to copy that
// code. With a large continuation, the copy costs more than the region's array
// packing and unpacking; with a cheap one, it costs less.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_RegionWinsOverASuffixCopyingALargeContinuation) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::splitSignature(res);
  for (auto* split : res.suffix_splits) {
    EXPECT_EQ(split->str().find("$hot_cold"), std::string::npos)
        << mt::splitSignature(res);
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_SuffixWinsWhenTheContinuationIsCheap) {
  auto res = mt::runSplitter(
      "(I)V", multiLiveOutFixture(2, 60, "add-int", /*with_rest=*/false),
      mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::splitSignature(res);
  EXPECT_EQ(res.suffix_splits.size(), 1u) << mt::splitSignature(res);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ChargesOneArrayEpiloguePerReturnBlock) {
  // Every block that leaves the region gets its own return block that builds
  // and returns the array: `new-array`, one `aput` per element,
  // `return-object`. The model charges each such block as emitted. The passes
  // after this one may fold identical blocks; the charge does not predict them.
  // Here the two exiting blocks are both arms of a cold diamond, added after
  // the producers, each going to the continuation.
  const auto one_edge = multiLiveOutFixture(2);
  auto two_edges = one_edge;
  const std::string rejoin = "  (:rejoin)\n";
  const auto at = two_edges.find(rejoin);
  ASSERT_NE(at, std::string::npos);
  two_edges.insert(at,
                   "  (if-nez v0 :arm)\n"
                   "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
                       mt::sputChain(5, "epiA") +
                       "  (goto :rejoin)\n"
                       "  (:arm)\n"
                       "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n" +
                       mt::sputChain(5, "epiB"));
  const auto cfg = mt::regionTestConfig();
  // The region's dex growth outside its return blocks: the split's metadata
  // and its one load-param; in the call block, `invoke; move-result-object`, an
  // `aget` of each element at its index, and the `goto` to the continuation.
  size_t call = cfg.net_cu_method_metadata + cfg.net_cu_load_param +
                msi::opcode_code_units(OPCODE_INVOKE_STATIC) +
                msi::opcode_code_units(OPCODE_MOVE_RESULT_OBJECT) +
                msi::opcode_code_units(OPCODE_GOTO);
  // Each return block: `new-array` of two, an `aput` of each element at its
  // index, and `return-object`.
  size_t epilogue = instruction_lowering::const_code_units(OPCODE_CONST, 2) +
                    msi::opcode_code_units(OPCODE_NEW_ARRAY) +
                    msi::opcode_code_units(OPCODE_RETURN_OBJECT);
  for (int64_t i = 0; i < 2; i++) {
    call += instruction_lowering::const_code_units(OPCODE_CONST, i) +
            msi::opcode_code_units(OPCODE_AGET);
    epilogue += instruction_lowering::const_code_units(OPCODE_CONST, i) +
                msi::opcode_code_units(OPCODE_APUT);
  }
  for (const auto& [code, blocks] : std::vector<std::pair<std::string, size_t>>{
           {one_edge, 1}, {two_edges, 2}}) {
    auto res = mt::runSplitter("(I)V", code, cfg, "LEpi");
    ASSERT_EQ(res.region_splits.size(), 1u) << code;
    EXPECT_EQ(mt::countReturns(res.region_splits.front()), blocks) << code;
    const auto terms = mt::firstNetSaving(mt::runSplitter("(I)V", code, cfg));
    ASSERT_TRUE(terms.has_value()) << "the region was never evaluated";
    EXPECT_EQ(terms->dex_added, static_cast<int64_t>(call + blocks * epilogue))
        << code;
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, AdmitsThreeInt) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(3), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, MixedCategoryRejected) {
  // int + float results -> different array categories -> no primitive array.
  auto res =
      mt::runSplitter("(I)V", mixedLiveOutFixture(), mt::regionTestConfig());
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       CallProducedIntLiveOutsAdmitted) {
  // Control for the case below: identical shape, results typed exactly `int`,
  // so the only difference there is the narrower type.
  auto res = mt::runSplitter("(I)V", calledLiveOutFixture("I"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NarrowIntFamilyLiveOutsRejected) {
  // `boolean` results share the int category, but the generic `aput`/`aget`
  // round-trip hands them back as ints. Returning them through an `int[]` would
  // fail verification at the host's first narrow use, so they are refused
  // instead.
  auto res = mt::runSplitter("(I)V", calledLiveOutFixture("Z"),
                             mt::regionTestConfig());
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       MaxRegionOutputsCapsLiveOuts) {
  auto below = mt::regionTestConfig();
  below.max_region_outputs = 2;
  auto at = mt::regionTestConfig();
  at.max_region_outputs = 3;
  EXPECT_EQ(mt::runSplitter("(I)V", multiLiveOutFixture(3), below)
                .region_splits.size(),
            0u);
  EXPECT_EQ(
      mt::runSplitter("(I)V", multiLiveOutFixture(3), at).region_splits.size(),
      1u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, IsRegionSplitNeverHot) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", multiLiveOutFixture(3),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

// Two regions sharing an entry with their terminal suffix: whatever wins,
// something splits, and the outcome does not depend on the run.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_SameEntryCandidatesSplitDeterministically) {
  auto config = mt::regionTestConfig();
  auto a = mt::runSplitter("(I)V", sameEntryTwoRegionFixture(), config);
  auto b = mt::runSplitter("(I)V", sameEntryTwoRegionFixture(), config);
  EXPECT_GT(a.region_splits.size() + a.suffix_splits.size(), 0u);
  EXPECT_EQ(mt::splitSignature(a), mt::splitSignature(b));
}

// The host's own type for an argument is a valid parameter type only if it is
// the type ART gives the value. `v5` is `and-int` of a `char` and a `boolean`,
// which ART types as int (a bitwise operation is boolean only when both
// operands are). The join of the operands is `char`. Declaring the parameter
// `char` makes the call block pass an int where `char` is required.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NarrowParamFromMixedBitwiseHostValueIsInt) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (load-param v4)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 0 (1.0 1.0))\n"
      << "  (and-int v5 v0 v4)\n"
      << "  (const v1 0)\n"
      << "  (if-eqz v1 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(20, "", "v1") << "  (add-int v6 v5 v5)\n"
      << "  (sput v6 \"LFoo;.out:I\")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 2 (1.0 1.0))\n"
      << "  (sput v1 \"LFoo;.r:I\")\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(CZ)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(show(res.region_splits.front()->get_proto()), "(I)V");
}

// The register-class scan of a region returning several values must refuse a
// result register whose live range holds another class.
//
// This tests the `reg_class_sound` call on that path; the single-result path's
// call has its own tests. Both call the same scan, so a path no test checks is
// the one that can silently lose it.
//
// In `multiLiveOutFixture(2)`, the hot prefix's `const v1 0` reaches the
// continuation's `add-int` on the path that skips the region. Here another path
// from the prefix stores that zero as an object, which ART accepts. The int the
// call block copies out of the array reaches the `add-int` too, so the
// `sput-object` is in its live range.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RejectsALiveOutWhoseLiveRangeHoldsAnObject) {
  // Control first, so a refusal below cannot be blamed on the fixture being
  // unsplittable for some unrelated reason: the same shape without the object
  // use is admitted.
  auto admitted =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_EQ(admitted.region_splits.size(), 1u)
      << "the control fixture does not split, so the rejection below proves "
         "nothing";

  auto code = multiLiveOutFixture(2);
  const std::string prefix = "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
  const auto at = code.find(prefix);
  ASSERT_NE(at, std::string::npos);
  code.insert(at + prefix.size(),
              "  (if-gtz v0 :object)\n"
              "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n");
  const std::string end = "  (return-void)\n)\n";
  ASSERT_EQ(code.rfind(end), code.size() - end.size());
  code.replace(code.size() - end.size(), end.size(),
               "  (return-void)\n"
               "  (:object)\n"
               "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
               "  (sput-object v1 \"LFoo;.o:Ljava/lang/Object;\")\n"
               "  (return-void)\n)\n");
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// An int result whose register holds an object once the int is dead is
// admitted: the object is another live range.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       AdmitsALiveOutRegisterReusedAfterItsValueDies) {
  auto res = mt::runSplitter("(I)V", intLiveOutReusedAsObjectFixture(),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
}

// The region's `byte` in v1 meets an `int` from the host at the continuation,
// so the host holds v1 as an `int` there, and the code that follows reads it as
// one. The `int[]`'s `aget` gives it back as an `int`, which takes its place as
// well as a `byte` would.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       AdmitsANarrowValueAnIntMayReplace) {
  auto res = mt::runSplitter("(I)V", narrowLiveOutFixture("I"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// Here the host's own value is a `byte` too, so v1 is a `byte` at the
// continuation. Returning an `int` would make it wider than in the original
// method, where a later split may take it as a `byte` parameter, so no `int[]`
// carries it.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RefusesAnIntArrayThatWouldWidenANarrowRegister) {
  auto res = mt::runSplitter("(I)V", narrowLiveOutFixture("B"),
                             mt::regionTestConfig());
  for (auto* split : res.region_splits) {
    EXPECT_NE(split->get_proto()->get_rtype(),
              type::make_array_type(type::_int()))
        << mt::describeSelection(res);
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The first region only copies its `byte` argument in v3 into v1, so v1 is a
// `byte` at its continuation in the original method. The second region is typed
// against that method and takes v1 as a `byte` parameter. If an `int[]`
// returned v1 as an `int`, the second region's call block would pass that `int`
// to the `byte` parameter, which ART rejects.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RefusesAnIntArrayThatWouldWidenAHandedInValue) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (invoke-static () \"LFoo;.b:()B\")\n"
      << "  (move-result v3)\n"
      << "  (move v1 v3)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "ra") << "  (move v1 v3)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v2)\n"
      << "  (if-eqz v0 :end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(60, "rb") << "  (add-int v4 v1 v1)\n"
      << "  (sput v4 \"LFoo;.x:I\")\n"
      << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  bool second_region_split = false;
  for (auto* split : res.region_splits) {
    for (const auto& name : mt::reachableFieldNames(split)) {
      second_region_split |= name.find("rb") != std::string::npos;
    }
    EXPECT_NE(split->get_proto()->get_rtype(),
              type::make_array_type(type::_int()))
        << mt::describeSelection(res);
  }
  ASSERT_TRUE(second_region_split) << mt::describeSelection(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}
