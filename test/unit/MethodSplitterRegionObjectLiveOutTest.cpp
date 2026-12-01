/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold regions with one object result. The split's return type is the join
// of the types the result register may hold at the continuation, never a
// blanket `java.lang.Object` upcast, which the verifier rejects at a narrower
// use. The region is refused when that type:
//   - provably fails what a use after the region requires;
//   - is wider than the register's type at the continuation in the original
//     method;
//   - fails `RefChecker::check_type`, e.g. an external supertype above the
//     min-sdk floor.
// It is also refused when the result register mixes object and primitive
// values, or may hold an object whose constructor has not run.

#include <gtest/gtest.h>

#include <algorithm>

#include "Creators.h"
#include "DexClass.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionObjectLiveOutTest : public RedexTest {};

namespace {

// Build a hot-cold-hot fixture with a Ljava/lang/Object signature. The cold
// body is padded with sputs, which read int v1 and leave v0 alone, and ends
// with `producer`, an instruction that writes object v0. The continuation reads
// v0, so v0 is the region's result.
std::string objFixture(std::string_view producer) {
  std::string body;
  body.reserve(512);
  body += mt::sputChain(20, "", "v1");
  body += "  ";
  body.append(producer);
  body += "\n";
  std::string sig = "(Ljava/lang/Object;)V";
  // A custom hot-cold-hot body: `hotColdHotCfg` uses `(load-param v0)`, which
  // types v0 as int, and this fixture needs an object input
  // (`load-param-object`). The if-eqz tests int v1 rather than object v0:
  // testing an object against zero is valid DEX, but this way is cleaner.
  return std::string(R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:)") +
         sig +
         R"(" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
         sig +
         R"(" 1 (0.0 0.0))
      )" +
         body + R"(
      (:rejoin)
      (.src_block "LFoo;.bar:)" +
         sig + R"(" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
}

} // namespace

// =================================================================
// Admission
// =================================================================

TEST_F(MethodSplitterRegionObjectLiveOutTest, ObjectLiveOut_AdmitsMoveObject) {
  // The use after the region requires exactly Object, which accepts every
  // reference, so the compatibility check must never reject it.
  auto res = mt::runSplitter("(Ljava/lang/Object;)V",
                             objFixture("(move-object v0 v0)"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_Object());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest, ObjectLiveOut_AdmitsIgetObject) {
  // `iget-object` reads a field of receiver v0, a legal Object. Its
  // `move-result-pseudo-object` writes the result back into v0, the region's
  // result.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (iget-object v0 "Ljava/lang/Object;.value:Ljava/lang/Object;")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_Object());
}

TEST_F(MethodSplitterRegionObjectLiveOutTest, ObjectLiveOut_AdmitsSgetObject) {
  // sget-object of a String-typed static field: the result is typed exactly as
  // `java.lang.String` (not `java.lang.Object`).
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (sget-object "LFoo;.s:Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_String());
}

// Here the result is read after the region as an `invoke-polymorphic` argument.
// Such an argument takes its type from the call site's own signature, not from
// a method proto, and nothing here models that, so the register's class stays
// unknown. The candidate is refused, and the build goes on.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_ReadByInvokePolymorphicIsRefused) {
  const std::string sig =
      "(Ljava/lang/Object;Ljava/lang/invoke/MethodHandle;)V";
  std::string code = R"(
    (
      (load-param-object v0)
      (load-param-object v3)
      (.src_block "LFoo;.bar:)" +
                     sig + R"(" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:)" +
                     sig + R"(" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (const-string "hello")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:)" +
                     sig + R"(" 2 (1.0 1.0))
      (invoke-polymorphic (v3 v0) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "(Ljava/lang/Object;)V")
      (return-void)
    ))";
  mt::SplitResult res;
  EXPECT_NO_THROW(res = mt::runSplitter(sig, code, mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest, ObjectLiveOut_AdmitsConstString) {
  // `const-string` produces its value through a `move-result-pseudo-object`:
  // the visible dest (v0) is on the pseudo, not the const-string itself. The
  // scan of the region's results must find the pseudo's dest and type it
  // exactly as `java.lang.String` (sget-object/iget-object/invoke-result are
  // tested by the sibling Admits* tests).
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (const-string "hello")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_String());
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_AdmitsInvokeResultObject) {
  // Region contains an invoke-virtual returning an object, captured via
  // move-result-object into v0. A block headed by `move-result` is never a
  // head, and a region has a single entry, so the invoke and its paired
  // move-result are both in the region.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
      (move-result-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  // Typed exactly from the invoke's String rtype -- not java.lang.Object.
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_String());
}

// =================================================================
// Shapes that stay rejected with object results enabled
// =================================================================

TEST_F(MethodSplitterRegionObjectLiveOutTest, ObjectLiveOut_K2StillRejected) {
  // Two distinct result registers (v0 object + v3 int) -> rejected.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;" 0 (1.0 1.0))
      (const v3 7)
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (move-object v0 v0)
      (const v3 42)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)Ljava/lang/Object;" 2 (1.0 1.0))
      (sput v3 "LFoo;.k:I")
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits, "v3") +
                     R"(
      (return-object v0)
    ))";
  // The array returns are switched off explicitly: `regionTestConfig()` has
  // them on, so a test about their ABSENCE has to state it.
  auto off = mt::without(mt::kMultiOutputTiers);

  // Positive control, mandatory: with the array returns on, the fixture must
  // split, which keeps it from drifting below the net-saving floor.
  auto on = mt::regionTestConfig();
  ASSERT_EQ(mt::runSplitter("(Ljava/lang/Object;)Ljava/lang/Object;", code, on,
                            "LK2Ctl")
                .region_splits.size(),
            1u)
      << "fixture no longer admits with the tiers on; the rejection below "
         "would be vacuous";

  auto res =
      mt::runSplitter("(Ljava/lang/Object;)Ljava/lang/Object;", code, off);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_RejectsObjectIntMixedLiveOut) {
  // A diamond whose result v0 is an object (`String`) on one arm and an int on
  // the other. To the register allocator, OBJECT meet NORMAL is CONFLICT.
  // `art::declare_result` cannot join an object with a primitive, so it returns
  // nullptr and the region is dropped. This is the object/primitive counterpart
  // of the int+float refusal.
  std::string body_a = "  " + mt::sputChain(8, "");
  std::string body_b = "  " + mt::sputChain(8, "") +
                       "  (sget-object \"LFoo;.s:Ljava/lang/String;\")\n"
                       "  (move-result-pseudo-object v0)\n";
  std::string body_c = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  auto res =
      mt::runSplitter("(I)V", mt::multiBlockHammockCfg(body_a, body_b, body_c),
                      mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_RejectsUninitializedObject) {
  // The result is a `new-instance` result whose `<init>` has not run. The split
  // could not return it, because the split method cannot recreate the
  // uninitialized state, so the check on the result refuses it.
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V",
                      objFixture("(new-instance \"Ljava/lang/Object;\")\n"
                                 "  (move-result-pseudo-object v0)"),
                      mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats
          .region_fates[msi::CandidateFate::Evaluation_LiveOutUninitialized],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// The check on the region's exit: the result `v0` meets, after the region, a
// `new-instance` result from the hot path whose `<init>` has not run, so the
// register may hold an object under construction there. Nothing in the region
// constructs an object and no argument is uninitialized, so only the check on
// the result sees it, and it refuses the region. (ART would not accept a read
// of such a merged register; the check is defensive.)
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_RejectsALiveOutMergedWithAnUninitializedObject) {
  constexpr std::string_view kSig = "(Ljava/lang/Object;)V";
  auto sb = [&](int id, std::string_view w) {
    return "  (.src_block \"LFoo;.bar:" + std::string(kSig) + "\" " +
           std::to_string(id) + " " + std::string(w) + ")\n";
  };
  std::string code = "(\n  (load-param-object v3)\n";
  code += sb(0, "(1.0 1.0)");
  code += "  (new-instance \"Ljava/lang/Object;\")\n";
  code += "  (move-result-pseudo-object v0)\n";
  code += "  (const v1 0)\n";
  code += "  (if-eqz v1 :rejoin)\n";
  code += sb(1, "(0.0 0.0)");
  code += mt::sputChain(20, "", "v1");
  code += "  (sget-object \"LFoo;.o:Ljava/lang/Object;\")\n";
  code += "  (move-result-pseudo-object v0)\n";
  code += "  (:rejoin)\n";
  code += sb(2, "(1.0 1.0)");
  code += "  (invoke-virtual (v0) \"Ljava/lang/Object;.hashCode:()I\")\n";
  code += "  (move-result v2)\n";
  code += "  (return-void)\n)\n";
  auto res = mt::runSplitter(std::string(kSig), code, mt::regionTestConfig());
  EXPECT_EQ(mt::admittedSeeds(res), 1u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats
          .region_fates[msi::CandidateFate::Evaluation_LiveOutUninitialized],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_RejectsUnloadableExternalType) {
  // The result's type is `java.io.PrintStream`, an external framework type.
  // This test has no min-sdk API model, and without one every non-whitelisted
  // external type is treated as unloadable. So `RefChecker::check_type` rejects
  // it: a joined common supertype above the min-sdk floor must not become the
  // split's return type.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (sget-object "Ljava/lang/System;.out:Ljava/io/PrintStream;")
      (move-result-pseudo-object v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (move-result v2)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutTypeIllegal],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// =================================================================
// Determinism, and writers outside the region
// =================================================================

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(Ljava/lang/Object;)V",
                           objFixture("(move-object v0 v0)"),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_OutOfRegionWriterDoesNotSetRtype) {
  // The declared return type must be satisfied by the producer INSIDE the
  // region, because that is what the split's `return-object` actually returns.
  // Here the result register is also written outside the region, on the hot
  // path that bypasses it, with an unrelated type (`String` outside, `Integer`
  // inside). The walk over the uses after the region and the join of the
  // producers' types both start from the writers inside the region only, so a
  // writer outside cannot set the return type.
  std::string code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v1 0)
      (sget-object "LFoo;.s:Ljava/lang/String;")
      (move-result-pseudo-object v2)
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (sget-object "LFoo;.i:Ljava/lang/Integer;")
      (move-result-pseudo-object v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (invoke-virtual (v2) "Ljava/lang/Object;.hashCode:()I")
      (move-result v3)
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(Ljava/lang/Object;)V", code, mt::regionTestConfig());
  // Whether the region is admitted is not the point; if it IS admitted, the
  // return type must be one the producer inside the region satisfies. Emission
  // runs the IRTypeChecker, so an unsound return type would abort the run
  // rather than reach these assertions.
  ASSERT_EQ(res.region_splits.size(), 1u)
      << "fixture did not admit a region; the assertion below would be vacuous";
  const auto* rtype = res.region_splits.front()->get_proto()->get_rtype();
  EXPECT_TRUE(rtype == DexType::make_type("Ljava/lang/Integer;") ||
              rtype == type::java_lang_Object())
      << "declared rtype " << show(rtype)
      << " is not satisfied by the in-region Integer producer";
}

// =================================================================
// The register's type at the continuation in the original method
// =================================================================

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_HandedInValueNeverWidensTheWriteBack) {
  // The first cold arm reads v2 as an `LBaseW;` and copies it into v1. Two
  // definitions of v2 reach that arm, both an `LImplW;`, so the split takes v2
  // as an `LImplW;` rather than the `LBaseW;` its use needs, and returns v1 as
  // an `LImplW;`. A return of `LBaseW;` would be wider than the `LImplW;` v1
  // holds at the arm's continuation in the original method, which the second
  // cold arm takes as a parameter. Both arms split.
  ClassCreator iface_creator(DexType::make_type("LIfaceH;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* iface = iface_creator.create();
  auto* base = mt::defineInStoreClass("LBaseW;");
  ClassCreator impl_creator(DexType::make_type("LImplW;"));
  impl_creator.set_super(base->get_type());
  impl_creator.set_access(ACC_PUBLIC);
  impl_creator.add_interface(iface->get_type());
  const std::vector<DexClass*> classes{iface, base, impl_creator.create()};
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.p0:LImplW;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.p1:LImplW;")
      (move-result-pseudo-object v2)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :h)
      (.src_block "LFoo;.bar:(I)V" 7 (1.0 1.0))
      (sget-object "LFoo;.r0:LImplW;")
      (move-result-pseudo-object v2)
      (:h)
      (.src_block "LFoo;.bar:(I)V" 8 (1.0 1.0))
      (if-eqz v0 :first)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(60, "coldA") +
                           R"(
      (invoke-virtual (v2) "LBaseW;.m:()V")
      (move-object v1 v2)
      (:first)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (invoke-interface (v1) "LIfaceH;.m:()V")
      )" + mt::sputChain(30, "mid") +
                           R"(
      (if-eqz v0 :second)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      )" + mt::sputChain(60, "coldB") +
                           R"(
      (if-eqz v0 :skip)
      (.src_block "LFoo;.bar:(I)V" 4 (0.0 0.0))
      (sget-object "LFoo;.b0:LImplW;")
      (move-result-pseudo-object v1)
      (:skip)
      (.src_block "LFoo;.bar:(I)V" 5 (0.0 0.0))
      (sput v0 "LFoo;.skip:I")
      (:second)
      (.src_block "LFoo;.bar:(I)V" 6 (1.0 1.0))
      (invoke-interface (v1) "LIfaceH;.m:()V")
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                           R"(
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo", classes);
  ASSERT_EQ(res.region_splits.size(), 2u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u)
      << mt::describeSelection(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (auto* split : res.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(split), "");
    if (split->get_proto()->get_rtype() != type::_void()) {
      EXPECT_EQ(split->get_proto()->get_rtype(), DexType::make_type("LImplW;"));
    }
  }
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_UnknownOriginalTypeRefusesTheWriteBack) {
  // v2 holds an `LUnkA;` or an `LUnkB;`, classes Redex has no definition for,
  // so type inference gives v1 no type where the arm continues. The arm stores
  // v2 as an `Object`, so its parameter is `Object`, and copies it into v1; the
  // code after the arm stores v1 as an `LUnkBase;`. The split would return
  // `Object`, and on a device where both classes extend `LUnkBase;` that store
  // fails verification. `Object` is wider than every class that reaches v1 in
  // the original method, so the region is refused.
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.p0:LUnkA;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.p1:LUnkA;")
      (move-result-pseudo-object v2)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :h)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sget-object "LFoo;.r0:LUnkB;")
      (move-result-pseudo-object v2)
      (:h)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(60, "") +
                           R"(
      (sput-object v2 "LFoo;.o:Ljava/lang/Object;")
      (move-object v1 v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput-object v1 "LFoo;.sink:LUnkBase;")
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                           R"(
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_TRUE(res.region_splits.empty()) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      1u)
      << mt::describeSelection(res);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_UnknownOriginalTypeWithAnInterfaceBoundsNothing) {
  // As above, but v2 holds an `LUnkA;` or an `LUIface;`, an interface. Type
  // inference still gives v1 no type where the arm continues, and the code
  // after the arm stores v1 as an `LUIface;`. ART treats an interface type like
  // `Object` when it assigns and merges references, so the `Object` the split
  // returns is no wider than what v1 held, and the region splits.
  ClassCreator iface_creator(DexType::make_type("LUIface;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  const std::vector<DexClass*> classes{iface_creator.create()};
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.p0:LUnkA;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.p1:LUnkA;")
      (move-result-pseudo-object v2)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :h)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sget-object "LFoo;.r0:LUIface;")
      (move-result-pseudo-object v2)
      (:h)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(60, "") +
                           R"(
      (sput-object v2 "LFoo;.o:Ljava/lang/Object;")
      (move-object v1 v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput-object v1 "LFoo;.sink:LUIface;")
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                           R"(
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo", classes);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_Object());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_InterfaceOriginalBoundsNothing) {
  // v2 holds an `LIface;`. The arm stores it as an `Object`, so its parameter
  // is `Object`, and copies it into v1; the code after the arm stores v1 as an
  // `LIface;`. The split returns `Object`, wider than the `LIface;` v1 holds at
  // the arm's continuation in the original method, but an interface type
  // constrains a register no more than `Object` does, so the region splits.
  ClassCreator iface_creator(DexType::make_type("LIface;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  const std::vector<DexClass*> classes{iface_creator.create()};
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.p0:LIface;")
      (move-result-pseudo-object v1)
      (sget-object "LFoo;.p1:LIface;")
      (move-result-pseudo-object v2)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :h)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sget-object "LFoo;.r0:LIface;")
      (move-result-pseudo-object v2)
      (:h)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(60, "") +
                           R"(
      (sput-object v2 "LFoo;.o:Ljava/lang/Object;")
      (move-object v1 v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput-object v1 "LFoo;.sink:LIface;")
      )" + mt::hotContinuation(3 * mt::kRealisticCodeUnits) +
                           R"(
      (return-void)
    ))";
  auto res =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo", classes);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::java_lang_Object());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

// =================================================================
// Object arguments declared at the type the host holds
// =================================================================

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveIn_PassThroughDeclaredAtTheHostsType) {
  // v1 holds an `LPSub;`. The region uses it only as an `Object` and rewrites
  // it on one arm, and the code after the region reads an `LPSub;` field from
  // it. A parameter declared at the `Object` its use in the region accepts
  // would make the split return `Object`, which that read refuses. Declared at
  // the `LPSub;` the host holds, it lets the split return `LPSub;`.
  auto* base = mt::defineInStoreClass("LPBase;");
  auto* sub = mt::defineInStoreClass("LPSub;", base->get_type());
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.s:LPSub;")
      (move-result-pseudo-object v1)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "") +
                           R"(
      (sput-object v1 "LFoo;.o:Ljava/lang/Object;")
      (if-eqz v0 :skip)
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (sget-object "LFoo;.t:LPSub;")
      (move-result-pseudo-object v1)
      (:skip)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (iget-object v1 "LPSub;.f:Ljava/lang/Object;")
      (move-result-pseudo-object v3)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()),
                             "LFoo", {base, sub});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  const auto* proto = res.region_splits.front()->get_proto();
  EXPECT_EQ(proto->get_rtype(), sub->get_type());
  const auto* args = proto->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), sub->get_type()), args->end())
      << show(res.region_splits.front());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

namespace {

// A region that returns nothing and stores v1 as an `LVBase;`. v1 holds an
// `LVSub;`, from one definition, or from two when `two_defs` is set.
std::string baseUseOfSubLiveInFixture(bool two_defs) {
  std::string second_def = two_defs ? R"(
      (if-eqz v0 :join)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sget-object "LFoo;.t:LVSub;")
      (move-result-pseudo-object v1)
      (:join)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0)))"
                                    : "";
  return R"(
    (
      (load-param v0)
      (sget-object "LFoo;.s:LVSub;")
      (move-result-pseudo-object v1)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0)))" +
         second_def + R"(
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" +
         mt::sputChain(20, "") + R"(
      (sput-object v1 "LFoo;.o:LVBase;")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      )" +
         mt::nonMergeableRejoin() + R"(
      (return-void)
    ))";
}

// The split's parameter types, as the region declares them for `code`.
std::vector<const DexType*> regionParameterTypes(const std::string& code) {
  auto* base = mt::defineInStoreClass("LVBase;");
  auto* sub = mt::defineInStoreClass("LVSub;", base->get_type());
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo",
                             {base, sub});
  if (res.region_splits.size() != 1) {
    ADD_FAILURE() << mt::describeSelection(res);
    return {};
  }
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  return {args->begin(), args->end()};
}

} // namespace

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveIn_VoidRegionDeclaresTheHostsType) {
  // One definition of v1 reaches the region, so the split takes it as the
  // `LVSub;` the host holds rather than the `LVBase;` its use accepts.
  EXPECT_EQ(regionParameterTypes(baseUseOfSubLiveInFixture(false)),
            (std::vector<const DexType*>{type::_int(),
                                         DexType::make_type("LVSub;")}));
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveIn_SeveralDefinitionsDeclareTheHostsType) {
  // Two definitions of v1 reach the region, and both are an `LVSub;`. The
  // split takes v1 as the `LVSub;` that holds them both.
  EXPECT_EQ(regionParameterTypes(baseUseOfSubLiveInFixture(true)),
            (std::vector<const DexType*>{type::_int(),
                                         DexType::make_type("LVSub;")}));
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveIn_DefinitionsOfTwoClassesDeclareTheirJoin) {
  // v1 holds an `LJSubA;` or an `LJSubB;`, which join to `LJBase;`. The
  // region stores v1 as an `Object`, so the split takes it as the `LJBase;`
  // that holds both.
  auto* base = mt::defineInStoreClass("LJBase;");
  auto* sub_a = mt::defineInStoreClass("LJSubA;", base->get_type());
  auto* sub_b = mt::defineInStoreClass("LJSubB;", base->get_type());
  const std::string code = R"(
    (
      (load-param v0)
      (sget-object "LFoo;.a:LJSubA;")
      (move-result-pseudo-object v1)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :join)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (sget-object "LFoo;.b:LJSubB;")
      (move-result-pseudo-object v1)
      (:join)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "") +
                           R"(
      (sput-object v1 "LFoo;.o:Ljava/lang/Object;")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      )" + mt::nonMergeableRejoin() +
                           R"(
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo",
                             {base, sub_a, sub_b});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_EQ(std::vector<const DexType*>(args->begin(), args->end()),
            (std::vector<const DexType*>{type::_int(), base->get_type()}));
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

// =================================================================
// Compatibility of the returned object with the uses after the region
//
// A `return-object` that verifies in the split does not make the host verify.
// The call block's `move-result-object` retypes the host register to exactly
// the declared return type. A return type BROADER than what a later use
// requires then fails verification in the HOST, and nothing casts it back.
// The check refuses a PROVABLE mismatch only.
//
// The fixtures below are built so the check is really exercised:
//   - the result is produced as the SAME type on the bypass path and inside
//     the region, so the host stays type-consistent at the continuation;
//   - `LBase`/`LSub` are REAL in-store classes, so the required base type is
//     conclusive for the negative and positive subtype checks;
//   - the unresolved case keeps the produced type internal and varies only the
//     required base type, testing how the check treats an unresolved required
//     type rather than an unresolved produced one.
// The generic AdmitsMoveObject case above is the control where the use
// requires only Object.
// =================================================================

namespace {

// hot-cold-hot whose result `v1` is produced by `sget-object` of
// `producer_field` on BOTH the bypass path and inside the cold region, and read
// in the continuation as the receiver of `demand_method`. The produced type,
// the required type and the invoke kind are the only things that vary between
// the tests that use it.
std::string demandGateFixture(std::string_view producer_field,
                              std::string_view demand_method,
                              std::string_view invoke = "invoke-virtual") {
  std::string produce = "  (sget-object \"" + std::string(producer_field) +
                        "\")\n  (move-result-pseudo-object v1)\n";
  return "(\n"
         "  (load-param v0)\n"
         "  (const v2 0)\n" +
         produce +
         "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
         "  (if-eqz v0 :rejoin)\n"
         "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
         mt::sputChain(20, "", "v2") + produce +
         "  (:rejoin)\n"
         "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
         "  (" +
         std::string(invoke) + " (v1) \"" + std::string(demand_method) +
         "\")\n"
         "  (return-void)\n)\n";
}

// `LSub` extends `LBase`, both real and both in the store.
struct BaseSubClasses {
  DexClass* base;
  DexClass* sub;
  std::vector<DexClass*> all() const { return {base, sub}; }
};
BaseSubClasses makeBaseSub() {
  auto* base = mt::defineInStoreClass("LBase;");
  auto* sub = mt::defineInStoreClass("LSub;", base->get_type());
  return {base, sub};
}

// `Object <- LA <- {LB, LC}`, all real and in the same store.
struct SiblingClasses {
  DexClass* a;
  DexClass* b;
  DexClass* c;
  std::vector<DexClass*> all() const { return {a, b, c}; }
};
SiblingClasses makeSiblingClasses() {
  auto* a = mt::defineInStoreClass("LA;");
  auto* b = mt::defineInStoreClass("LB;", a->get_type());
  auto* c = mt::defineInStoreClass("LC;", a->get_type());
  return {a, b, c};
}

// The cold arm writes `LB;` into v1. The hot bypass arm writes sibling `LC;`
// into the same register and immediately uses it as `LC;`; both arms then meet
// at a use that requires only their common base `LA;`.
std::string bypassWriterSeedFixture() {
  return R"(
    (
      (load-param v0)
      (const v2 0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :bypass)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
    )" + mt::sputChain(20, "", "v2") +
         R"(
      (sget-object "LFoo;.b:LB;")
      (move-result-pseudo-object v1)
      (goto :rejoin)
      (:bypass)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sget-object "LFoo;.c:LC;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v1) "LC;.m:()V")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (invoke-virtual (v1) "LA;.m:()V")
      (return-void)
    ))";
}

} // namespace

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_DropsWhenSupplyBroaderThanContinuationDemand) {
  // Produced `LBase;`, required `LSub;`: the call block would store an `LBase;`
  // into a register the continuation reads as `LSub;`, with no check-cast
  // between. `check_cast(LBase, LSub)` is false and the required `LSub`
  // resolves internally, so the mismatch is conclusive and the region must be
  // refused.
  auto classes = makeBaseSub();
  auto res = mt::runSplitter(
      "(I)V", demandGateFixture("LFoo;.b:LBase;", "LSub;.m:()V"),
      mt::withoutSuffixSplits(mt::regionTestConfig()), "LFoo", classes.all());
  EXPECT_EQ(res.region_splits.size(), 0u);
  // Naming the counter is what makes this a test of THIS check: a region can be
  // dropped for a dozen other reasons, and every one of them would satisfy the
  // assertion above on its own. Greater-than rather than equal-to because the
  // splitter re-scans across iterations and may reach the same verdict more
  // than once.
  EXPECT_GT(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
}

// The same mismatch, against a use that requires an EXTERNAL class: a framework
// class, like `java.lang.String` in an app. `LExt;` resolves and is a class,
// not an interface, so the verifier requires the value to be assignable to it.
// Every ancestor of the produced `LBase;` is known, so a false result from
// `check_cast(LBase, LExt)` is conclusive however little is known of `LExt;`.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_DropsWhenSupplyIsNoSubtypeOfAnExternalDemand) {
  auto classes = makeBaseSub();
  ClassCreator ext_creator(DexType::make_type("LExt;"));
  ext_creator.set_super(type::java_lang_Object());
  ext_creator.set_external();
  ext_creator.create();
  auto res = mt::runSplitter("(I)V",
                             demandGateFixture("LFoo;.b:LBase;", "LExt;.m:()V"),
                             mt::regionTestConfig(), "LFoo", classes.all());
  EXPECT_EQ(res.region_splits.size(), 0u);
  EXPECT_GT(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The continuation requires an INTERNAL interface, `LIface;`, which `LBase;`
// does not implement. The verifier accepts any reference where an interface is
// required, so the region splits.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_AdmitsAnInterfaceDemandTheSupplyDoesNotImplement) {
  auto classes = makeBaseSub();
  ClassCreator iface_creator(DexType::make_type("LIface;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* iface = iface_creator.create();
  auto all = classes.all();
  all.push_back(iface);
  auto res = mt::runSplitter(
      "(I)V",
      demandGateFixture("LFoo;.b:LBase;", "LIface;.m:()V", "invoke-interface"),
      mt::regionTestConfig(), "LFoo", all);
  EXPECT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
  for (auto* split : res.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(split), "");
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The two arms of a cold region leave an `LArrA;[]` or an `LArrB;[]` in v1,
// whose classes share only the interface `LArrI;`, and join inside the region,
// so the split returns v1 from one `return-object`. Redex's type join of the
// two is `LArrI;[]`, but ART merges them to `Object[]` there, which a declared
// `LArrI;[]` return type does not hold. A result is declared only at a type
// that every merge order reaches (`art::declare_result`), and Redex's join is
// not one, so the region is refused.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_RefusesAResultOfInterfaceArraysArtMergesWider) {
  // Joining the arrays needs the definitions of their classes, up to `Object`.
  ClassCreator object_creator(type::java_lang_Object());
  auto* object_cls = object_creator.create();
  ClassCreator i_creator(DexType::make_type("LArrI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_cls = i_creator.create();
  std::vector<DexClass*> classes{object_cls, i_cls};
  for (const auto* name : {"LArrA;", "LArrB;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_interface(i_cls->get_type());
    classes.push_back(creator.create());
  }
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (sget-object \"LFoo;.a0:[LArrA;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(30, "head") << "  (if-gtz v0 :b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(30, "a")
      << "  (invoke-static () \"LFoo;.as:()[LArrA;\")\n"
      << "  (move-result-object v1)\n"
      << "  (goto :join)\n"
      << "  (:b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(30, "b")
      << "  (invoke-static () \"LFoo;.bs:()[LArrB;\")\n"
      << "  (move-result-object v1)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(20, "join") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (sput-object v1 \"LFoo;.out:Ljava/lang/Object;\")\n"
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(),
                             mt::withoutSuffixSplits(mt::regionTestConfig()),
                             "LFoo", classes);
  EXPECT_GE(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  const auto* i_array = DexType::make_type("[LArrI;");
  for (auto* split : res.region_splits) {
    EXPECT_NE(split->get_proto()->get_rtype(), i_array)
        << mt::describeSelection(res);
    EXPECT_EQ(mt::typeCheckFailure(split), "");
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_BypassFlowJoinDoesNotWidenRegionSupply) {
  // The walk over the uses after the region starts from the cold producer only.
  // If it started from both definitions that reach the continuation, the bypass
  // `LC;` writer would add its earlier `LC;` receiver use and could wrongly
  // reject the cold region's `LB;` value.
  //
  // Flow inference still joins `LB;` and `LC;` to `LA;` at the continuation.
  // `LA;` is safe for the split's return but broader than the `LB;` the region
  // produces. Adopting it is unnecessary and can make a different continuation
  // fail verification. The region must stay admitted with the narrower `LB;`
  // return type.
  auto classes = makeSiblingClasses();
  auto res = mt::runSplitter("(I)V", bypassWriterSeedFixture(),
                             mt::regionTestConfig(), "LFoo", classes.all());
  ASSERT_EQ(res.region_splits.size(), 1u)
      << "the seed-isolation fixture admitted no region";
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            classes.b->get_type());
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_AdmitsWhenSupplyNarrowerThanContinuationDemand) {
  // The positive control: same shape, produced and required types swapped.
  // `LSub;` IS assignable to `LBase;`, so the host verifies and the region is
  // kept, which shows the check tells cases apart rather than refusing every
  // object result.
  auto classes = makeBaseSub();
  auto res = mt::runSplitter("(I)V",
                             demandGateFixture("LFoo;.s:LSub;", "LBase;.m:()V"),
                             mt::regionTestConfig(), "LFoo", classes.all());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            classes.sub->get_type());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
}

TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_GateInertWhenDemandTypeUnresolved) {
  // Deliberate policy: refuse only a conclusive mismatch. The produced type is
  // the real in-store class `LBase`, while the required `java.lang.Runnable` is
  // unresolved in this unit environment. Even though
  // `type::check_cast(LBase, Runnable)` is false, that false is inconclusive
  // because the required type is unresolved. The region is admitted and the
  // counter stays at zero.
  auto classes = makeBaseSub();
  auto res = mt::runSplitter("(I)V",
                             demandGateFixture("LFoo;.b:LBase;",
                                               "Ljava/lang/Runnable;.run:()V",
                                               "invoke-interface"),
                             mt::regionTestConfig(), "LFoo", classes.all());
  ASSERT_EQ(res.region_splits.size(), 1u)
      << "fixture admitted no region -- the assertions below would be vacuous";
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            classes.base->get_type());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
      0u);
}

namespace {

// A hot-cold-hot method whose result `v1` the host's bypass path and the cold
// region write the same way, `write`, and that the continuation reads by `use`
// after the two paths join. `params` are the method's parameter loads, `sig`
// its descriptor.
std::string joinedResultFixture(std::string_view sig,
                                std::string_view params,
                                std::string_view write,
                                std::string_view use) {
  const std::string sb =
      "  (.src_block \"LFoo;.bar:" + std::string(sig) + "\" ";
  return "(\n" + std::string(params) + "  (const v2 0)\n" + std::string(write) +
         sb + "0 (1.0 1.0))\n" + "  (if-eqz v0 :rejoin)\n" + sb +
         "1 (0.0 0.0))\n" + mt::sputChain(20, "", "v2") + std::string(write) +
         "  (:rejoin)\n" + sb + "2 (1.0 1.0))\n" + "  " + std::string(use) +
         "\n" + "  (return-void)\n)\n";
}

// The argument and field uses of a value as a `<type>;`.
std::vector<std::pair<std::string, std::string>> argumentAndFieldUses(
    std::string_view type) {
  const std::string t(type);
  return {{"argument", "(invoke-static (v1) \"LFoo;.take:(" + t + ";)V\")"},
          {"field", "(sput-object v1 \"LFoo;.f:" + t + ";\")"}};
}

// Checks one direction of a joined result fixture: a value narrower than the
// use's demand splits and leaves host and split type-correct; a broader one is
// refused as a demand the result does not meet.
void expectJoinedResultChecked(const mt::SplitResult& res,
                               bool narrower,
                               std::string_view name) {
  if (narrower) {
    ASSERT_EQ(res.region_splits.size(), 1u)
        << name << mt::describeSelection(res);
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "") << name;
    EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "") << name;
  } else {
    EXPECT_EQ(res.region_splits.size(), 0u)
        << name << mt::describeSelection(res);
    EXPECT_GT(
        res.stats
            .region_fates[msi::CandidateFate::Evaluation_LiveOutDemandUnmet],
        0u)
        << name << mt::describeSelection(res);
  }
}

} // namespace

// The region and the host's bypass path read the result from a field, and the
// two paths join before the result is passed as an argument or stored into a
// field. Read as an `LSub;` for a use that takes an `LBase;`, the result
// splits; read as an `LBase;` for a use that takes an `LSub;`, the host would
// pass the split's `LBase;` there, so the region is refused.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_ProducedResultJoinedBeforeAnArgumentOrFieldUse) {
  auto classes = makeBaseSub();
  for (bool narrower : {true, false}) {
    const std::string produced = narrower ? "LSub" : "LBase";
    const std::string demanded = narrower ? "LBase" : "LSub";
    for (const auto& [use_name, use] : argumentAndFieldUses(demanded)) {
      const std::string write = "  (sget-object \"LFoo;.p:" + produced +
                                ";\")\n  (move-result-pseudo-object v1)\n";
      auto res = mt::runSplitter(
          "(I)V",
          joinedResultFixture("(I)V", "  (load-param v0)\n", write, use),
          mt::withoutSuffixSplits(mt::regionTestConfig()), "LFoo",
          classes.all());
      expectJoinedResultChecked(res, narrower, produced + " " + use_name);
    }
  }
}

// The region and the host's bypass path copy the object parameter `v3` into
// the result, and the two paths join before the result is passed as an
// argument or stored into a field. A parameter that is an `LSub;`, for a use
// that takes an `LBase;`, splits; one that is an `LBase;`, for a use that takes
// an `LSub;`, would make the host pass the split's `LBase;` there, so the
// region is refused.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_ParameterCopyResultJoinedBeforeAnArgumentOrFieldUse) {
  auto classes = makeBaseSub();
  for (bool narrower : {true, false}) {
    const std::string param = narrower ? "LSub" : "LBase";
    const std::string demanded = narrower ? "LBase" : "LSub";
    const std::string sig = "(I" + param + ";)V";
    for (const auto& [use_name, use] : argumentAndFieldUses(demanded)) {
      auto res = mt::runSplitter(
          sig,
          joinedResultFixture(sig,
                              "  (load-param v0)\n  (load-param-object v3)\n",
                              "  (move-object v1 v3)\n", use),
          mt::withoutSuffixSplits(mt::regionTestConfig()), "LFoo",
          classes.all());
      expectJoinedResultChecked(res, narrower, param + " " + use_name);
    }
  }
}

// The cases of a switch group are typed together, as the arms of one branched
// region are: the split returns from each case. Here one case leaves a `String`
// and the other an `Integer` in v1. Redex's type join gives up on two classes
// that share several interfaces, so the switch group is refused as untypable,
// as a region with those two arms would be. Each case splits on its own.
TEST_F(MethodSplitterRegionObjectLiveOutTest,
       ObjectLiveOut_FanCasesAreTypedTogether) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "hot") << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (const v1 0)\n"
      << "  (goto :rejoin)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(20, "fan0") << "  (const-string \"x\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (goto :rejoin)\n"
      << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(20, "fan1")
      << "  (sget-object \"LFoo;.o:Ljava/lang/Integer;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (sput-object v1 \"LFoo;.p:Ljava/lang/Object;\")\n"
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 2u) << mt::describeSelection(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}
