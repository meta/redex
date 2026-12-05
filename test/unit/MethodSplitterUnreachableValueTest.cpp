/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Values that `unreachable` defines. Redex marks the code after a call that
// never returns with `unreachable v`, whose value only a `throw` may use
// (moves may copy it), so that `UnreachableLoweringPass` can replace it with a
// call that creates and throws an exception. Blocks that throw the same
// register share one `throw`, so such a value meets real values where the paths
// join:
//
//   B1: invoke-static Foo.fail()V; unreachable v1   -> B3
//   B2: invoke-static Foo.make(); move-result-object v1 -> B3
//   B3: throw v1
//
// No split may pass or return such a value: the `return`, the `aput` into a
// result array or the call's argument would be a use other than `throw`.

#include <gtest/gtest.h>

#include <sstream>

#include "ControlFlow.h"
#include "DexClass.h"
#include "IRCode.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"
#include "UnreachableDefUseChains.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterUnreachableValueTest : public RedexTest {};

namespace {

// Empty when every use of a value an `unreachable` in `m` defines is a `throw`
// or a move, the rule `UnreachableLoweringPass` asserts; otherwise the first
// other use.
std::string unreachableUseProblem(DexMethod* m) {
  auto& cfg = m->get_code()->cfg();
  auto chains = unreachable::get_def_use_chains(cfg);
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    if (!opcode::is_unreachable(mie.insn->opcode())) {
      continue;
    }
    for (const auto& use : UnorderedIterable(chains[mie.insn])) {
      if (!opcode::is_throw(use.insn->opcode()) &&
          !opcode::is_move_object(use.insn->opcode())) {
        return show(use.insn) + " uses " + show(mie.insn) + " in " + show(m) +
               "\n";
      }
    }
  }
  return "";
}

std::string unreachableUseProblems(const mt::SplitResult& res) {
  std::string problems = unreachableUseProblem(res.main_method);
  for (const auto& splits : {res.region_splits, res.suffix_splits}) {
    for (auto* split : splits) {
      problems += unreachableUseProblem(split);
    }
  }
  return problems;
}

} // namespace

// A cold region ends at a shared `throw` that the host keeps, and returns the
// exception it throws. On one path a call that never returns comes first, so
// the register holds the value of its `unreachable` there. The control
// constructs the exception on that path too, and the same region splits.
TEST_F(MethodSplitterUnreachableValueTest, RegionDoesNotReturnIt) {
  auto* failure =
      mt::defineInStoreClass("LFooFailure;", type::java_lang_Throwable());
  for (bool unreachable_path : {true, false}) {
    SCOPED_TRACE(unreachable_path ? "unreachable on one path" : "control");
    std::ostringstream oss;
    oss << "(\n"
        << "  (load-param v0)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
        << "  (if-eqz v0 :cold)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
        << "  " << mt::nonMergeableRejoin() << "\n"
        << "  (return-void)\n"
        << "  (:cold)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "body")
        << "  (if-nez v0 :make)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "fail")
        << (unreachable_path ? "  (invoke-static () \"LFoo;.fail:()V\")\n"
                               "  (unreachable v1)\n"
                             : "  (invoke-static () "
                               "\"LFoo;.make:()LFooFailure;\")\n"
                               "  (move-result-object v1)\n")
        << "  (goto :throw)\n"
        << "  (:make)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
        << "  (invoke-static () "
           "\"LFoo;.make:()LFooFailure;\")\n"
        << "  (move-result-object v1)\n"
        << "  (:throw)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
        << "  (throw v1)\n"
        << ")\n";
    auto res = mt::runSplitter("(I)V", oss.str(),
                               mt::withoutSuffixSplits(mt::regionTestConfig()),
                               "LFoo", {failure});
    EXPECT_EQ(unreachableUseProblems(res), "")
        << mt::describeSeeds(res) << mt::describeSelection(res);
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
    if (unreachable_path) {
      EXPECT_EQ(
          res.stats
              .region_fates[msi::CandidateFate::Evaluation_LiveOutUnreachable],
          1u)
          << mt::describeSeeds(res) << mt::describeSelection(res);
      EXPECT_TRUE(res.region_splits.empty());
    } else {
      ASSERT_EQ(res.region_splits.size(), 1u)
          << mt::describeSeeds(res) << mt::describeSelection(res);
      EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
                failure->get_type());
    }
  }
}

// A cold tail starts at a shared `throw` block that is reached from a hot
// call that never returns, and from a hot path that constructs the
// exception. A split of the tail alone would take the thrown register as an
// argument, which is the `unreachable` value on one path, so it is refused. A
// split that starts higher up and holds the `unreachable` too may still take
// the tail.
TEST_F(MethodSplitterUnreachableValueTest, SplitDoesNotTakeItAsAnArgument) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (if-eqz v0 :ret)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << "  (if-nez v0 :make)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (invoke-static () \"LFoo;.fail:()V\")\n"
      << "  (unreachable v1)\n"
      << "  (goto :tail)\n"
      << "  (:make)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  (invoke-static () "
         "\"LFoo;.make:()LFooFailure;\")\n"
      << "  (move-result-object v1)\n"
      << "  (:tail)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail") << "  (throw v1)\n"
      << "  (:ret)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(unreachableUseProblems(res), "") << mt::describeSeeds(res);
  EXPECT_GE(
      res.stats.suffix_fates[msi::CandidateFate::Evaluation_LiveInUnreachable],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}
