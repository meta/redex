/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Which blocks belong to a region when the region takes only part of a node of
// the reduced CFG (which collapses each loop into one node).
//
// Under `region_hot_loop_interior` a region can take only some of its node's
// blocks: a cold branch inside a hot loop, or the clean part of a cold loop
// that holds a block no region may take. Every question about such a region has
// to be answered over the region's own cfg blocks: which uses count as inside
// the region when its parameters and return are typed, which host registers the
// call block must not clash with, which blocks selection reserves, and what
// growth takes in. The node is the whole loop, and answering over it treats
// host code that stays behind as if it moved.
//
// Every case runs with the flag on and type-checks the host after splitting as
// well as each split: a wrong parameter type shows up only in the host, at the
// call block's invoke.

#include <gtest/gtest.h>

#include <algorithm>
#include <functional>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "IRTypeChecker.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionHotLoopMembershipTest : public RedexTest {};

namespace {

// Returns `cfg` with the hot suffix floor raised, for the same reason as in
// `ColdBodyInsideHotLoopIsSplit`: a loop is a tail, and the whole loop as a
// `$hot` suffix would otherwise outrank the region for the cold code. The
// suffix net-saving checks lower a suffix's floors to
// `min_suffix_sub_floor_split_size`, so that is raised too. By default `cfg`
// has every option on, including per-block hotness inside reduced nodes and
// cyclic nodes.
msi::Config hotLoopConfig(msi::Config cfg = mt::regionTestConfig()) {
  cfg.min_hot_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  return cfg;
}

void expectHostAndSplitsTypeCheck(const mt::SplitResult& res) {
  auto host = mt::typeCheckFailure(res.main_method);
  EXPECT_EQ(host, "") << "the host no longer type-checks after splitting:\n"
                      << show(res.main_method->get_code()->cfg());
  for (auto* m : res.region_splits) {
    auto split = mt::typeCheckFailure(m);
    EXPECT_EQ(split, "") << "split " << show(m) << " does not type-check";
  }
}

// Whether any instruction reachable in `m` has opcode `op`. Reachability for
// the same reason as `countFieldRefs`.
bool reachesOpcode(DexMethod* m, IROpcode op) {
  m->get_code()->cfg().simplify();
  for (const auto& mie : InstructionIterable(m->get_code()->cfg())) {
    if (mie.insn->opcode() == op) {
      return true;
    }
  }
  return false;
}

// Run as `runSplitter`'s `before_split` hook: the fixture itself must
// type-check, or a host failure afterwards says nothing about the split. It
// does not use `typeCheckFailure`, which simplifies the cfg first and so would
// change the fixture under test. It applies the same constructor rule.
void expectFixtureTypeChecks(DexMethod* m) {
  IRTypeChecker checker(m);
  checker.relaxed_init_check();
  checker.run();
  EXPECT_TRUE(checker.good())
      << "the fixture does not type-check before splitting: " << checker.what();
}

// `runSplitter` with the fixture type-checked before splitting.
mt::SplitResult run(std::string_view sig,
                    std::string_view code,
                    const msi::Config& cfg,
                    const std::vector<DexClass*>& extra_classes = {}) {
  return mt::runSplitter(sig, code, cfg, "LFoo", extra_classes,
                         expectFixtureTypeChecks);
}

bool reachesSwitch(DexMethod* m) { return reachesOpcode(m, OPCODE_SWITCH); }

// A hot loop with one cold arm, used by `LiveInIsTypedFromRegionUsesOnly`. `v0`
// arrives as an `LSub;`. Inside the loop, host arm A uses it as an `LSub;`,
// host arm W overwrites it with an `LBase;`, and both arms meet before the cold
// arm, which only passes `v0` to an `Object` parameter. The latch restores an
// `LSub;` before the next iteration, so the original method verifies.
std::string liveInTwinCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param-object v0)\n"
      << "  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v2 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v2") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v1 :w)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (invoke-static (v0) \"LFoo;.takeSub:(LSubLiveIn;)V\")\n"
      << "  (goto :j)\n"
      << "  (:w)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  (invoke-static () \"LFoo;.makeBase:()LBaseLiveIn;\")\n"
      << "  (move-result-object v0)\n"
      << "  (:j)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hj", "v2") << "  (if-nez v1 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (invoke-static (v0) \"LFoo;.takeObj:(Ljava/lang/Object;)V\")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldarm", "v2")
      << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (invoke-static () \"LFoo;.makeSub:()LSubLiveIn;\")\n"
      << "  (move-result-object v0)\n"
      << mt::sizedChain(40, "hl", "v2") << "  (if-nez v1 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v2 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

// The shape of `RegisterClassScanSeesHostCodeInsideTheLoop`: a cold arm defines
// the int `v1`, and the continuation reads it as an int. The path that skips
// the arm brings a `const v1 0`, which another path, still inside the loop,
// stores as an object. With `in_loop` the code sits inside a hot loop; without
// it the same code is straight-line.
std::string intLiveOutSharingAZeroWithAnObjectUseCfg(bool in_loop) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3")
      << (in_loop ? "  (:loop)\n" : "") << "  (.src_block \"LFoo;.bar:(I)V\" 1 "
      << mt::kHotWeights << ")\n"
      << "  (const v1 0)\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-gtz v0 :object)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldarm", "v3")
      << "  (const v1 7)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.useInt:I\")\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3")
      << (in_loop ? "  (if-nez v0 :loop)\n" : "")
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << "  (:object)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput-object v1 \"LFoo;.useObj:Ljava/lang/Object;\")\n"
      << "  (goto :latch)\n"
      << ")\n";
  return oss.str();
}

// A cold loop {header, body ...} entered from hot code. The header is a clean
// cold block whose `if-eqz` leaves to an early constant return; `body` is
// spliced in as the rest of the loop, which ends in a back edge to the header
// and otherwise falls out to a hot block. Two exits, no result.
std::string coldLoopWithBadBodyCfg(std::string_view body) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v2 1)\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:ch)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colhead", "v3")
      << "  (if-eqz v0 :early)\n"
      << body << "  (if-nez v2 :ch)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return v3)\n"
      << "  (:early)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 8 " << mt::kColdWeights << ")\n"
      << "  (const v5 5)\n"
      << "  (return v5)\n"
      << ")\n";
  return oss.str();
}

} // namespace

// A parameter must be typed from the uses that MOVE into the split, not from
// host uses that share the loop with the region.
//
// If membership were decided per node, the region would be the whole loop, so
// host arm A's `LSub;` use would count as a use in the region and the parameter
// would be declared `LSub;`. Host arm W's `LBase;` def, which really gives the
// argument `v0` its value, is in the same node too, so it would be dropped from
// the incoming definitions as if the region produced it for itself. The call
// block would then pass an `LBase;` to an `LSub;` parameter and the host would
// fail the type check. The region itself needs only `Object`, and the host
// holds the `LBase;` that the `LSub;` and the `LBase;` join to.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       LiveInIsTypedFromRegionUsesOnly) {
  auto* base = mt::defineInStoreClass("LBaseLiveIn;");
  auto* sub = mt::defineInStoreClass("LSubLiveIn;", base->get_type());
  auto res =
      run("(LSubLiveIn;I)V", liveInTwinCfg(), hotLoopConfig(), {base, sub});

  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  expectHostAndSplitsTypeCheck(res);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  bool has_base_param = false;
  for (const auto* t : *args) {
    EXPECT_NE(t, sub->get_type())
        << "the live-in was narrowed to the subtype a host use demands";
    has_base_param |= t == base->get_type();
  }
  EXPECT_TRUE(has_base_param)
      << "the host holds an LBaseLiveIn; at the region entry: "
      << show(res.region_splits.front());
}

// The register-class scan must see host code inside the loop.
//
// The call block stores the region's int result into `v1`. On the path that
// skips the region, a `const v1 0` reaches the same int use in the
// continuation, and another path stores that zero as an object. So the object
// use is in the live range of the call block's `move-result`, and the
// straight-line control is refused for exactly that. Inside a loop, per-node
// membership would count the loop's host blocks as part of the region and skip
// the zero and its object use, so the same shape would be admitted. Only
// regalloc would see that conflict; IRTypeChecker cannot.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       RegisterClassScanSeesHostCodeInsideTheLoop) {
  auto control =
      run("(I)V", intLiveOutSharingAZeroWithAnObjectUseCfg(/* in_loop */ false),
          hotLoopConfig());
  EXPECT_EQ(control.region_splits.size(), 0u)
      << "the straight-line control must refuse the int/object register clash"
      << mt::describeSeeds(control) << mt::describeSelection(control);

  auto res =
      run("(I)V", intLiveOutSharingAZeroWithAnObjectUseCfg(/* in_loop */ true),
          hotLoopConfig());
  auto arm = mt::dispositionOfSeedWith(res, "coldarm");
  ASSERT_TRUE(arm.has_value()) << mt::describeSeeds(res);
  EXPECT_TRUE(arm->admitted())
      << "discovery must still produce the candidate, so the refusal below is "
         "the register-class scan's"
      << mt::describeSeeds(res);
  EXPECT_EQ(res.region_splits.size(), 0u)
      << "inside the loop the int live-out was admitted although its live "
         "range holds an object use in host code"
      << mt::describeSelection(res);
  expectHostAndSplitsTypeCheck(res);
}

// Two separate cold branches in one hot loop are two splits.
//
// Both regions sit in the same reduced node. If selection reserved whole nodes,
// the first region would reserve the whole loop, and the second, although
// disjoint from it, would be dropped as displaced.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       TwoHammocksInOneHotLoopAreBothSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :j1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v3") << "  (:j1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hm", "v3") << "  (if-nez v0 :j2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v3") << "  (:j2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());

  EXPECT_EQ(res.region_splits.size(), 2u)
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, {"colda", "coldb", "hh", "hm", "hl"});
  const size_t a = mt::countFieldRefsIn(res, "colda", mt::Where::RegionSplits);
  const size_t b = mt::countFieldRefsIn(res, "coldb", mt::Where::RegionSplits);
  const size_t hot = mt::countFieldRefsIn(res, "hh", mt::Where::RegionSplits) +
                     mt::countFieldRefsIn(res, "hm", mt::Where::RegionSplits) +
                     mt::countFieldRefsIn(res, "hl", mt::Where::RegionSplits);
  EXPECT_GT(a, 0u) << "the first hammock is not in any split";
  EXPECT_GT(b, 0u) << "the second hammock is not in any split";
  EXPECT_EQ(hot, 0u) << "hot loop code went into a split";
  expectHostAndSplitsTypeCheck(res);
}

// Two cold cases of one switch inside a hot loop form one switch group, whose
// split dispatches on a copy of the switch, as they would outside a loop. The
// call block takes over only the switch's edges into the two cases, and what
// the host keeps is walked block by block, so the hot loop around the cases
// stays in the host and the cases leave it.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdSwitchCasesInsideHotLoopShareOneSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hd", "v3") << "  (goto :join)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v3")
      << "  (goto :join)\n"
      << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v3")
      << "  (goto :join)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = hotLoopConfig();
  ASSERT_TRUE(cfg.region_aggregation);
  auto res = run("(I)V", oss.str(), cfg);

  EXPECT_FALSE(mt::fanEvaluations(res).empty()) << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res)
      << mt::describePlacement(res, {"colda", "coldb", "hh", "hd", "hl"});
  auto* split = res.region_splits.front();
  EXPECT_GT(mt::countFieldRefs(split, "colda"), 0u) << show(split);
  EXPECT_GT(mt::countFieldRefs(split, "coldb"), 0u) << show(split);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "colda"), 0u)
      << show(res.main_method->get_code()->cfg());
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "coldb"), 0u)
      << show(res.main_method->get_code()->cfg());
  EXPECT_EQ(mt::countFieldRefsIn(res, "hh", mt::Where::RegionSplits) +
                mt::countFieldRefsIn(res, "hd", mt::Where::RegionSplits) +
                mt::countFieldRefsIn(res, "hl", mt::Where::RegionSplits),
            0u)
      << "hot loop code went into a split";
  expectHostAndSplitsTypeCheck(res);
}

// A cold arm inside a hot loop whose farthest end has a result also gives the
// nearer region that returns none.
//
// The cold arm's own blocks meet at `j`, which defines `v1`, and the hot latch
// reads `v1`. Ending at the latch returns `v1`; ending at `j` returns nothing.
// The arm's blocks count one by one, so stepping to the nearer end walks the
// post-dominators block by block. Stepping over the whole loop instead would
// land past the latch, and no nearer region would exist.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdArmInsideHotLoopAlsoCompetesWithTheNearerEndReturningNothing) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v3")
      << "  (if-nez v3 :c)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(10, "coldb", "v3") << "  (goto :j)\n"
      << "  (:c)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(10, "coldc", "v3") << "  (:j)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (sget \"LFoo;.g:I\")\n"
      << "  (move-result-pseudo v1)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.useInt:I\")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());

  std::vector<size_t> region_blocks;
  for (const auto& e : mt::evaluationsOf(res, msi::SplitKind::Region)) {
    if (e.iteration == 0) {
      region_blocks.push_back(e.region_blocks);
    }
  }
  ASSERT_EQ(region_blocks.size(), 2u)
      << "the arm must give the region ending at the latch and the nearer one "
         "ending at `j`"
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(std::max(region_blocks[0], region_blocks[1]),
            std::min(region_blocks[0], region_blocks[1]) + 1)
      << "the nearer region must leave out only `j`";
  expectHostAndSplitsTypeCheck(res);
}

// The method-entry exclusion is a property of the entry block. A static method
// that starts straight into its loop puts the entry block in the loop's node,
// and asking "is this the entry node" would refuse every cold arm of that loop.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdArmOfALoopThatContainsTheMethodEntryIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 0 " << mt::kHotWeights << ")\n"
      << "  (sget \"LFoo;.g:I\")\n"
      << "  (move-result-pseudo v3)\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v3 :latch)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v3") << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v3 :loop)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 3 " << mt::kHotWeights << ")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = run("()V", oss.str(), hotLoopConfig());

  EXPECT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  const size_t cold =
      mt::countFieldRefsIn(res, "colda", mt::Where::RegionSplits);
  const size_t hot = mt::countFieldRefsIn(res, "hh", mt::Where::RegionSplits) +
                     mt::countFieldRefsIn(res, "hl", mt::Where::RegionSplits);
  EXPECT_GT(cold, 0u) << "the cold arm is not in any split";
  EXPECT_EQ(hot, 0u) << "hot loop code went into a split";
  expectHostAndSplitsTypeCheck(res);
}

// Growth must not take a block no region may take from a node it does not take
// whole.
//
// The cold loop's body holds a `synchronized` block, which no region takes, so
// the loop is not taken whole and each of its blocks can be a head of its own.
// If growth from the header took in the whole loop, the refused block would
// join the region without its own check, and the shrink after growth would not
// drop it either, because no block outside the region enters it. The header
// alone is a clean region with two exits: the early return and the body.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       RefusedBlockInTheLoopBodyStaysInTheHost) {
  std::ostringstream body;
  body << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
       << "  (const v4 0)\n"
       << "  (monitor-enter v4)\n"
       << "  (monitor-exit v4)\n"
       << mt::sizedChain(40, "colbody", "v3");
  auto cfg = hotLoopConfig();
  auto res = run("(I)I", coldLoopWithBadBodyCfg(body.str()), cfg);

  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_GT(mt::countFieldRefs(split, "colhead"), 0u);
  EXPECT_EQ(mt::countFieldRefs(split, "colbody"), 0u)
      << "the loop body went into the split with the header";
  EXPECT_FALSE(reachesOpcode(split, OPCODE_MONITOR_ENTER));
  expectHostAndSplitsTypeCheck(res);
}

// A switch in the cold loop's body. Unlike the refused block above, a
// block that ends in a switch may join a region, so the region takes the cold
// loop whole, switch included.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       SwitchInTheLoopBodyGoesWithTheLoop) {
  std::ostringstream body;
  body << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
       << mt::sputChain(4, "swpre", "v3") << "  (switch v0 (:k1 :k2))\n"
       << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kColdWeights << ")\n"
       << mt::sputChain(4, "swdef", "v3") << "  (goto :latch)\n"
       << "  (:k1 1)\n"
       << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kColdWeights << ")\n"
       << mt::sputChain(4, "swka", "v3") << "  (goto :latch)\n"
       << "  (:k2 2)\n"
       << "  (.src_block \"LFoo;.bar:(I)I\" 5 " << mt::kColdWeights << ")\n"
       << mt::sputChain(4, "swkb", "v3") << "  (goto :latch)\n"
       << "  (:latch)\n"
       << "  (.src_block \"LFoo;.bar:(I)I\" 6 " << mt::kColdWeights << ")\n"
       << mt::sputChain(4, "swl", "v3");
  auto cfg = hotLoopConfig();
  auto res = run("(I)I", coldLoopWithBadBodyCfg(body.str()), cfg);

  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_TRUE(reachesSwitch(split));
  for (const auto* marker :
       {"colhead", "swpre", "swdef", "swka", "swkb", "swl"}) {
    SCOPED_TRACE(marker);
    EXPECT_GT(mt::countFieldRefs(split, marker), 0u);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u);
  }
  expectHostAndSplitsTypeCheck(res);
}

// A cold region with several exits inside a hot loop is found.
//
// Taking the whole node of its head, which is the hot loop, would make the
// loop's own exit the region's exit and hide the two real exits.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       MultiExitHammockInsideHotLoopIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << "  (const v5 1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "mxarm", "v3")
      << "  (if-eqz v5 :exb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hxa", "v3") << "  (goto :latch)\n"
      << "  (:exb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hxb", "v3") << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = hotLoopConfig();
  auto res = run("(I)V", oss.str(), cfg);

  auto arm = mt::dispositionOfSeedWith(res, "mxarm");
  ASSERT_TRUE(arm.has_value()) << mt::describeSeeds(res);
  EXPECT_TRUE(arm->admitted()) << mt::describeSeeds(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_GT(mt::countFieldRefs(split, "mxarm"), 0u);
  EXPECT_EQ(
      mt::countFieldRefs(split, "hxa") + mt::countFieldRefs(split, "hxb") +
          mt::countFieldRefs(split, "hl") + mt::countFieldRefs(split, "hh"),
      0u)
      << "hot loop code went into the split";
  expectHostAndSplitsTypeCheck(res);
}

// A `synchronized` statement on the hot path of a loop does not keep a cold arm
// of the same loop in the host. Whether a block holds a monitor, or is entered
// with one held, is a question about that block. Asked of the node instead, it
// would refuse every block of the loop, because the loop as a whole holds a
// monitor op.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdArmBesideASynchronizedStatementIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (load-param-object v1)\n"
      << "  (.src_block \"LFoo;.bar:(ILjava/lang/Object;)V\" 0 "
      << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(ILjava/lang/Object;)V\" 1 "
      << mt::kHotWeights << ")\n"
      << "  (monitor-enter v1)\n"
      << mt::sizedChain(40, "hh", "v3") << "  (monitor-exit v1)\n"
      << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(ILjava/lang/Object;)V\" 2 "
      << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v3") << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(ILjava/lang/Object;)V\" 3 "
      << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(ILjava/lang/Object;)V\" 4 "
      << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = run("(ILjava/lang/Object;)V", oss.str(), hotLoopConfig());
  auto arm = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(arm.has_value()) << mt::describeSeeds(res);
  EXPECT_TRUE(arm->admitted()) << mt::describeSeeds(res);
  EXPECT_GT(mt::countFieldRefsIn(res, "colda", mt::Where::RegionSplits), 0u)
      << mt::describeSelection(res)
      << mt::describePlacement(res, {"colda", "hh", "hl"});
  expectHostAndSplitsTypeCheck(res);
}

// A cold diamond inside a hot loop, followed by more cold code before the
// latch. The cold block after the diamond counts on its own, as the diamond's
// blocks do, so the search for the farthest end steps over it as it would over
// straight-line code, and it joins the split.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdCodeAfterADiamondInsideAHotLoopJoinsTheSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "cone", "v3")
      << "  (if-nez v3 :cthree)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "ctwo", "v3")
      << "  (goto :cfour)\n"
      << "  (:cthree)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "cthree", "v3")
      << "  (goto :cfour)\n"
      << "  (:cfour)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "cfour", "v3")
      << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());
  const std::vector<std::string> markers{"cone",  "ctwo", "cthree",
                                         "cfour", "hh",   "hl"};
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSelection(res) << mt::describePlacement(res, markers);
  auto* split = res.region_splits.front();
  for (const auto* cold : {"cone", "ctwo", "cthree", "cfour"}) {
    EXPECT_GT(mt::countFieldRefs(split, cold), 0u)
        << cold << " stayed in the host" << mt::describePlacement(res, markers);
  }
  EXPECT_EQ(mt::countFieldRefs(split, "hh") + mt::countFieldRefs(split, "hl"),
            0u)
      << "hot loop code went into the split";
  expectHostAndSplitsTypeCheck(res);
}

// A cold inner loop inside a hot loop, left at two exits, with `region_cyclic`
// off. Each of the inner loop's two blocks counts on its own inside the hot
// loop's node, so growth takes both, the grown region holds a cycle, and the
// selection of regions with several exits refuses it. No single-exit cut fits
// either: each one leaves to a hot exit before its continuation.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       MultiExitRegionHoldingACycleIsRefusedWhileCyclicIsOff) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :latch)\n"
      << "  (:inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innerone", "v3")
      << "  (if-eqz v3 :exa)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "innertwo", "v3")
      << "  (if-nez v0 :inner)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hxb", "v3") << "  (goto :latch)\n"
      << "  (:exa)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hxa", "v3") << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = hotLoopConfig(mt::without({"region_cyclic"}));
  auto res = run("(I)V", oss.str(), cfg);
  EXPECT_EQ(mt::countFieldRefsIn(res, "innerone", mt::Where::RegionSplits) +
                mt::countFieldRefsIn(res, "innertwo", mt::Where::RegionSplits),
            0u)
      << "a region holding a cycle was split while `region_cyclic` is off"
      << mt::describeSeeds(res);
  auto seed = mt::dispositionOfSeedWith(res, "innerone");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_LeavesBeforeRejoin)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.stats.region_multi_exit_refused_cycle, 1u)
      << "the multi-exit candidate was not refused for its cycle";
  expectHostAndSplitsTypeCheck(res);
}

// A class initializer whose hot loop puts a final field in a hot block: the
// put is a fact about its block, so a cold arm of the same loop still splits.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdArmBesideAFinalFieldPutIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (sget \"LFoo;.n:I\")\n"
      << "  (move-result-pseudo v0)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v3 0)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf", "v3") << "  (:loop)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 1 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFinal;.ff:I\")\n"
      << mt::sizedChain(40, "hh", "v3") << "  (if-eqz v0 :latch)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldarm", "v3")
      << "  (goto :latch)\n"
      << "  (:latch)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hl", "v3") << "  (if-nez v0 :loop)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v3 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitterOnClassInitializer(oss.str(), hotLoopConfig());
  EXPECT_GT(mt::countFieldRefsIn(res, "coldarm", mt::Where::RegionSplits), 0u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(mt::countFieldRefsIn(res, "hh", mt::Where::RegionSplits), 0u);
  expectHostAndSplitsTypeCheck(res);
}

// A method that opens with a loop whose head is cold and whose latch is hot.
// The hot latch feeds the loop head, so it could be a region's head; but it is
// also the method entry, which is never moved.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ColdMethodEntryInAHotLoopIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 0 " << mt::kColdWeights << ")\n"
      << "  (const v1 0)\n"
      << mt::sizedChain(40, "entry", "v1")
      << "  (invoke-static () \"LFoo;.cond:()Z\")\n"
      << "  (move-result v0)\n"
      << "  (if-eqz v0 :out)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "latch", "v1") << "  (goto :loop)\n"
      << "  (:out)\n"
      << "  (.src_block \"LFoo;.bar:()V\" 2 " << mt::kHotWeights << ")\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("()V", oss.str(), mt::regionTestConfig());
  const auto seed = mt::dispositionOfSeedWith(res, "entry");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_MethodEntry)
      << mt::describeSeeds(res);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_MethodEntry],
            1u)
      << mt::describeSeeds(res);
}

// A cold diamond `e -> {m, n} -> i` inside a hot loop headed by `w`, with a
// cold block `p` (`i -> p -> m`) that re-enters `m` from past the join. `p`
// writes seven values live at `w`, so the farthest cut, at `w`, has too many
// results, and the end moves back to the join `i`. The cut `{e, m, n}` is then
// entered a second time at `m`, through `p`, a block reached only through its
// continuation `i`.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       CutReenteredThroughItsRejoinIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v1 0)\n";
  for (int r = 2; r <= 8; ++r) {
    oss << "  (const v" << r << " 0)\n";
  }
  oss << mt::sizedChain(mt::kOversizeCodeUnits, "hotpre", "v1") << "  (:w)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(20, "hotw", "v1") << "  (if-eqz v0 :out)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "e", "v1") << "  (if-nez v1 :n)\n"
      << "  (:m)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "m", "v1") << "  (goto :i)\n"
      << "  (:n)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "nn", "v1") << "  (:i)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(40, "ii", "v1") << "  (if-nez v1 :w)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kColdWeights << ")\n";
  for (int r = 2; r <= 8; ++r) {
    oss << "  (const v" << r << " " << r << ")\n";
  }
  oss << mt::sizedChain(40, "p", "v1") << "  (goto :m)\n"
      << "  (:out)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n";
  for (int r = 2; r <= 8; ++r) {
    oss << "  (sput v" << r << " \"LFoo;.out" << r << "_0:I\")\n";
  }
  oss << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  // Keeps the whole hot loop from splitting as a suffix.
  cfg.min_hot_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  const auto seed = mt::dispositionOfSeedWith(res, "e");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_SecondEntry)
      << mt::describeSeeds(res);
}

// The arm passes v1 to a `char` parameter and writes a constant into it, and
// the code after it stores v1 as an `int`:
//
//   char c = 0;
//   for (...) {
//     if (rare) { take(c); c = 'A'; } // cold
//     total += c;                     // hot
//   }
//
// The next iteration's call block passes the value the split returned and the
// call block stored back to the split's `char` parameter, so a stored-back type
// chosen for the code after the arm alone (`int`) would fail there. The region
// is refused.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       WriteBackReachingItsOwnParameterIsRefused) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v1 0)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(60, "cold")
      << "  (invoke-static (v1) \"LFoo;.take:(C)V\")\n"
      << "  (const v1 65)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.i:I\")\n"
      << "  (add-int/lit v0 v0 -1)\n"
      << "  (if-nez v0 :loop)\n"
      << "  (return-void)\n)\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());
  EXPECT_TRUE(res.region_splits.empty())
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_fates
                [msi::CandidateFate::Evaluation_LiveOutReachesOwnParameter],
            1u)
      << mt::describeSeeds(res);
  expectHostAndSplitsTypeCheck(res);
}

// As in `WriteBackReachingItsOwnParameterIsRefused`, but the arm reads v2 and
// writes v1, and the code after it copies v1 into v2: the stored-back value
// reaches the `char` parameter through the host's copy.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       WriteBackCopiedIntoAnotherParameterIsRefused) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v1 0)\n  (const v2 0)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(60, "cold")
      << "  (invoke-static (v2) \"LFoo;.take:(C)V\")\n"
      << "  (const v1 65)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.i:I\")\n"
      << "  (move v2 v1)\n"
      << "  (add-int/lit v0 v0 -1)\n"
      << "  (if-nez v0 :loop)\n"
      << "  (return-void)\n)\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());
  EXPECT_TRUE(res.region_splits.empty())
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_fates
                [msi::CandidateFate::Evaluation_LiveOutReachesOwnParameter],
            1u)
      << mt::describeSeeds(res);
  expectHostAndSplitsTypeCheck(res);
}

// As in `WriteBackReachingItsOwnParameterIsRefused`, but the arm also writes
// v3, which the code after it stores too, so the split returns both values in
// an array. Only v1 is carried back into the arm.
TEST_F(MethodSplitterRegionHotLoopMembershipTest,
       ArrayWriteBackReachingItsOwnParameterIsRefused) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v1 0)\n  (const v3 0)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(60, "cold")
      << "  (invoke-static (v1) \"LFoo;.take:(C)V\")\n"
      << "  (const v1 65)\n"
      << "  (const v3 7)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.i:I\")\n"
      << "  (sput v3 \"LFoo;.j:I\")\n"
      << "  (add-int/lit v0 v0 -1)\n"
      << "  (if-nez v0 :loop)\n"
      << "  (return-void)\n)\n";
  auto res = run("(I)V", oss.str(), hotLoopConfig());
  EXPECT_TRUE(res.region_splits.empty())
      << mt::describeSeeds(res) << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_fates
                [msi::CandidateFate::Evaluation_LiveOutReachesOwnParameter],
            1u)
      << mt::describeSeeds(res);
  expectHostAndSplitsTypeCheck(res);
}
