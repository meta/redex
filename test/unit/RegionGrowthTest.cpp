/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// `grow_to_rejoin` and `live_outs_at` on hand-built CFGs. The refusal check
// here refuses only the CFG's synthetic exit block and the blocks that write a
// field whose name starts with `hot`, so a cold block may end in an `if` and
// growth can take several blocks.

#include <gtest/gtest.h>

#include <memory>
#include <sstream>
#include <string>

#include "ControlFlow.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "Lazy.h"
#include "Liveness.h"
#include "RedexTest.h"
#include "ReducedControlFlow.h"
#include "RegionGrowth.h"

namespace msi = method_splitting_impl;

namespace {

bool writes_field_starting(const cfg::Block* b, std::string_view prefix) {
  for (const auto& mie : InstructionIterable(b)) {
    if (mie.insn->has_field() &&
        mie.insn->get_field()->get_name()->str().starts_with(prefix)) {
      return true;
    }
  }
  return false;
}

struct Fixture {
  explicit Fixture(const std::string& ir)
      : code(assembler::ircode_from_string(ir)) {
    code->build_cfg();
    // The reduced CFG also builds the synthetic exit block of a method with
    // several returns.
    rcfg = std::make_unique<msi::ReducedControlFlowGraph>(code->cfg());
    units = std::make_unique<msi::RegionUnits>(
        *rcfg, config,
        [this](const msi::ReducedBlock*,
               cfg::Block* b) -> std::optional<msi::BlockRefusal> {
          queried.insert(b);
          if (msi::is_ghost_exit_block(code->cfg(), b)) {
            return msi::BlockRefusal::GhostExit;
          }
          if (writes_field_starting(b, "hot")) {
            return msi::BlockRefusal::Hot;
          }
          return std::nullopt;
        });
    postdoms = std::make_unique<msi::PostDominators>(code->cfg());
  }

  // The one block that writes field `name`.
  cfg::Block* block(std::string_view name) {
    cfg::Block* found = nullptr;
    for (auto* b : code->cfg().blocks()) {
      for (const auto& mie : InstructionIterable(b)) {
        if (mie.insn->has_field() &&
            mie.insn->get_field()->get_name()->str() == name) {
          always_assert(found == nullptr || found == b);
          found = b;
        }
      }
    }
    always_assert(found != nullptr);
    return found;
  }

  // The region with the farthest end that qualifies.
  std::optional<msi::SingleExitRegion> grow(cfg::Block* seed,
                                            msi::GrowthRefusal* why,
                                            size_t max_live_outs = 1) {
    auto regions = grow_all(seed, why, max_live_outs);
    if (regions.empty()) {
      return std::nullopt;
    }
    return std::move(regions.front());
  }

  // The regions of every end that qualifies, farthest first.
  std::vector<msi::SingleExitRegion> grow_all(cfg::Block* seed,
                                              msi::GrowthRefusal* why,
                                              size_t max_live_outs = 1) {
    return msi::grow_to_rejoin(seed, *units, *postdoms, liveness, max_live_outs,
                               why);
  }

  msi::Config config;
  std::unique_ptr<IRCode> code;
  std::unique_ptr<msi::ReducedControlFlowGraph> rcfg;
  std::unique_ptr<msi::RegionUnits> units;
  // Every block `units` was asked about.
  UnorderedSet<cfg::Block*> queried;
  std::unique_ptr<msi::PostDominators> postdoms;
  Lazy<LivenessFixpointIterator> liveness{[this] {
    auto l = std::make_unique<LivenessFixpointIterator>(code->cfg());
    l->run({});
    return l;
  }};
};

// A cold `if` whose arms `b` and `c` both reach the same hot continuation. Arm
// `b` writes `v1`, which the continuation reads.
const char* const kHammock = R"(
  (
    (load-param v0)
    (const v1 0)
    (if-eqz v0 :rejoin)
    (sput v0 "LFoo;.a:I")
    (if-nez v0 :c)
    (sput v0 "LFoo;.b:I")
    (const v1 7)
    (goto :rejoin)
    (:c)
    (sput v0 "LFoo;.c:I")
    (:rejoin)
    (sput v1 "LFoo;.hot:I")
    (return-void)
  )
)";

} // namespace

class RegionGrowthTest : public RedexTest {};

// Growth takes both arms of the `if` and stops at the continuation.
TEST_F(RegionGrowthTest, GrowsABranchedRegionToItsRejoin) {
  Fixture f(kHammock);
  msi::GrowthRefusal why{};
  auto region = f.grow(f.block("a"), &why);
  ASSERT_TRUE(region.has_value());
  EXPECT_EQ(region->rejoin, f.block("hot"));
  EXPECT_EQ(region->members.size(), 3u);
  EXPECT_TRUE(region->members.contains(f.block("b")));
  EXPECT_TRUE(region->members.contains(f.block("c")));
}

// `v1`, written in arm `b`, is live at the continuation: a region that may
// return no result is refused, and one that may return one result returns `v1`.
TEST_F(RegionGrowthTest, LiveOutsAreTheWrittenRegistersLiveAtTheRejoin) {
  Fixture f(kHammock);
  msi::GrowthRefusal why{};
  EXPECT_FALSE(f.grow(f.block("a"), &why, /* max_live_outs */ 0).has_value());
  EXPECT_EQ(why.fate, msi::CandidateFate::Discovery_TooManyLiveOuts);
  auto region = f.grow(f.block("a"), &why, /* max_live_outs */ 1);
  ASSERT_TRUE(region.has_value());
  EXPECT_EQ(region->live_outs, std::vector<reg_t>{1});
}

// The arms of the head's `if` meet again at a cold block, which the region
// takes too: it ends at the hot block after it. The cold join is an end as
// well, and gives the nearer region.
TEST_F(RegionGrowthTest, ColdJoinIsTakenAndTheRegionEndsAtHotCode) {
  Fixture f(R"(
    (
      (load-param v0)
      (if-eqz v0 :rejoin)
      (sput v0 "LFoo;.a:I")
      (if-nez v0 :c)
      (sput v0 "LFoo;.b:I")
      (goto :join)
      (:c)
      (sput v0 "LFoo;.c:I")
      (:join)
      (sput v0 "LFoo;.join:I")
      (:rejoin)
      (sput v0 "LFoo;.hot:I")
      (return-void)
    )
  )");
  msi::GrowthRefusal why{};
  auto regions = f.grow_all(f.block("a"), &why);
  ASSERT_EQ(regions.size(), 2u);
  EXPECT_EQ(regions[0].rejoin, f.block("hot"));
  EXPECT_EQ(regions[0].members.size(), 4u);
  EXPECT_TRUE(regions[0].members.contains(f.block("join")));
  EXPECT_EQ(regions[1].rejoin, f.block("join"));
  EXPECT_EQ(regions[1].members.size(), 3u);
}

// Growth asks about no block past the first post-dominator it may not take: the
// cold block after the continuation is never queried.
TEST_F(RegionGrowthTest, GrowthStopsAtTheRejoin) {
  Fixture f(R"(
    (
      (load-param v0)
      (if-eqz v0 :rejoin)
      (sput v0 "LFoo;.a:I")
      (if-nez v0 :c)
      (sput v0 "LFoo;.b:I")
      (goto :rejoin)
      (:c)
      (sput v0 "LFoo;.c:I")
      (:rejoin)
      (sput v0 "LFoo;.hot:I")
      (if-eqz v0 :past)
      (return-void)
      (:past)
      (sput v0 "LFoo;.past:I")
      (return-void)
    )
  )");
  msi::GrowthRefusal why{};
  auto region = f.grow(f.block("a"), &why);
  ASSERT_TRUE(region.has_value());
  EXPECT_EQ(region->members.size(), 3u);
  EXPECT_FALSE(f.queried.contains(f.block("past")));
}

// One arm of the head's `if` goes through a hot block before the
// post-dominator. Growth cannot take it, so control leaves the region's blocks
// elsewhere.
TEST_F(RegionGrowthTest, ArmThroughHotCodeLeavesBeforeTheRejoin) {
  Fixture f(R"(
    (
      (load-param v0)
      (if-eqz v0 :rejoin)
      (sput v0 "LFoo;.a:I")
      (if-nez v0 :leak)
      (sput v0 "LFoo;.b:I")
      (goto :rejoin)
      (:leak)
      (sput v0 "LFoo;.hot_leak:I")
      (:rejoin)
      (sput v0 "LFoo;.hot:I")
      (return-void)
    )
  )");
  msi::GrowthRefusal why{};
  EXPECT_FALSE(f.grow(f.block("a"), &why).has_value());
  EXPECT_EQ(why.fate, msi::CandidateFate::Discovery_LeavesBeforeRejoin);
  EXPECT_EQ(why.reason, msi::BlockRefusal::Hot);
}

// The head's arms return separately, so its immediate post-dominator is the
// CFG's synthetic exit block, which cannot be a continuation.
TEST_F(RegionGrowthTest, GhostExitIsNoRejoin) {
  Fixture f(R"(
    (
      (load-param v0)
      (if-eqz v0 :hot_return)
      (sput v0 "LFoo;.a:I")
      (if-nez v0 :leak)
      (sput v0 "LFoo;.b:I")
      (return-void)
      (:leak)
      (sput v0 "LFoo;.hot_leak:I")
      (return-void)
      (:hot_return)
      (sput v0 "LFoo;.hot:I")
      (return-void)
    )
  )");
  msi::GrowthRefusal why{};
  EXPECT_FALSE(f.grow(f.block("a"), &why).has_value());
  EXPECT_EQ(why.fate, msi::CandidateFate::Discovery_NoRejoin);
}

// A hot block jumps into the cold region past its head, at `b`. Growth takes
// `b` with the rest, so the region's blocks have a second way in.
TEST_F(RegionGrowthTest, JumpPastTheSeedIsASecondEntry) {
  Fixture f(R"(
    (
      (load-param v0)
      (if-eqz v0 :h)
      (sput v0 "LFoo;.a:I")
      (if-nez v0 :b)
      (sput v0 "LFoo;.a2:I")
      (goto :c)
      (:h)
      (sput v0 "LFoo;.hot_h:I")
      (goto :b)
      (:b)
      (sput v0 "LFoo;.b:I")
      (:c)
      (sput v0 "LFoo;.hot:I")
      (return-void)
    )
  )");
  msi::GrowthRefusal why{};
  EXPECT_FALSE(f.grow(f.block("a"), &why).has_value());
  EXPECT_EQ(why.fate, msi::CandidateFate::Discovery_SecondEntry);
}

// A region of thousands of cold blocks before its continuation is taken whole.
// The blocks form a binary tree of `if`s, because the CFG's depth-first walks
// recurse once per block on a path and a chain this long would overflow a
// debug-build stack.
TEST_F(RegionGrowthTest, LargeRegionIsTakenWhole) {
  constexpr size_t kTreeBlocks = 4100;
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (if-eqz v0 :rejoin)\n";
  // The root of the tree, `n0`, is the head.
  auto emit = [&oss](const auto& self, size_t i) -> void {
    oss << "  (:n" << i << ")\n  (sput v0 \"LFoo;.n" << i << ":I\")\n";
    const size_t left = 2 * i + 1;
    const size_t right = left + 1;
    if (left >= kTreeBlocks) {
      oss << "  (goto :rejoin)\n";
      return;
    }
    oss << "  (if-eqz v0 :n" << (right < kTreeBlocks ? right : left) << ")\n";
    self(self, left);
    if (right < kTreeBlocks) {
      self(self, right);
    }
  };
  emit(emit, 0);
  oss << "  (:rejoin)\n  (sput v0 \"LFoo;.hot:I\")\n  (return-void)\n)\n";
  Fixture f(oss.str());
  msi::GrowthRefusal why{};
  auto region = f.grow(f.block("n0"), &why);
  ASSERT_TRUE(region.has_value()) << msi::describe(why.fate);
  EXPECT_EQ(region->rejoin, f.block("hot"));
  EXPECT_EQ(region->members.size(), kTreeBlocks);
}
