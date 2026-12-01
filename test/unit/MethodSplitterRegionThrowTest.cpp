/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold code under throw handlers.
//
// Without `region_try_with_handler`, region admission refuses any block
// carrying a throw edge, in either direction, so nothing inside a `try` can
// move, however cold. With it, the grown region is checked instead
// (`throw_edge_crosses`), and only a throw edge that crosses the region
// boundary is refused.
//
// The shape that must work is a cold `try` body whose handler comes out with
// it. The body and its handler are both cold, so the pair moves together and no
// throw edge crosses the split boundary at all.

#include <gtest/gtest.h>

#include <sstream>

#include "DexClass.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionThrowTest : public RedexTest {};

// One cold try body and its cold handler. Both have the same continuation, so
// the region is {body, handler} and the throw edge between them stays inside
// the split. Without `region_try_with_handler` it is refused only because the
// per-block check refuses any throw edge without asking where it goes.
TEST_F(MethodSplitterRegionThrowTest, ColdBodyWithItsOwnHandlerIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto body = mt::dispositionOfSeedWith(res, "body");
  ASSERT_TRUE(body.has_value())
      << "the cold try body was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(body->admitted())
      << "a cold try body whose own handler is equally cold is not extracted. "
         "The throw edge is internal to the candidate region, so nothing has "
         "to be reasoned about across the split boundary."
      << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  const size_t body_in_split =
      mt::countFieldRefsIn(res, "body", mt::Where::RegionSplits);
  const size_t handler_in_split =
      mt::countFieldRefsIn(res, "handler", mt::Where::RegionSplits);
  EXPECT_GT(body_in_split, 0u)
      << "the split does not contain the try body" << mt::describeSeeds(res);
  EXPECT_GT(handler_in_split, 0u)
      << "the try body was extracted without its handler. The handler must "
         "travel with it -- a split whose throw edge points back into the host "
         "is not expressible."
      << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "body"), 0u)
      << "the try body is still in the host as well as the split"
      << mt::describeSeeds(res);
}

// A cold try body that writes a value its cold handler reads:
//   int stage = 0;
//   try { stage = 1; parse(); } catch (IOException e) { log(stage); }
// Body and handler run in one frame, the split's, so the handler reads what
// the body wrote, as it does in the original method.
TEST_F(MethodSplitterRegionThrowTest, HandlerReadsWhatItsTryBodyWrote) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (const v3 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (const v3 1)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (invoke-static () \"LFoo;.parse:()V\")\n"
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t) \"Ljava/io/IOException;\")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << "  (sput v3 \"LFoo;.stage_0:I\")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  auto* split = res.region_splits.front();
  for (const char* marker : {"body", "handler", "stage"}) {
    EXPECT_GT(mt::countFieldRefs(split, marker), 0u)
        << marker << mt::describeSeeds(res);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u)
        << marker << mt::describeSeeds(res);
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

// A cold try body whose handler ignores the exception it catches, as in
// `catch (IOException e) { log("bad input"); }`. Such a handler starts with no
// `move-exception`: one whose result nothing reads is dead code, which D8 and
// Redex's `LocalDce` remove. The handler still comes out with its try body,
// and the throw edge between them is internal to the split.
TEST_F(MethodSplitterRegionThrowTest, HandlerThatIgnoresItsExceptionIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  auto body = mt::dispositionOfSeedWith(res, "body");
  ASSERT_TRUE(body.has_value()) << mt::describeSeeds(res);
  EXPECT_TRUE(body->admitted())
      << mt::describeSeeds(res) << mt::describeSelection(res);
  for (const char* marker : {"body", "handler"}) {
    EXPECT_GT(mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits), 0u)
        << "the split is missing '" << marker << "'" << mt::describeSeeds(res);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u)
        << "'" << marker << "' is still in the host" << mt::describeSeeds(res);
  }
}

// Several cold blocks that all throw to one handler.
//
// This is the realistic shape. A `try` usually wraps a branchy body rather than
// a single straight run, and every block of that body throws to the same
// handler. Each of those blocks carries a throw edge, so the per-block rule
// (flag off) refuses all of them. The boundary rule (flag on) has to hold for
// many edges converging on one handler, not just for a single pair.
TEST_F(MethodSplitterRegionThrowTest, UniformNestOfSeveralBlocksIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "nesthead", "v1")
      << "  (if-eqz v0 :arm)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "nestleft", "v1")
      << "  (goto :nestjoin)\n"
      << "  (:arm)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "nestright", "v1")
      << "  (goto :nestjoin)\n"
      << "  (:nestjoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "nesttail", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto head = mt::dispositionOfSeedWith(res, "nesthead");
  ASSERT_TRUE(head.has_value())
      << "the nest head was never considered as a seed"
      << mt::describeSeeds(res);
  EXPECT_TRUE(head->admitted())
      << "a uniform throw nest of several blocks is not extracted whole."
      << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  for (const char* marker :
       {"nesthead", "nestleft", "nestright", "nesttail", "handler"}) {
    const size_t in_split =
        mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
    EXPECT_GT(in_split, 0u)
        << "the split is missing '" << marker
        << "'. A uniform nest must travel as a unit -- every block throws to "
           "the same handler, so leaving any of them behind puts a throw edge "
           "across the split boundary."
        << mt::describeSeeds(res);
    EXPECT_EQ(mt::countFieldRefs(res.main_method, marker), 0u)
        << "'" << marker << "' is still in the host as well as the split"
        << mt::describeSeeds(res);
  }
}

// An ordered multi-catch chain. Both handlers come out, in order.
//
// A `try`/`catch (A) catch (B)` is one try region with two handlers, tried in
// source order. The order is semantic: if B is a supertype of A, swapping them
// changes which handler runs. So it is not enough for both handlers to travel
// with the region; the chain has to arrive intact.
TEST_F(MethodSplitterRegionThrowTest, OrderedMultiCatchChainIsSplit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t u) \"LCatchA;\")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "firsthandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (.catch (u) \"LCatchB;\")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "secondhandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto body = mt::dispositionOfSeedWith(res, "body");
  ASSERT_TRUE(body.has_value()) << "the try body was never considered as a seed"
                                << mt::describeSeeds(res);
  EXPECT_TRUE(body->admitted())
      << "a try with two handlers is not extracted" << mt::describeSeeds(res);

  ASSERT_GE(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  for (const char* marker : {"body", "firsthandler", "secondhandler"}) {
    const size_t in_split =
        mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
    EXPECT_GT(in_split, 0u)
        << "the split is missing '" << marker << "'" << mt::describeSeeds(res);
  }

  // Order is semantic, so assert it rather than assuming the clone preserved
  // it: the split's try must still reach LCatchA before LCatchB.
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  auto* split = res.region_splits.front();
  std::vector<std::string> catch_order;
  for (auto* b : split->get_code()->cfg().blocks()) {
    for (const auto* e : b->get_outgoing_throws_in_order()) {
      const auto* ci = e->throw_info();
      if (ci != nullptr && ci->catch_type != nullptr) {
        catch_order.push_back(ci->catch_type->str_copy());
      }
    }
  }
  ASSERT_GE(catch_order.size(), 2u)
      << "the split has fewer than two catch types -- the chain did not "
         "survive the copy";
  EXPECT_EQ(catch_order[0], "LCatchA;");
  EXPECT_EQ(catch_order[1], "LCatchB;");
}

// Two try regions with different handlers: the part whose handler is cold comes
// out and the rest stays.
//
// Two adjacent cold blocks sit in two different try regions. The first block's
// handler is cold and can move with it; the second block's handler is hot and
// cannot. A region containing the second block would have a throw edge crossing
// its boundary, which the throw-boundary rule refuses.
//
// So the region must shrink to the first part rather than be abandoned. That
// needs the throw-boundary rule and the shrink on the same shape.
TEST_F(MethodSplitterRegionThrowTest, NonUniformChainYieldsTheUniformPart) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      // First part: cold body, cold handler.
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "uniform", "v1")
      << "  (.try_end t)\n"
      // Second part: cold body whose handler is hot, so it cannot move.
      << "  (.try_start u)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "mixed", "v1")
      << "  (.try_end u)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldhandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (.catch (u))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hothandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin()
      << "\n"
      // The rest of the method: without it a suffix takes the second part's
      // cold code too and outranks the region.
      << mt::hotContinuation(12 * mt::kOversizeCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  const size_t uniform_in_split =
      mt::countFieldRefsIn(res, "uniform", mt::Where::RegionSplits);
  const size_t mixed_in_split =
      mt::countFieldRefsIn(res, "mixed", mt::Where::RegionSplits);
  EXPECT_GT(uniform_in_split, 0u)
      << "the uniform sub-nest was lost along with the non-uniform one. A "
         "throw edge that would cross the boundary should shrink the region, "
         "not abandon it."
      << mt::describeSeeds(res)
      << mt::describePlacement(
             res, {"uniform", "coldhandler", "mixed", "hothandler"});
  EXPECT_EQ(mixed_in_split, 0u)
      << "the block whose handler stays behind was extracted anyway -- its "
         "throw edge now crosses the split boundary"
      << mt::describeSeeds(res)
      << mt::describePlacement(
             res, {"uniform", "coldhandler", "mixed", "hothandler"});
}

// A cold try whose handler and normal path both continue into one
// `finally`-shaped cleanup block. Growth reaches the handler along the throw
// edge from the try body, so the handler is in the region and the throw edge to
// it stays inside. The cleanup block, entered from both the try body and the
// handler, must confuse neither the boundary rule nor the single-entry check.
TEST_F(MethodSplitterRegionThrowTest, HandlerInsideCandidateSetIsAbsorbed) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      << "  (.try_end t)\n"
      // Normal path falls into the cleanup block below, which is also the
      // handler's continuation.
      << "  (goto :cleanup)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v1")
      << "  (goto :cleanup)\n"
      << "  (:cleanup)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "cleanup", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  // `cleanup` is deliberately not checked. It post-dominates both the body and
  // the handler, so it is the region's immediate post-dominator, and whether
  // this cold block also moves into the split depends on how far the region's
  // end moves. Demanding either answer here would make the test pass or fail on
  // a rule it is not about.
  const std::vector<std::string> markers{"body", "handler", "cleanup"};
  const std::vector<std::string> expected_in_split{"body", "handler"};
  auto body = mt::dispositionOfSeedWith(res, "body");
  ASSERT_TRUE(body.has_value()) << mt::describeSeeds(res);
  EXPECT_TRUE(body->admitted())
      << mt::describeSeeds(res) << mt::describeSelection(res);
  for (const auto& marker : expected_in_split) {
    const size_t in_split =
        mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits);
    EXPECT_GT(in_split, 0u)
        << "the split is missing '" << marker
        << "'. The cleanup block, entered from both the try body and the "
           "handler, must not stop either from being absorbed."
        << mt::describeSeeds(res) << mt::describeSelection(res)
        << mt::describePlacement(res, markers);
  }
}

// A cold `try` whose hot handler reads a register the region defines. The
// handler cannot move with the region, so the throw edge to it would leave the
// split, and the handler would read the value the host had before the region.
// The region must stay in the host.
TEST_F(MethodSplitterRegionThrowTest, HotHandlerKeepsItsTryBodyInTheHost) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (const v1 0)\n"
      // v3 is also defined on the hot side: a throw can leave the try before
      // the `const v3` in the region runs, and without this definition the
      // handler would read a register undefined on that path, so reaching-defs
      // would abort before the splitter is reached.
      << "  (const v3 1)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v1")
      // Defined inside the try, read by the handler below.
      << "  (const v3 7)\n"
      << "  (.try_end t)\n"
      << "  (goto :rejoin)\n"
      // The handler is hot, so it cannot move with the region; that is what
      // makes the read across the two methods observable.
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (move-exception v2)\n"
      << "  (sput v3 \"LFoo;.observed:I\")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hothandler", "v1")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  const std::vector<std::string> markers{"body", "hothandler"};
  EXPECT_EQ(mt::countFieldRefsIn(res, "body", mt::Where::RegionSplits), 0u)
      << "a cold try body whose hot handler reads a value the body defines "
         "was extracted: the handler would read the host's pre-region value"
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
}

// A result written by the handler's `move-exception`. The handler catches
// `LFooReadFailure;`, an exception class of the app, and the continuation
// passes the caught value to a method that takes that class. That verifies in
// the original method because ART types the register by the handler's catch
// type, and the split returns the value with that type for the same reason. The
// cases test the caught value itself and a copy of it, each with and without an
// argument.
TEST_F(MethodSplitterRegionThrowTest, CaughtExceptionLiveOutIsReturned) {
  auto* failure =
      mt::defineInStoreClass("LFooReadFailure;", type::java_lang_Throwable());
  for (auto [through_move, live_in] :
       {std::pair{false, false}, std::pair{true, false}, std::pair{false, true},
        std::pair{true, true}}) {
    SCOPED_TRACE(
        std::string(through_move ? "copied by move-object" : "direct") +
        (live_in ? ", with a live-in" : ""));
    std::ostringstream oss;
    oss << "(\n"
        << "  (load-param v0)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v2 0)\n"
        << "  (if-eqz v0 :rejoin)\n"
        << "  (.try_start t)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
        << "  (const v5 0)\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "body", live_in ? "v0" : "v5")
        << "  (invoke-static () \"LFoo;.mayThrow:()V\")\n"
        << "  (.try_end t)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
        << "  (const v2 0)\n"
        << "  (goto :rejoin)\n"
        << "  (.catch (t) \"LFooReadFailure;\")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
        << (through_move ? "  (move-exception v6)\n  (move-object v2 v6)\n"
                         : "  (move-exception v2)\n")
        << "  (:rejoin)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
        << "  (invoke-static (v2) \"LFoo;.take:(LFooReadFailure;)V\")\n"
        << "  (return-void)\n"
        << ")\n";
    auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig(),
                               "LFoo", {failure});

    ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
    auto* split = res.region_splits.front();
    EXPECT_EQ(split->get_proto()->get_rtype(), failure->get_type())
        << show(split) << mt::describeSeeds(res);
    EXPECT_GT(mt::countFieldRefs(split, "body"), 0u) << mt::describeSeeds(res);
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
    EXPECT_EQ(mt::typeCheckFailure(split), "");
  }
}

// The handler writes the caught exception into the result register and then
// overwrites it before the continuation, so the split returns the later value,
// an int, and the region, which also takes an argument, splits.
TEST_F(MethodSplitterRegionThrowTest,
       CaughtExceptionOverwrittenBeforeTheRejoinIsNotReturned) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v2 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v0")
      << "  (invoke-static () \"LFoo;.mayThrow:()V\")\n"
      << "  (.try_end t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v2 0)\n"
      << "  (goto :rejoin)\n"
      << "  (.catch (t) \"Ljava/io/IOException;\")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (move-exception v2)\n"
      << "  (invoke-static (v2) \"LFoo;.log:(Ljava/lang/Throwable;)V\")\n"
      << "  (const v2 0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v2 \"LFoo;.out:I\")\n"
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_FALSE(
      type::is_object(res.region_splits.front()->get_proto()->get_rtype()))
      << show(res.region_splits.front());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// A region with several exits, one of which starts with a `move-result`. The
// cold code either branches to `:y` or makes a call inside a `try` whose
// handler is cold too, so the region holds the branch, the call and its
// handler. It leaves to the call's fall-through and to `:y`. The fall-through
// starts with the call's `move-result`, so the dispatch on the returned exit
// index would `goto` a `move-result` whose call moved into the split. The
// region is refused, and the host type-checks. The control case calls a `void`
// method instead: its fall-through has no `move-result`, and the same region is
// admitted.
TEST_F(MethodSplitterRegionThrowTest, MultiExitDoesNotExitAtMoveResult) {
  for (bool returns_value : {true, false}) {
    SCOPED_TRACE(returns_value ? "exit starts with move-result" : "control");
    std::ostringstream oss;
    oss << "(\n"
        << "  (load-param v0)\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
        << "  (if-eqz v0 :cold)\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kHotWeights << ")\n"
        << "  (return v0)\n"
        << "  (:cold)\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kColdWeights << ")\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "body", "v0")
        << "  (if-nez v0 :y)\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kColdWeights << ")\n"
        << "  (.try_start t)\n"
        << (returns_value ? "  (invoke-static (v0) \"LFoo;.callee:(I)I\")\n"
                          : "  (invoke-static (v0) \"LFoo;.callee:(I)V\")\n")
        << "  (.try_end t)\n"
        << (returns_value ? "  (move-result v0)\n" : "")
        << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kHotWeights << ")\n"
        << "  (sput v0 \"LFoo;.res:I\")\n"
        << "  (return v0)\n"
        << "  (:y)\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 5 " << mt::kHotWeights << ")\n"
        << "  (sput v0 \"LFoo;.other:I\")\n"
        << "  (return v0)\n"
        << "  (.catch (t))\n"
        << "  (.src_block \"LFoo;.bar:(I)I\" 6 " << mt::kColdWeights << ")\n"
        << "  (move-exception v2)\n"
        << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
        << "  (goto :y)\n"
        << ")\n";
    auto cfg = mt::regionTestConfig();
    auto res = mt::runSplitter("(I)I", oss.str(), cfg);

    const size_t body_in_splits =
        mt::countFieldRefsIn(res, "body", mt::Where::RegionSplits);
    auto body = mt::dispositionOfSeedWith(res, "body");
    ASSERT_TRUE(body.has_value()) << mt::describeSeeds(res);
    if (returns_value) {
      EXPECT_EQ(body->refused, msi::CandidateFate::Discovery_NoRejoin)
          << mt::describeSeeds(res);
      EXPECT_EQ(body_in_splits, 0u) << mt::describeSeeds(res);
    } else {
      // The exits are reached only through the cold code, so a suffix can take
      // the cold code and the exits too. Either way, the body leaves the host.
      EXPECT_TRUE(body->admitted()) << mt::describeSeeds(res);
      EXPECT_EQ(mt::countFieldRefs(res.main_method, "body"), 0u)
          << mt::describeSeeds(res);
    }
    EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  }
}

// A try body that falls through into its own handler. That handler is also the
// farthest end within the limit on results. A cut there would leave the body's
// throw edge pointing out of the split, at a handler the host runs, so a throw
// in the split would not reach it. That cut is refused for the throw edge, and
// the region's end moves back to the cut before the body.
TEST_F(MethodSplitterRegionThrowTest, CutIsRefusedWhenItsRejoinCatchesAMember) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (const v1 1)\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "seed", "v0")
      << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "body", "v0")
      << "  (invoke-static () \"LFoo;.mayThrow:()V\")\n"
      << "  (.try_end t)\n"
      << "  (goto :handler)\n"
      << "  (:handler)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << "  (const v2 2)\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "handler", "v0")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.outone:I\")\n"
      << "  (sput v2 \"LFoo;.outtwo:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  // One result at most, so the end past the handler, where `v1` and `v2` are
  // both live, does not fit. The raised floors keep any suffix from taking the
  // cold code.
  auto cfg = mt::without(mt::kMultiOutputTiers);
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  const std::vector<std::string> markers{"seed", "body", "handler"};
  EXPECT_GT(mt::countFieldRefsIn(res, "seed", mt::Where::RegionSplits), 0u)
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
  EXPECT_EQ(mt::countFieldRefsIn(res, "body", mt::Where::RegionSplits), 0u)
      << "a split took a try body whose handler stays in the host"
      << mt::describePlacement(res, markers);
  for (auto* split : res.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(split), "") << show(split);
  }
}

// A cold handler that reads no exception, entered only by the hot try's throw
// edge. It does not start with `move-exception`, so it may be a head. The
// single-entry rule exempts a region's entry, so only the throw-boundary rule
// refuses the throw edge into it. That edge would stay in the host and land at
// the call block.
TEST_F(MethodSplitterRegionThrowTest, ThrowEdgeIntoTheEntryIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << "  (invoke-static () \"LFoo;.mayThrow:()V\")\n"
      << "  (.try_end t)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "handler", "v0")
      << "  (goto :rejoin)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  auto handler = mt::dispositionOfSeedWith(res, "handler");
  ASSERT_TRUE(handler.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(handler->refused, msi::CandidateFate::Discovery_ThrowEscapes)
      << mt::describeSeeds(res);
  EXPECT_EQ(handler->reason, msi::BlockRefusal::ThrowEdge)
      << mt::describeSeeds(res);
  EXPECT_EQ(mt::countFieldRefsIn(res, "handler", mt::Where::RegionSplits), 0u)
      << mt::describeSeeds(res);
}

// A cold block headed by the `move-result` of a call in a hot `try` cannot be a
// head: the call block would jump past the original call to the read of its
// result, whose producer stays behind in the host.
TEST_F(MethodSplitterRegionThrowTest, MoveResultHeadedSeedIsRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf") << "  (.try_start t)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 4 " << mt::kHotWeights << ")\n"
      << "  (invoke-static (v0) \"LFoo;.callee:(I)I\")\n"
      << "  (.try_end t)\n"
      << "  (move-result v3)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "mrcold", "v3")
      << "  (goto :join)\n"
      << "  (.catch (t))\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 2 " << mt::kHotWeights << ")\n"
      << "  (move-exception v2)\n"
      << "  (const v3 7)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)I\" 3 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "tail", "v3")
      << "  (return v3)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)I", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(mt::seedRefusalProblem(
                res, "mrcold", msi::CandidateFate::Discovery_ResultReadingHead),
            "");
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSeeds(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (auto* m : res.suffix_splits) {
    EXPECT_EQ(mt::typeCheckFailure(m), "");
  }
}
