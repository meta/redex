/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Splitting cold regions with several exits. Such a region's cold blocks branch
// out to two or more different continuations; the split returns the index of
// the exit it left by, and the call block dispatches on it (an `if` for two
// exits, a `switch` for more) to that continuation. Only a region that defines
// no value live at any exit is split.

#include <gtest/gtest.h>

#include <algorithm>
#include <limits>
#include <sstream>
#include <string>

#include "ControlFlow.h"
#include "DexClass.h"
#include "DexPosition.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitNetSaving.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

namespace {
// `regionTestConfig()` with no suffix competing. Otherwise a suffix from
// `cold_0` would take the cold code instead of the region: it takes the whole
// chain and every exit the entry does not also reach, and the host it leaves
// (the entry and `x0`) clears the remaining floor.
msi::Config multiExitConfig() {
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  return cfg;
}

// A method whose one cold region has `n_exits` exits and returns no value. The
// hot entry falls into a chain of `n_exits` cold blocks, and cold block i
// branches to its own hot exit `x_i` (the last one via `goto`). Only cold_0 has
// a hot predecessor (the entry), so it is the only possible head, and the whole
// chain is one region with exits x_0 .. x_{n-1}. The sput bodies define nothing
// live at any exit; only the param v0 is live there.
std::string multiExitCfg(size_t n_exits, size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :x0)\n"; // hot -> x0; fallthrough to cold_0
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body, "");
    if (i + 1 < n_exits) {
      // cold_i -> x_i (exit); fallthrough to cold_{i+1}
      oss << "  (if-eqz v0 :x" << i << ")\n";
    } else {
      oss << "  (goto :x" << i << ")\n"; // last cold -> x_{n-1}
    }
  }
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (:x" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + n_exits + i)
        << " (1.0 1.0))\n"
        << "  (add-int v0 v0 v0)\n"
        << "  (return-void)\n";
  }
  oss << ")\n";
  return oss.str();
}

// `multiExitCfg` with exits that hold real code, to check that the host is
// costed with its exits. `multiExitCfg`'s own exits are two instructions long,
// too small to tell a host costed with them from one costed without. The shape
// is otherwise identical: the entry's `if-eqz v0 :x0` still gives x0 a hot
// bypass, but x_1 .. x_{n-1} are reached ONLY through the cold chain, and with
// `exit_body` large they hold enough code units to matter.
std::string multiExitSizedExitsCfg(size_t n_exits,
                                   size_t body,
                                   size_t exit_body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :x0)\n";
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body, "");
    if (i + 1 < n_exits) {
      oss << "  (if-eqz v0 :x" << i << ")\n";
    } else {
      oss << "  (goto :x" << i << ")\n";
    }
  }
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (:x" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + n_exits + i)
        << " (1.0 1.0))\n"
        << mt::sputChain(exit_body, "exit" + std::to_string(i))
        << "  (return-void)\n";
  }
  oss << ")\n";
  return oss.str();
}

// Like multiExitCfg(2), but the cold region DEFINES v5 (add-int) and exit x1
// uses it, so a value the region defines is live at an exit. Discovery of
// regions with several exits declines that. The single-exit path finds no
// common continuation either: both exits return, so the only post-dominator is
// the CFG's synthetic exit block. Nothing is admitted.
std::string multiExitLiveOutCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold_0
      << mt::sputChain(body, "") << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold_1
      << mt::sputChain(body, "") << "  (add-int v5 v0 v0)\n"
      << "  (goto :x1)\n"
      << "  (:x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n"
      << "  (:x1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v5 v5)\n" // uses region-defined v5 after the region
      << "  (return-void)\n)\n";
  return oss.str();
}

// `multiExitCfg(2)` where the hot exit `x0` may also jump into `cold_1`: the
// region grown from `cold_0` is entered a second time, at `cold_1`.
std::string multiExitSecondEntryCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold_0
      << mt::sputChain(body, "coldzero") << "  (if-eqz v0 :x0)\n"
      << "  (:cold_1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold_1
      << mt::sputChain(body, "coldone") << "  (goto :x1)\n"
      << "  (:x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (if-nez v0 :cold_1)\n" // the second way into the region
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (return-void)\n"
      << "  (:x1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// `multiExitCfg(2)` whose last cold block throws instead of going to `x1`. The
// region's exits are `x0` and the CFG's synthetic exit block that the `throw`
// leads to, which is no block control may land on.
std::string multiExitThrowCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold_0
      << mt::sputChain(body, "") << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold_1
      << mt::sputChain(body, "") << "  (const v1 0)\n"
      << "  (throw v1)\n"
      << "  (:x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// A method whose only exit is an uncaught `throw`: a hot loop that runs
// forever unless its cold path throws. Each branch tests its own parameter, so
// every block, the throw included, can run. `calculate_exit_block()` makes the
// throw block itself the method's exit, with no synthetic exit block. With
// `region_hot_loop_interior` on, the region grown from `cold_0` takes in the
// throw block and leaves at `hot_a` and `hot_b`.
std::string throwOnlyExitCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (load-param v1)\n  (load-param v2)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 0 (1.0 1.0))\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 1 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_a)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 2 (0.0 0.0))\n" // cold_0
      << mt::sputChain(body, "") << "  (if-eqz v1 :hot_a)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 3 (0.0 0.0))\n" // cold_1
      << mt::sputChain(body, "") << "  (if-nez v2 :hot_b)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 4 (0.0 0.0))\n" // the throw
      << "  (const v3 0)\n"
      << "  (throw v3)\n"
      << "  (:hot_a)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :loop)\n"
      << "  (:hot_b)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 6 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :loop)\n)\n";
  return oss.str();
}

// Two INDEPENDENT regions with several exits in one method, one after the
// other: both exits of region A go to `mid`, which branches into region B. Both
// regions are admitted and emitted in the same process_dex pass. Each split
// stores its own exit targets (`SplitMethod::m_region`'s `exits`, resolved by
// `resolve_live_exits`), and one emission must not corrupt the other's
// dispatch.
std::string twoMultiExitCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :ax0)\n" // hot -> ax0; fallthrough A_cold_0
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // A_cold_0
      << mt::sputChain(body, "") << "  (if-eqz v0 :ax0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // A_cold_1
      << mt::sputChain(body, "") << "  (goto :ax1)\n"
      << "  (:ax0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :mid)\n"
      << "  (:ax1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :mid)\n"
      << "  (:mid)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (if-eqz v0 :bx0)\n" // hot -> bx0; fallthrough B_cold_0
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 (0.0 0.0))\n" // B_cold_0
      << mt::sputChain(body, "") << "  (if-eqz v0 :bx0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 (0.0 0.0))\n" // B_cold_1
      << mt::sputChain(body, "") << "  (goto :bx1)\n"
      << "  (:bx0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 8 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :end)\n"
      << "  (:bx1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 9 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :end)\n"
      << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 10 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      // The rest of the method, which a suffix taking region B has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

bool main_has_opcode(const mt::SplitResult& res, IROpcode op) {
  return mt::hasOpcode(res.main_method, op);
}

// The host block that invokes `split`. Assertions on the call need it because
// `main_has_opcode` is too coarse: the fixtures put an `if-eqz` in the HOT
// ENTRY block, so a host-wide opcode search is satisfied by the fixture rather
// than by anything the splitter emitted. Expects exactly ONE invoke of `split`:
// with several, a caller asserting "the call dispatches with an if" would check
// only the first.
cfg::Block* launchpadOf(const mt::SplitResult& res, DexMethod* split) {
  auto* code = res.main_method->get_code();
  if (code == nullptr) {
    return nullptr;
  }
  cfg::Block* found = nullptr;
  size_t invokes = 0;
  for (auto* b : code->cfg().blocks()) {
    for (const auto& mie : ir_list::InstructionIterable(b)) {
      if (opcode::is_a_method_invoke(mie.insn->opcode()) &&
          mie.insn->get_method() == split) {
        ++invokes;
        if (found == nullptr) {
          found = b;
        }
      }
    }
  }
  EXPECT_EQ(invokes, 1u) << "expected exactly one launchpad for the split";
  return found;
}

// The cold code `code` holds: every block whose first source block is cold. For
// the fixtures below that is exactly the region, and nothing in it is still
// reached from the host, so it is the code the region evicts.
size_t coldCodeUnits(const std::string& code) {
  auto ir = assembler::ircode_from_string(code);
  ir->build_cfg();
  size_t units = 0;
  for (auto* b : ir->cfg().blocks()) {
    const auto* sb = source_blocks::get_first_source_block(b);
    if (sb != nullptr && sb->get_val(0).value_or(0) == 0) {
      units += b->estimate_code_units();
    }
  }
  return units;
}

} // namespace

class MethodSplitterRegionMultiExitTest : public RedexTest {};

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_FlagOffEmitsNothing) {
  // With the flag off only the single-exit path runs, and it finds no common
  // continuation: the two exits reach different returns, so the only
  // post-dominator is the CFG's synthetic exit block. No region is emitted.
  auto c = mt::without({"region_multiple_exits"});
  auto res = mt::runSplitter("(I)V", multiExitCfg(2, 20), c);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_TwoExitAdmitted) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(2, 20), multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.stats.region_multi_exit_candidates, 1u);
  EXPECT_EQ(res.stats.region_multi_exit_emitted, 1u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_ThreeExitAdmitted) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(3, 20), multiExitConfig());
  EXPECT_EQ(res.region_splits.size(), 1u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_ExitCapRejectsAboveMax) {
  // With max_region_exits=2 the 3-exit region is over the cap, and the
  // single-exit path finds no common continuation (the only post-dominator is
  // the CFG's synthetic exit block), so nothing is emitted. With
  // max_region_exits=3 the same shape IS admitted.
  auto capped = multiExitConfig();
  capped.max_region_exits = 2;
  auto res_capped = mt::runSplitter("(I)V", multiExitCfg(3, 20), capped);
  EXPECT_EQ(res_capped.region_splits.size(), 0u);
  EXPECT_EQ(res_capped.stats.region_multi_exit_refused_too_many_exits, 1u);
  auto res_ok = mt::runSplitter("(I)V", multiExitCfg(3, 20), multiExitConfig());
  EXPECT_EQ(res_ok.region_splits.size(), 1u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_RejectsLiveOutAcrossExits) {
  // A split with several exits cannot return a value the region defines, so
  // discovery declines a region with a value live at an exit. The single-exit
  // path finds no common continuation either, so the region is refused for
  // that.
  auto res =
      mt::runSplitter("(I)V", multiExitLiveOutCfg(20), mt::regionTestConfig());
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Discovery_NoRejoin], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_multi_exit_refused_live_out, 1u);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_LeavesOutASecondEntry) {
  // `x0` jumps into `cold_1`, a second way into what `cold_0` reaches. The
  // region shrinks to `cold_0` alone, which leaves to `x0` and to `cold_1`;
  // `cold_1` is the head of a region of its own.
  auto res =
      mt::runSplitter("(I)V", multiExitSecondEntryCfg(20), multiExitConfig());
  EXPECT_EQ(res.stats.region_multi_exit_emitted, 1u)
      << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 2u) << mt::describeSelection(res);
  // The split that returns the exit index holds `cold_0` only.
  DexMethod* multi = nullptr;
  DexMethod* single = nullptr;
  for (auto* split : res.region_splits) {
    (split->get_proto()->get_rtype() == type::_int() ? multi : single) = split;
  }
  ASSERT_NE(multi, nullptr);
  ASSERT_NE(single, nullptr);
  EXPECT_EQ(mt::countFieldRefs(multi, "coldzero"), 20u);
  EXPECT_EQ(mt::countFieldRefs(multi, "coldone"), 0u);
  EXPECT_EQ(mt::countFieldRefs(single, "coldone"), 20u);
  EXPECT_EQ(mt::countFieldRefs(single, "coldzero"), 0u);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_RejectsTheGhostExit) {
  // The CFG's synthetic exit block does not survive a cfg rebuild, so the call
  // block could not dispatch to it.
  auto res = mt::runSplitter("(I)V", multiExitThrowCfg(20), multiExitConfig());
  EXPECT_EQ(res.stats.region_multi_exit_refused_illegal_exit, 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_multi_exit_candidates, 0u);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// The throw moves into the split, which throws where the method did. The
// split's exit block is not the host's throw block: the split also returns.
TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_TakesInTheOnlyExitThrow) {
  auto cfg = multiExitConfig();
  cfg.region_hot_loop_interior = true;
  auto res = mt::runSplitter("(III)V", throwOnlyExitCfg(20), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_TRUE(mt::hasOpcode(split, OPCODE_THROW)) << show(split->get_code());
  EXPECT_EQ(split->get_code()->cfg().exit_block(), nullptr)
      << show(split->get_code()->cfg());
  EXPECT_EQ(mt::allocatedTypeCheckFailure(split), "");
  EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_SplitReturnsIntSelector) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(2, 20), multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_int());
  // The split's return blocks: `const sel; return sel` at each exit.
  EXPECT_TRUE(mt::hasOpcode(split, OPCODE_RETURN));
  EXPECT_TRUE(mt::hasOpcode(split, OPCODE_CONST));
}

// Each return block that returns an exit index must carry its OWN position,
// cloned from the cold block whose exit it replaces: 200 for cold_0's exit, 300
// for cold_1's. These blocks are branch targets, not fallthroughs, so nothing
// else would attribute them. Without their own, after linearization the
// `return` would report the line of whichever block the layout happened to
// place before it.
TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_SelectorReturnsReportTheirExitLines) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (.pos:dbg_0 \"LFoo;.bar:(I)V\" \"Foo.java\" 100)\n"
      << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << "  (.pos:dbg_1 \"LFoo;.bar:(I)V\" \"Foo.java\" 200)\n"
      << mt::sputChain(20, "") << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << "  (.pos:dbg_2 \"LFoo;.bar:(I)V\" \"Foo.java\" 300)\n"
      << mt::sputChain(20, "") << "  (goto :x1)\n"
      << "  (:x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (.pos:dbg_3 \"LFoo;.bar:(I)V\" \"Foo.java\" 400)\n"
      << "  (add-int v0 v0 v0)\n  (return-void)\n"
      << "  (:x1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (.pos:dbg_4 \"LFoo;.bar:(I)V\" \"Foo.java\" 500)\n"
      << "  (add-int v0 v0 v0)\n  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto& scfg = res.region_splits.front()->get_code()->cfg();

  std::vector<uint32_t> lines;
  for (auto* b : scfg.blocks()) {
    auto last = b->get_last_insn();
    if (last == b->end() || last->insn->opcode() != OPCODE_RETURN) {
      continue;
    }
    DexPosition* own = nullptr;
    for (auto& mie : *b) {
      if (mie.type == MFLOW_POSITION) {
        own = mie.pos.get();
        break;
      }
    }
    ASSERT_NE(own, nullptr)
        << "selector return block carries no DexPosition of its own";
    EXPECT_NE(own->file, nullptr);
    EXPECT_NE(source_blocks::get_first_source_block(b), nullptr)
        << "selector return block carries no SourceBlock";
    lines.push_back(own->line);
  }
  std::sort(lines.begin(), lines.end());
  EXPECT_EQ(lines, (std::vector<uint32_t>{200, 300}));
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_TwoExitLaunchpadUsesIf) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(2, 20), multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  // Hot side: move-result of the exit index + an `if` dispatch (2 exits), no
  // switch.
  EXPECT_TRUE(main_has_opcode(res, OPCODE_MOVE_RESULT));
  // The fixture's hot entry block holds an `if` of its own, so check the
  // terminator of the block that invokes the split.
  auto* lp = launchpadOf(res, res.region_splits.front());
  ASSERT_NE(lp, nullptr) << "no host block invokes the split";
  auto last = lp->get_last_insn();
  ASSERT_NE(last, lp->end()) << "launchpad block is empty";
  EXPECT_TRUE(opcode::is_a_conditional_branch(last->insn->opcode()))
      << "launchpad does not dispatch with a conditional branch: "
      << show(last->insn);
  EXPECT_FALSE(main_has_opcode(res, OPCODE_SWITCH));
}

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_ThreeExitLaunchpadUsesSwitch) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(3, 20), multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  // Hot side: move-result of the exit index + a `switch` dispatch (>=3 exits).
  EXPECT_TRUE(main_has_opcode(res, OPCODE_MOVE_RESULT));
  EXPECT_TRUE(main_has_opcode(res, OPCODE_SWITCH));
}

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_EmissionIsRegionAndNeverHot) {
  auto res = mt::runSplitter("(I)V", multiExitCfg(2, 20), multiExitConfig());
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_TwoRegionsInOneMethod) {
  // Both regions in the same method are emitted; the list of exit targets each
  // split stores keeps each call's dispatch correct. A clean run also means
  // every split passed the IRTypeChecker run before emission.
  auto res =
      mt::runSplitter("(I)V", twoMultiExitCfg(20), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 2u);
}

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_TwoRegionsDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", twoMultiExitCfg(20), mt::regionTestConfig(),
                           prefix);
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", multiExitCfg(3, 20), multiExitConfig(),
                           prefix);
  });
  EXPECT_TRUE(ok);
}

// The host keeps the blocks the call block dispatches back to. A region's
// continuations are its exit targets, and here x_1 and x_2 are reached ONLY
// through the cold chain -- no path bypasses it. Splitting cuts the edges INTO
// the region, so a walk of the remaining code rooted at the method entry alone
// cannot see them and counts them as evicted: code the model credits as saved
// while the dispatch keeps it alive. The region is credited with its own cold
// blocks and nothing more. This is the several-exit version of the single-exit
// case, and the only case where leaving the exit targets out of the walk's
// roots changes the outcome.
TEST_F(MethodSplitterRegionMultiExitTest, MultiExit_ExitsStayInHost) {
  const auto code = multiExitSizedExitsCfg(/*n_exits=*/3, /*body=*/40,
                                           /*exit_body=*/200);
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::splitSignature(res);
  EXPECT_EQ(res.stats.region_emitted_predicted_saved,
            static_cast<int64_t>(coldCodeUnits(code)))
      << "the exit targets are being counted as evicted when the launchpad "
         "dispatches back to them";
}

namespace {

// The net saving the cost model computes for the one region in `code` under
// `cfg`. Every term is a whole number of code units, so with an integral OAT
// weight the net is too.
int64_t regionNetSaving(const std::string& code,
                        const method_splitting_impl::Config& cfg) {
  auto terms =
      mt::firstNetSaving(mt::runSplitter("(I)V", code, cfg, "LNetSaving"));
  EXPECT_TRUE(terms.has_value()) << "the region was never evaluated";
  return terms ? static_cast<int64_t>(std::llround(terms->net)) : 0;
}

// The dex code units of the call block, with a switch's payload sized the way
// the dex format lays it out: a packed table for contiguous keys, a sparse one
// otherwise.
size_t launchpadCodeUnits(cfg::Block* lp) {
  size_t units = 0;
  for (const auto& mie : ir_list::InstructionIterable(lp)) {
    if (mie.insn->opcode() != OPCODE_SWITCH) {
      units += mie.insn->size();
      continue;
    }
    std::vector<int32_t> keys;
    for (const auto* e : lp->succs()) {
      if (e->type() == cfg::EDGE_BRANCH) {
        keys.push_back(*e->case_key());
      }
    }
    std::sort(keys.begin(), keys.end());
    const bool packed =
        keys.back() - keys.front() + 1 == static_cast<int32_t>(keys.size());
    units += 3 + (packed ? 4 + 2 * keys.size() : 2 + 4 * keys.size());
  }
  return units;
}

} // namespace

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_ChargesTheEmittedSwitchLaunchpad) {
  // A 3-exit region dispatches on the returned exit index with a `switch` and
  // the switch's payload, both in the compiled host. The hot-side cost the
  // model charges must be what the call block emits.
  const auto code = multiExitCfg(3, 20);
  auto res = mt::runSplitter("(I)V", code, multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* lp = launchpadOf(res, res.region_splits.front());
  ASSERT_NE(lp, nullptr);
  const size_t emitted = launchpadCodeUnits(lp);

  // net(W) = W * (SAVED - ADDED_ccuc) - dex_added, so two weights one apart
  // give SAVED - ADDED_ccuc, and SAVED is the cold code.
  auto at_weight = [&](float w) {
    auto cfg = multiExitConfig();
    cfg.net_oat_weight = w;
    return regionNetSaving(code, cfg);
  };
  const int64_t added_ccuc =
      static_cast<int64_t>(coldCodeUnits(code)) - (at_weight(2) - at_weight(1));
  EXPECT_EQ(added_ccuc, static_cast<int64_t>(emitted));

  // The call block ends in the switch on the exit index, so the equality above
  // shows that the switch and its payload are charged as emitted.
  auto last = lp->get_last_insn();
  ASSERT_NE(last, lp->end());
  EXPECT_EQ(last->insn->opcode(), OPCODE_SWITCH);
}

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_ChargesOneSelectorReturnPerReturnBlock) {
  // Each block that leaves the region gets one `const sel; return sel` block
  // for each exit it leaves to, sel being that exit's index, and that is what
  // is charged. The passes after this one may fold the blocks for one exit;
  // the charge does not predict them.
  const auto three_edges = multiExitCfg(3, 20);
  const std::string last_goto = "  (goto :x2)\n";
  const auto at = three_edges.find(last_goto);
  ASSERT_NE(at, std::string::npos);
  // A second block leaving to x1.
  auto branch_edge = three_edges;
  branch_edge.insert(at, "  (if-nez v0 :x1)\n");
  // A second block leaving to x2, a cold block placed after the exits.
  auto goto_edge = three_edges;
  goto_edge.insert(at, "  (if-nez v0 :g)\n");
  goto_edge.insert(goto_edge.rfind(')'),
                   "  (:g)\n  (.src_block \"LFoo;.bar:(I)V\" 9 (0.0 0.0))\n" +
                       mt::sputChain(5, "") + "  (goto :x2)\n");

  // The region's whole dex growth: the split's metadata and its one load-param;
  // in the host, `invoke; move-result`, the switch on the exit index over 0..1
  // with its payload, and the `goto` back; and the `const sel; return sel`
  // blocks.
  const auto cfg = multiExitConfig();
  instruction_lowering::CaseKeysExtentBuilder dispatch_keys;
  dispatch_keys.insert(0);
  dispatch_keys.insert(1);
  const size_t wrapper =
      cfg.net_cu_method_metadata + cfg.net_cu_load_param +
      msi::opcode_code_units(OPCODE_INVOKE_STATIC) +
      msi::opcode_code_units(OPCODE_MOVE_RESULT) +
      msi::switch_dispatch_code_units(dispatch_keys, /*selector_live=*/true) +
      msi::opcode_code_units(OPCODE_GOTO);
  const std::vector<std::pair<std::string, std::vector<int64_t>>> rows{
      {three_edges, {0, 1, 2}},
      {branch_edge, {0, 1, 1, 2}},
      {goto_edge, {0, 1, 2, 2}},
  };
  for (const auto& [code, selectors] : rows) {
    auto res = mt::runSplitter("(I)V", code, cfg);
    ASSERT_EQ(res.region_splits.size(), 1u) << code;
    auto* split = res.region_splits.front();
    EXPECT_EQ(mt::countReturns(split), selectors.size()) << code;
    EXPECT_EQ(mt::countReturnsAfterCleanup(split), 3u) << code;
    size_t selector_returns = 0;
    for (const auto sel : selectors) {
      selector_returns +=
          instruction_lowering::const_code_units(OPCODE_CONST, sel) +
          msi::opcode_code_units(OPCODE_RETURN);
    }
    const auto terms = mt::firstNetSaving(mt::runSplitter("(I)V", code, cfg));
    ASSERT_TRUE(terms.has_value()) << code;
    EXPECT_EQ(terms->dex_added,
              static_cast<int64_t>(wrapper + selector_returns))
        << code;
  }
}

namespace {

// A cold chain with `n_exits` exits, each taken for its own value of the
// parameter p: cold_i leaves to x_i when p == i, and the last cold block leaves
// to the last exit for every larger p. Each exit writes its own field, which
// names it.
std::string paramSelectedExitsCfg(size_t n_exits, size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-ltz v0 :x0)\n";
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body, "cold" + std::to_string(i));
    if (i + 1 < n_exits) {
      oss << "  (add-int/lit v1 v0 -" << i << ")\n"
          << "  (if-eqz v1 :x" << i << ")\n";
    } else {
      oss << "  (goto :x" << i << ")\n";
    }
  }
  for (size_t i = 0; i < n_exits; ++i) {
    oss << "  (:x" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (1 + n_exits + i)
        << " (1.0 1.0))\n"
        << mt::sputChain(1, "exit" + std::to_string(i)) << "  (return-void)\n";
  }
  oss << ")\n";
  return oss.str();
}

} // namespace

namespace {

// Whether `b` writes a field named `<marker>_<i>`.
bool writesMarker(cfg::Block* b, const std::string& marker) {
  for (const auto& mie : ir_list::InstructionIterable(b)) {
    if (mie.insn->has_field() &&
        mie.insn->get_field()->get_name()->str().starts_with(marker + "_")) {
      return true;
    }
  }
  return false;
}

// Whether `b` writes a field named `<marker>_<i>`, itself or in a method with
// code it calls: an exit block can have gone into a suffix split of its own.
bool reachesMarker(cfg::Block* b, const std::string& marker) {
  if (writesMarker(b, marker)) {
    return true;
  }
  for (const auto& mie : ir_list::InstructionIterable(b)) {
    if (!mie.insn->has_method()) {
      continue;
    }
    auto* callee = mie.insn->get_method()->as_def();
    if (callee == nullptr || callee->get_code() == nullptr) {
      continue;
    }
    for (auto* cb : callee->get_code()->cfg().blocks()) {
      if (writesMarker(cb, marker)) {
        return true;
      }
    }
  }
  return false;
}

// The first block of `m` that writes a field named `<marker>_<i>`.
cfg::Block* blockWritingMarker(DexMethod* m, const std::string& marker) {
  for (auto* b : m->get_code()->cfg().blocks()) {
    if (writesMarker(b, marker)) {
      return b;
    }
  }
  return nullptr;
}

// The exit index the split returns when control leaves the cold block `from` by
// `edge_type`: the literal its return block puts in the result register.
std::optional<int64_t> returnedSelector(cfg::ControlFlowGraph& cfg,
                                        cfg::Block* from,
                                        cfg::EdgeType edge_type) {
  auto* e = cfg.get_succ_edge_of_type(from, edge_type);
  if (e == nullptr) {
    return std::nullopt;
  }
  auto* ret = e->target();
  auto last = ret->get_last_insn();
  if (last == ret->end() || !opcode::is_a_return(last->insn->opcode()) ||
      last->insn->srcs_size() != 1) {
    return std::nullopt;
  }
  std::optional<int64_t> literal;
  for (const auto& mie : ir_list::InstructionIterable(ret)) {
    if (mie.insn->has_dest() && mie.insn->dest() == last->insn->src(0)) {
      literal = opcode::is_a_literal_const(mie.insn->opcode())
                    ? std::optional<int64_t>(mie.insn->get_literal())
                    : std::nullopt;
    }
  }
  return literal;
}

// Where the call block sends control when `split` returns `selector`: follows
// the dispatch on its `move-result` register through `if-eqz`, `if-nez`,
// `switch` and blocks that only go on, to the first block that does something
// else.
cfg::Block* dispatchTarget(DexMethod* host,
                           const DexMethod* split,
                           int64_t selector) {
  auto& cfg = host->get_code()->cfg();
  for (auto* b : cfg.blocks()) {
    auto ii = ir_list::InstructionIterable(b);
    for (auto it = ii.begin(); it != ii.end(); ++it) {
      if (!it->insn->has_method() || it->insn->get_method() != split) {
        continue;
      }
      auto next = std::next(it);
      if (next == ii.end() || !opcode::is_move_result(next->insn->opcode())) {
        return nullptr;
      }
      const reg_t sel = next->insn->dest();
      auto* cur = b;
      // A block seen twice means the dispatch loops without reaching a
      // target.
      UnorderedSet<cfg::Block*> seen;
      while (seen.insert(cur).second) {
        auto last = cur->get_last_insn();
        const auto* insn = last == cur->end() ? nullptr : last->insn;
        cfg::Edge* taken = nullptr;
        if (insn != nullptr && opcode::is_switch(insn->opcode()) &&
            insn->src(0) == sel) {
          for (auto* e : cur->succs()) {
            if (e->case_key() && *e->case_key() == selector) {
              taken = e;
            }
          }
          if (taken == nullptr) {
            taken = cfg.get_succ_edge_of_type(cur, cfg::EDGE_GOTO);
          }
        } else if (insn != nullptr &&
                   (insn->opcode() == OPCODE_IF_EQZ ||
                    insn->opcode() == OPCODE_IF_NEZ) &&
                   insn->src(0) == sel) {
          const bool branch =
              (insn->opcode() == OPCODE_IF_EQZ) == (selector == 0);
          taken = cfg.get_succ_edge_of_type(cur, branch ? cfg::EDGE_BRANCH
                                                        : cfg::EDGE_GOTO);
        } else if ((cur == b || cur->get_first_insn() == cur->end()) &&
                   cur->succs().size() == 1 &&
                   cur->succs().front()->type() == cfg::EDGE_GOTO) {
          // The call block's own goto, or a block that only goes on.
          taken = cur->succs().front();
        } else {
          return cur;
        }
        if (taken == nullptr) {
          return nullptr;
        }
        cur = taken->target();
      }
      return nullptr;
    }
  }
  return nullptr;
}

} // namespace

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_EachSelectorValueReachesItsOwnExit) {
  // The split returns the index of the exit it left by and the call block
  // dispatches on it, two exits with an `if` and three with a `switch`. For
  // every exit, the index the split returns on its way out to that exit must be
  // the one the call block sends to the same exit.
  for (size_t n_exits : {2u, 3u}) {
    auto res = mt::runSplitter("(I)V", paramSelectedExitsCfg(n_exits, 20),
                               multiExitConfig());
    ASSERT_EQ(res.region_splits.size(), 1u) << n_exits << " exits";
    auto* split = res.region_splits.front();
    for (size_t i = 0; i < n_exits; ++i) {
      auto* cold = blockWritingMarker(split, "cold" + std::to_string(i));
      ASSERT_NE(cold, nullptr) << n_exits << " exits, exit " << i;
      // Each cold block but the last branches to its exit; the last reaches
      // its exit by `goto`.
      auto selector =
          returnedSelector(split->get_code()->cfg(), cold,
                           i + 1 < n_exits ? cfg::EDGE_BRANCH : cfg::EDGE_GOTO);
      ASSERT_TRUE(selector.has_value()) << n_exits << " exits, exit " << i;
      auto* target = dispatchTarget(res.main_method, split, *selector);
      ASSERT_NE(target, nullptr)
          << n_exits << " exits, selector " << *selector << "\n"
          << show(res.main_method->get_code()->cfg());
      EXPECT_TRUE(reachesMarker(target, "exit" + std::to_string(i)))
          << n_exits << " exits, selector " << *selector << " reaches B"
          << target->id() << ", not exit " << i << "\n"
          << show(res.main_method->get_code()->cfg());
    }
  }
}

// The region writes the wide pair v4/v5 only on its way to exit x1, while exit
// x0 reads the narrow v5 the host set. Liveness names a wide value by its low
// register, and the region's only definition names v4, which neither exit
// reads. So no register the region writes is live at an exit, and nothing
// outlives the region.
TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_WideHighHalfLiveAtAnotherExitIsNoLiveOut) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (const v5 7)\n"
      << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold_0
      << mt::sputChain(20, "") << "  (if-eqz v0 :x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold_1
      << mt::sputChain(20, "") << "  (const-wide v4 9)\n"
      << "  (sput-wide v4 \"LFoo;.w:J\")\n"
      << "  (goto :x1)\n"
      << "  (:x0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (sput v5 \"LFoo;.n:I\")\n"
      << "  (return-void)\n"
      << "  (:x1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  // This checks discovery only: a suffix of the cold tail may still take the
  // cold code instead.
  EXPECT_EQ(mt::admittedSeeds(res), 1u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// Two exits: the region writes v1 only on the path to the exit that never reads
// it, and the host's own v1 is what the other exit reads. No value the region
// defines reaches the exit where it is live, so the exit index is the region's
// only result and the region splits.
TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_IgnoresADefinitionThatLeavesForTheOtherExit) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v1 5)\n"
      << mt::sizedChain(4 * mt::kRealisticCodeUnits, "hf", "v1")
      << "  (if-eqz v0 :join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(4 * mt::kRealisticCodeUnits, "seed", "v0")
      << "  (if-eqz v0 :towardb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << "  (const v1 7)\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "towarda", "v0")
      << "  (goto :exa)\n"
      << "  (:towardb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kRealisticCodeUnits, "pathb", "v0")
      << "  (goto :exb)\n"
      << "  (:exa)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hxa", "v0") << "  (return-void)\n"
      << "  (:join)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(40, "hj", "v0") << "  (:exb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.readsv1:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  // No suffix competes for the cold code.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<size_t>::max();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u)
      << mt::describeSeeds(res) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_int())
      << "not a selector-return split";
  EXPECT_GT(mt::countFieldRefs(split, "towarda"), 0u);
  EXPECT_GT(mt::countFieldRefs(split, "pathb"), 0u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(split), "");
}

namespace {
// hot -> cold1 -> P -> {hot xa | hot xb}. P is one cold `if` on the parameter
// v1. The single-exit region {cold1} has P as its continuation and returns
// void. The region {cold1, P} with two exits also moves P's `if`, but it adds
// an exit index constant per exit, an int return, the call block's
// `move-result` and its own `if` on the index, and v1 as an argument.
std::string coldJoinBeforeHotExitsCfg(size_t body) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :xa)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 1 (0.0 0.0))\n" // cold1
      << mt::sputChain(body, "pre") << "  (goto :p)\n"
      << "  (:p)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 2 (0.0 0.0))\n" // P
      << "  (if-eqz v1 :xa)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 3 (1.0 1.0))\n" // xb
      << "  (add-int v0 v0 v0)\n"
      << mt::hotContinuation(4 * mt::kRealisticCodeUnits) << "  (return-void)\n"
      << "  (:xa)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v1 v1)\n"
      << mt::hotContinuation(4 * mt::kRealisticCodeUnits)
      << "  (return-void)\n)\n";
  return oss.str();
}
} // namespace

TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_CompetesWithTheSingleExitRegion) {
  // Both regions are candidates. The single-exit one saves more and splits.
  auto res = mt::runSplitter("(II)V", coldJoinBeforeHotExitsCfg(30),
                             multiExitConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_void())
      << "the selector-return region displaced the single-exit region";
  EXPECT_EQ(res.stats.region_multi_exit_candidates, 1u);
  EXPECT_EQ(res.stats.region_multi_exit_emitted, 0u);
  EXPECT_GT(mt::countFieldRefs(split, "pre"), 0u);
}

namespace {

// A hot entry branches to a cold block that ends in a switch, or to the hot
// block `j`. The switch's default falls through to `j`, and its two cases go to
// cold blocks that return. The cold block is a region whose three exits are `j`
// and both cases, and a suffix split can take `j` and one case, editing the
// same switch.
std::string switchWithExitingCasesCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :j)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "seed") << "  (switch v0 (:e1 :e2))\n"
      << "  (:j)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << "  (:e1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(8, "ea") << "  (return-void)\n"
      << "  (:e2 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(8, "eb") << "  (return-void)\n)\n";
  return oss.str();
}

// The methods that code reachable from the entry of `m` invokes.
UnorderedSet<const DexMethodRef*> invokedFromEntry(DexMethod* m) {
  auto& cfg = m->get_code()->cfg();
  UnorderedSet<const DexMethodRef*> out;
  UnorderedSet<cfg::Block*> seen{cfg.entry_block()};
  std::vector<cfg::Block*> work{cfg.entry_block()};
  while (!work.empty()) {
    auto* b = work.back();
    work.pop_back();
    for (const auto& mie : InstructionIterable(b)) {
      if (opcode::is_a_method_invoke(mie.insn->opcode())) {
        out.insert(mie.insn->get_method());
      }
    }
    for (const auto* e : b->succs()) {
      if (seen.insert(e->target()).second) {
        work.push_back(e->target());
      }
    }
  }
  return out;
}

} // namespace

// A region with several exits can hold a switch whose cases all leave it, and
// a suffix split of several of those cases edits the same switch in the host.
// Only one of the two is kept. Kept together, the one emitted second would
// edit a switch the host no longer reaches, leaving its split without a
// caller, or find the region's exits redirected.
TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_RegionAndASwitchSplitOfItsSwitchAreNotBothKept) {
  auto res =
      mt::runSplitter("(I)V", switchWithExitingCasesCfg(), multiExitConfig());
  const auto regions = mt::evaluationsOf(res, msi::SplitKind::Region);
  const auto suffixes = mt::evaluationsOf(res, msi::SplitKind::Suffix);
  ASSERT_EQ(regions.size(), 1u) << mt::describeSelection(res);
  const auto group =
      std::find_if(suffixes.begin(), suffixes.end(),
                   [](const auto& e) { return e.heads.size() > 1; });
  ASSERT_NE(group, suffixes.end())
      << "no switch split was a candidate" << mt::describeSelection(res);
  EXPECT_EQ(regions.front().fate, msi::CandidateFate::Emitted);
  EXPECT_EQ(group->fate, msi::CandidateFate::Selection_Displaced);
  const auto called = invokedFromEntry(res.main_method);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (const auto& splits : {res.region_splits, res.suffix_splits}) {
    for (auto* m : splits) {
      EXPECT_TRUE(called.contains(m)) << show(m) << " has no caller";
      EXPECT_EQ(mt::typeCheckFailure(m), "") << show(m);
    }
  }
}

namespace {

// The cold block that ends in the switch is the region again, but every case is
// a cold block that returns, so the switch split takes cold code and is ranked
// by its net saving. `:e1` reads registers the entry defines, which keeps the
// suffixes that reach it over the argument limit; the switch split of the
// default and `:e2` and the region read only `v0`.
std::string switchSplitOutranksTheRegionCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v1 1)\n  (const v2 2)\n  (const v3 3)\n  (const v4 4)\n"
      << "  (if-eqz v0 :hot)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(10, "seed") << "  (switch v0 (:e1 :e2))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "ed") << "  (return-void)\n"
      << "  (:e1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(2, "ea1", "v1") << mt::sputChain(2, "ea2", "v2")
      << mt::sputChain(2, "ea3", "v3") << mt::sputChain(2, "ea4", "v4")
      << "  (return-void)\n"
      << "  (:e2 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "eb") << "  (return-void)\n"
      << "  (:hot)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

// The same conflict with the ranks the other way around: the switch split,
// ranked by its net saving under the cold net-saving check, saves more than the
// region and displaces it.
TEST_F(MethodSplitterRegionMultiExitTest,
       MultiExit_ASwitchSplitDisplacesTheRegionHoldingItsSwitch) {
  auto cfg = mt::regionTestConfig();
  cfg.max_live_in = 2;
  cfg.suffix_net_gate_cold = true;
  cfg.min_cold_split_size = 1000;
  auto res = mt::runSplitter("(I)V", switchSplitOutranksTheRegionCfg(), cfg);
  const auto regions = mt::evaluationsOf(res, msi::SplitKind::Region);
  const auto suffixes = mt::evaluationsOf(res, msi::SplitKind::Suffix);
  ASSERT_EQ(regions.size(), 1u) << mt::describeSelection(res);
  const auto group =
      std::find_if(suffixes.begin(), suffixes.end(),
                   [](const auto& e) { return e.heads.size() > 1; });
  ASSERT_NE(group, suffixes.end())
      << "no switch split was a candidate" << mt::describeSelection(res);
  ASSERT_TRUE(regions.front().terms.has_value());
  ASSERT_TRUE(group->terms.has_value());
  EXPECT_GT(group->terms->net, regions.front().terms->net);
  EXPECT_EQ(group->fate, msi::CandidateFate::Emitted);
  EXPECT_EQ(regions.front().fate, msi::CandidateFate::Selection_Displaced);
  EXPECT_TRUE(res.region_splits.empty());
  const auto called = invokedFromEntry(res.main_method);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (auto* m : res.suffix_splits) {
    EXPECT_TRUE(called.contains(m)) << show(m) << " has no caller";
    EXPECT_EQ(mt::typeCheckFailure(m), "") << show(m);
  }
}
