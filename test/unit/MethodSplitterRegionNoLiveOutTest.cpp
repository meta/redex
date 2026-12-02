/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Tests of cold regions that return no value.

#include <gtest/gtest.h>

#include <algorithm>
#include <compare>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <regex>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "ControlFlow.h"
#include "Creators.h"
#include "Debug.h"
#include "DexClass.h"
#include "DexPosition.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodClosures.h"
#include "MethodSplitterTestFixture.h"
#include "MethodSplittingStats.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "SplitNetSaving.h"
#include "SplittableClosures.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

namespace {

using mt::countFieldRefs;

// hot -> cold1(branch) -> {cold2a | cold2b} -> cold3(cold join) ->
// `hot_rejoin`. The two arms of cold1 meet again at cold3, the first block
// every path from cold1 reaches. cold3 is cold too, so the region goes past it,
// ends at `hot_rejoin`, and takes cold3 with the rest. A region's head must be
// a cold block with a hot predecessor; only cold1 has one, so every region
// found here has cold1 as its head. Each cold block writes its own marker
// fields.
std::string farthestBoundaryCfg(size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb1") << "  (if-eqz v0 :cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2a") << "  (goto :cold3)\n"
      << "  (:cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2b") << "  (goto :cold3)\n"
      << "  (:cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb3") << "  (goto :hot_rejoin)\n"
      << "  (:hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// `farthestBoundaryCfg` where cold3 also loads `System.out` into v1, which
// hot_rejoin reads:
//
//   PrintStream out = System.out;
//   if (rare) {                            // cold1
//     if (other) { a(); } else { b(); }    // cold2a, cold2b
//     out = System.out;                    // cold3
//   }
//   out.hashCode();                        // hot_rejoin
//
// Ending at hot_rejoin, the region returns `out`. Ending at cold3, it returns
// nothing.
std::string farthestBoundaryObjectCfg(size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (sget-object \"Ljava/lang/System;.out:Ljava/io/PrintStream;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb1") << "  (if-eqz v0 :cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2a") << "  (goto :cold3)\n"
      << "  (:cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2b") << "  (goto :cold3)\n"
      << "  (:cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb3")
      << "  (sget-object \"Ljava/lang/System;.out:Ljava/io/PrintStream;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (goto :hot_rejoin)\n"
      << "  (:hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (invoke-virtual (v1) \"Ljava/lang/Object;.hashCode:()I\")\n"
      << "  (move-result v2)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// A switch whose cold cases form a switch group, where `:case1` also has a
// second predecessor that is not the switch. Emission redirects only the
// switch's edges into the grouped cases, so `:case1` stays reachable in the
// host while the split also holds a copy of it: it is duplicated, not moved
// out.
std::string switchFanExternalPredCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(24, "zzH") << "  (if-eqz v0 :ext)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (goto :rejoin)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(8, "zzA")
      << "  (goto :rejoin)\n"
      // `:ext` has no terminator, so it FALLS THROUGH into `:case1`, giving
      // that case head a second predecessor whose edge does not originate at
      // the switch. A `goto :case1` cannot be used: the IR assembler refuses a
      // label that is both a switch-case target and a branch target.
      << "  (:ext)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << mt::sputChain(1, "zzX") << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (0.0 0.0))\n"
      << mt::sputChain(20, "zzB") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n  (return-void)\n)\n";
  return oss.str();
}

// A hot switch on v0 with `n_cases` cold cases (each `body_instrs` sputs) that
// all `goto` one shared hot continuation. Each case alone is a region that
// returns no value, entered from the switch; `region_aggregation` puts the
// cases that share both the switch and the continuation into one switch group.
std::string switchFanCfg(size_t n_cases, size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (switch v0 (";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << ":case" << i << (i + 1 < n_cases ? " " : "");
  }
  oss << "))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :rejoin)\n";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "fan" + std::to_string(i))
        << "  (goto :rejoin)\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + n_cases) << " (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

cfg::Block* findSwitchBlock(DexMethod* method) {
  for (auto* b : method->get_code()->cfg().blocks()) {
    auto last = b->get_last_insn();
    if (last != b->end() && opcode::is_switch(last->insn->opcode())) {
      return b;
    }
  }
  return nullptr;
}

std::vector<std::optional<int32_t>> rawSwitchKeys(cfg::Block* block) {
  std::vector<std::optional<int32_t>> keys;
  for (auto* e : block->succs()) {
    keys.push_back(e->case_key());
  }
  return keys;
}

bool hasAggregateMarkers(const mt::SplitResult& res,
                         std::string_view first,
                         std::string_view second) {
  for (auto* split : res.region_splits) {
    if (countFieldRefs(split, first) != 0u &&
        countFieldRefs(split, second) != 0u) {
      return true;
    }
  }
  return false;
}

// Two cold cases form a switch group; the default and one case stay hot and are
// dropped from the copy of the switch in the split. Varying the grouped keys
// moves that copy between a packed and a sparse payload without changing how
// much code the switch group takes.
std::string prunedSwitchFanCfg(int32_t first_key,
                               int32_t second_key,
                               int32_t ungrouped_key) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "prunedHot")
      << "  (switch v0 (:cold_a :cold_b :hot_case))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :rejoin)\n"
      << "  (:cold_a " << first_key << ")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(20, "prunedA") << "  (goto :rejoin)\n"
      << "  (:cold_b " << second_key << ")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(20, "prunedB") << "  (goto :rejoin)\n"
      << "  (:hot_case " << ungrouped_key << ")\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      // The rest of the method, which a suffix taking a case has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

// The first grouped member has two edges leaving its two-block region: the
// branch edge from its head and the goto ending its fallthrough tail. The
// second member has one exit, and the ungrouped default is a fourth exit edge.
// The split gets four return blocks: the later passes fold them into one, then
// each of the three goto edges keeps a return of its own, and the branch edge
// shares one: three returns.
std::string twoExitMemberSwitchFanCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "returnHot") << "  (switch v0 (:cold_a :cold_b))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :rejoin)\n"
      << "  (:cold_a 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(10, "returnA") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(9, "returnATail") << "  (goto :rejoin)\n"
      << "  (:cold_b 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(20, "returnB") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      // The rest of the method, which a suffix taking a case has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

// Both cold cases are also reached from hot code that falls through into them,
// not only from the switch. A split of both cases together therefore copies
// every block it takes, even though each case alone is still a valid region.
std::string allDuplicatedSwitchFanCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (load-param v1)\n"
      << "  (load-param v2)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "dupHot") << "  (if-eqz v1 :ext0)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 1 (1.0 1.0))\n"
      << "  (if-eqz v2 :ext1)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 2 (1.0 1.0))\n"
      << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 3 (1.0 1.0))\n"
      << "  (goto :rejoin)\n"
      << "  (:ext0)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 4 (1.0 1.0))\n"
      << mt::sputChain(1, "ext0") << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 5 (0.0 0.0))\n"
      << mt::sputChain(20, "fan0") << "  (goto :rejoin)\n"
      << "  (:ext1)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 6 (1.0 1.0))\n"
      << mt::sputChain(1, "ext1") << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 7 (0.0 0.0))\n"
      << mt::sputChain(20, "fan1") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(III)V\" 8 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

// Hot switch whose cold cases return no value and each continue at a different
// hot block (case i -> `rejoin<i>` -> end). `region_aggregation` alone makes a
// switch group only of cases with the same continuation, so these stay apart;
// `region_aggregation_different_rejoin` puts them into one switch group, with
// one call block per continuation.
std::string switchDiffRejoinCfg(size_t n_cases, size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (switch v0 (";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << ":case" << i << (i + 1 < n_cases ? " " : "");
  }
  oss << "))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :end)\n";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "") << "  (goto :rejoin" << i << ")\n";
  }
  for (size_t i = 0; i < n_cases; ++i) {
    oss << "  (:rejoin" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + n_cases + i)
        << " (1.0 1.0))\n"
        // Each `rejoin<i>` writes its own field, so a test can tell which
        // continuation each call block goes to.
        << "  (sput v0 \"LFoo;.rejoin" << i << "_0:I\")\n"
        << "  (goto :end)\n";
  }
  oss << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + 2 * n_cases)
      << " (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      // The rest of the method, which a suffix taking a case has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

// `switchDiffRejoinCfg` where each case goes through a cold join of its own
// before its continuation (case i -> join i -> `rejoin<i>` -> end). A region
// with a case as its head can end at the join or at `rejoin<i>`, so each case
// gives two regions that return no value.
std::string switchDiffRejoinColdJoinCfg(size_t n_cases, size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (switch v0 (";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << ":case" << i << (i + 1 < n_cases ? " " : "");
  }
  oss << "))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :end)\n";
  size_t id = 2;
  for (size_t i = 0; i < n_cases; ++i) {
    const size_t case_id = id++;
    const size_t join_id = id++;
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << case_id << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "case" + std::to_string(i))
        << "  (goto :join" << i << ")\n"
        << "  (:join" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << join_id << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "join" + std::to_string(i))
        << "  (goto :rejoin" << i << ")\n";
  }
  for (size_t i = 0; i < n_cases; ++i) {
    oss << "  (:rejoin" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << id++ << " (1.0 1.0))\n"
        << "  (sput v0 \"LFoo;.rejoin" << i << "_0:I\")\n"
        << "  (goto :end)\n";
  }
  oss << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << id << " (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

// `farthestBoundaryObjectCfg` where cold1 also computes an int into v3, which
// cold3 reads:
//
//   int n = 0;
//   PrintStream out = System.out;
//   if (rare) {                            // cold1
//     n = x + x;
//     if (other) { a(); } else { b(); }    // cold2a, cold2b
//     sink = n;                            // cold3
//     out = System.out;
//   }
//   out.hashCode();                        // hot_rejoin
//
// Ending at hot_rejoin, the region returns `out`. Ending at cold3, it returns
// `n`. No end returns nothing.
std::string farthestBoundaryIntThenObjectCfg(size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v3 0)\n"
      << "  (sget-object \"Ljava/lang/System;.out:Ljava/io/PrintStream;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb1") << "  (add-int v3 v0 v0)\n"
      << "  (if-eqz v0 :cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2a") << "  (goto :cold3)\n"
      << "  (:cold2b)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fb2b") << "  (goto :cold3)\n"
      << "  (:cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << "  (sput v3 \"LFoo;.sink:I\")\n"
      << mt::sputChain(body_instrs, "fb3")
      << "  (sget-object \"Ljava/lang/System;.out:Ljava/io/PrintStream;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (goto :hot_rejoin)\n"
      << "  (:hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (invoke-virtual (v1) \"Ljava/lang/Object;.hashCode:()I\")\n"
      << "  (move-result v2)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

class MethodSplitterRegionNoLiveOutTest : public RedexTest {};

// =================================================================
// Size floors
// =================================================================

// The remaining-size floor counts the code the region continues at as kept in
// the host, even when, as here, only the region reaches it. The host keeps
// everything but the cold block; a floor of exactly that admits the region, and
// one higher refuses it. Counting only what the method entry reaches once the
// edges into the region are cut would leave that code out and wrongly refuse
// the region.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ContinuationPastRegionStaysInHost) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sputChain(200, "prologue") << "  (if-eqz v0 :hotb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(200, "hota") << "  (goto :cold)\n"
      << "  (:hotb)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sputChain(200, "hotb") << "  (goto :cold)\n"
      << "  (:cold)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(200, "cold") << "  (goto :epi)\n"
      << "  (:epi)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << mt::sputChain(200, "epilogue") << "  " << mt::nonMergeableRejoin()
      << "\n"
      << "  (return-void)\n"
      << ")\n";
  constexpr size_t kKept = size_t{4} * 200 * mt::kSputCodeUnits +
                           2 /* if-eqz */ + 2 /* add-int */ +
                           1 /* return-void */;
  // No hot-cold suffix is a candidate, so only the region's floors decide.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_region_remaining_code_units = kKept;
  auto at = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(at.region_splits.size(), 1u) << mt::describeSelection(at);
  EXPECT_EQ(
      at.stats.region_emitted_predicted_saved,
      static_cast<int64_t>(mt::measureCodeUnits(mt::sputChain(200, "cold"))))
      << "the predicted saving is not the cold block's code, so the region "
         "that split is not exactly the cold block";
  cfg.min_region_remaining_code_units = kKept + 1;
  auto above = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(above.region_splits.size(), 0u) << mt::describeSelection(above);
  EXPECT_EQ(
      above.stats.region_fates[msi::CandidateFate::Scoring_BelowRemainingFloor],
      1u)
      << mt::describeSelection(above);
}

namespace {

// Region discovery alone, on the CFG the splitter hands it: normalized, then
// reduced. `stats` receives the outcome recorded for each candidate head.
std::vector<msi::Closure> discoverRegions(
    std::string_view sig,
    const std::string& code,
    msi::Stats& stats,
    const msi::Config& config = mt::regionTestConfig()) {
  static size_t methods = 0;
  auto* method =
      DexMethod::make_method("LDiscover" + std::to_string(methods++) +
                             ";.bar:" + std::string(sig))
          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                          assembler::ircode_from_string(code),
                          /* is_virtual */ false);
  method->get_code()->build_cfg();
  msi::normalize_cfg_for_splitting(method);
  auto rcfg = msi::reduce_cfg(method);
  return msi::RegionStrategy(config, stats).discover(method, *rcfg);
}

size_t fateCount(const msi::Stats& stats, msi::CandidateFate fate) {
  return stats.region_fates.snapshot()[fate];
}

} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryAdmitsSingleColdBlock) {
  msi::Stats stats;
  auto closures =
      discoverRegions("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")), stats);
  ASSERT_EQ(closures.size(), 1u);
  const auto& region = closures.front().region;
  ASSERT_TRUE(region.has_value());
  ASSERT_EQ(region->members.blocks().size(), 1u);
  EXPECT_EQ(region->members.blocks().front(), closures.front().target);
  EXPECT_TRUE(region->live_outs.empty());
  // A head that discovery admits is counted as a candidate with no refusal
  // reason.
  EXPECT_EQ(stats.region_fates.candidates.load(), 1u);
  EXPECT_EQ(stats.region_fates.snapshot().recorded(), 0u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryRejectsTrivialRejoin) {
  // The continuation (`:rejoin`) holds only a return, so
  // normalize_cfg_for_splitting merges it into the cold predecessor, which then
  // ends in a return and is refused.
  const char* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (return-void)
    ))";
  msi::Stats stats;
  EXPECT_TRUE(discoverRegions("(I)V", code, stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_Return), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_WideLiveOutRejectedAfterDiscovery) {
  // The cold body computes a wide value (`int-to-long` into v2/v3) that the hot
  // block after it reads. With wide results off, the region cannot return it.
  //
  // `v2` is set before the branch. Otherwise the `add-long` after the region
  // reads a register that is undefined on the `if-eqz` path, and type inference
  // throws on that malformed IR instead of answering.
  //
  // The cold body is padded past `min_region_evicted_code_units`, so the size
  // floor, which runs first, does not refuse the region before its result is
  // typed.
  std::string code = std::string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const-wide v2 0)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (int-to-long v2 v0)
)") + mt::sputChain(20, "") +
                     R"(
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-long v2 v2 v2)
      (return-void)
    ))";
  // Wide results are off: with `region_wide_result` on, this fixture splits.
  auto res = mt::runSplitter("(I)V", code, mt::without({"region_wide_result"}));
  EXPECT_EQ(res.region_splits.size(), 0u);
  // Discovery must have admitted the shape, so the zero above is a downstream
  // rejection rather than the candidate never being considered.
  EXPECT_GE(mt::admittedSeeds(res), 1u);
  // Check why the count is zero, not only that it is. The size floor runs
  // before the region's result is typed, so the next two checks are not
  // redundant: with the floor above the padded body, the first would read 1 and
  // the second 0, because typing would never run.
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Scoring_BelowSplitFloor],
            0u);
  // A typing refusal alone does not show that wideness is the cause. Wide
  // results are the only capability this test turns off, and that pins it.
  EXPECT_GE(mt::typingRefusals(res), 1u) << mt::describeSelection(res);
}

// When constructor inlining inlines a `T.<init>` that only calls `super()`, it
// leaves `new-instance T; invoke-direct Super.<init>` in the caller. From API
// 21 on, ART accepts that pair in any method, so a split may hold it as the
// host does. Discovery takes a block that constructs an object like any other.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryAdmitsObjectConstruction) {
  const std::string cold_body = mt::sputChain(20, "") + R"(
    (new-instance "LFoo$Listener;")
    (move-result-pseudo-object v1)
    (invoke-direct (v1) "LBaseListener;.<init>:()V")
    (sput-object v1 "LFoo;.listener:LBaseListener;")
  )";
  msi::Stats stats;
  EXPECT_EQ(discoverRegions("(I)V", mt::hotColdHotCfg(cold_body), stats).size(),
            1u);
}

namespace {

// A constructor whose cold arm `cold_body` runs before the superclass
// constructor. `v1` is the receiver and `v0` the int parameter.
std::string constructorCfg(std::string_view cold_body) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param-object v1)\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LCtor;.<init>:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LCtor;.<init>:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << cold_body << "  (:rejoin)\n"
      << "  (.src_block \"LCtor;.<init>:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (invoke-direct (v1) \"Ljava/lang/Object;.<init>:()V\")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}

} // namespace

// A constructor that logs before it calls `super()`:
//   Ctor(int x) { super(check(x)); }  // a cold check, then the superclass
// The cold arm runs while the receiver is uninitialized, but it does not read
// the receiver. Its split returns to the host, which then calls the superclass
// constructor, so the region moves. A suffix holding the arm would return from
// the constructor before that call, so no suffix does.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ConstructorArmBeforeTheSuperclassCallSplits) {
  auto res = mt::runSplitterOnConstructor(
      "(I)V", constructorCfg(mt::sputChain(20, "")), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.suffix_splits.size(), 0u) << mt::describeSelection(res);
}

// The same arm reading the uninitialized receiver would pass it to the split as
// an argument, which is refused.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ConstructorArmReadingTheReceiverStays) {
  auto res = mt::runSplitterOnConstructor(
      "(I)V", constructorCfg("  (move-object v2 v1)\n" + mt::sputChain(20, "")),
      mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats
          .region_fates[msi::CandidateFate::Evaluation_LiveInUninitialized],
      1u)
      << mt::describeSelection(res);
}

// An object initialized through a copy of its register before the region:
//   Object o = new Object();  // `new-instance` into v1, `<init>` through v2
// The region reads `v1`, which holds the initialized object, so it is passed
// to the split.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ObjectInitializedThroughACopyIsPassed) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (new-instance \"Ljava/lang/Object;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (move-object v2 v1)\n"
      << "  (invoke-direct (v2) \"Ljava/lang/Object;.<init>:()V\")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (sput-object v1 \"LFoo;.o:Ljava/lang/Object;\")\n"
      << mt::sputChain(20, "") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
}

namespace {
// Hot-cold-hot fixture whose cold body is `cold_body` (S-expression of
// instructions). Params: v0 = object (lock candidate), v1 = int control. The
// cold body is padded with sputs of v1 so it clears the size floors.
std::string monitorFixture(std::string_view cold_body) {
  std::string s = "(\n  (load-param-object v0)\n  (load-param v1)\n";
  s += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 0 (1.0 1.0))\n";
  s += "  (if-eqz v1 :rejoin)\n";
  s += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 1 (0.0 0.0))\n";
  for (int i = 0; i < 20; i++) {
    s += "  (sput v1 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
  }
  s += "  ";
  s += cold_body;
  s += "\n  (:rejoin)\n";
  s += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 2 (1.0 1.0))\n";
  s += "  (add-int v1 v1 v1)\n"; // non-return: keep reduce_cfg from merging
  s += "  (return-void)\n)";
  return s;
}
} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RejectsRegionEnteredWithAMonitorHeld) {
  // The cold block holds no monitor op, but the method enters it holding the
  // lock that `monitor-enter v0` took. Discovery conservatively keeps every
  // block entered with a monitor held in the host.
  std::string code = "(\n  (load-param-object v0)\n  (load-param v1)\n";
  code += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 0 (1.0 1.0))\n";
  code += "  (monitor-enter v0)\n  (if-eqz v1 :rejoin)\n";
  code += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 1 (0.0 0.0))\n";
  for (int i = 0; i < 20; i++) {
    code += "  (sput v1 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
  }
  code += "  (:rejoin)\n";
  code += "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 2 (1.0 1.0))\n";
  code += "  (monitor-exit v0)\n  (add-int v1 v1 v1)\n  (return-void)\n)";
  msi::Stats stats;
  EXPECT_TRUE(discoverRegions("(Ljava/lang/Object;I)V", code, stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_Monitor), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RejectsMonitorBearingRegion) {
  // A cold region block holding a monitor op must NOT be extracted. If the
  // matching op of a monitor-enter or monitor-exit lives outside the region,
  // the split has an unbalanced monitor stack, which the verifier rejects
  // (monitor-stack mismatch). Discovery conservatively excludes any block
  // holding a monitor op. The control case, without a monitor op, is admitted,
  // which shows the fixture is otherwise a region.
  msi::Stats control_stats;
  EXPECT_EQ(discoverRegions("(Ljava/lang/Object;I)V",
                            monitorFixture("(const v2 0)"), control_stats)
                .size(),
            1u);

  msi::Stats stats;
  EXPECT_TRUE(discoverRegions("(Ljava/lang/Object;I)V",
                              monitorFixture("(monitor-enter v0)\n"
                                             "  (monitor-exit v0)"),
                              stats)
                  .empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_Monitor), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryRejectsMoveExceptionStart) {
  // A cold catch-handler block starts with `move-exception`, which the region
  // eligibility check (`starts_with_move_exception`) rejects -- preds cannot be
  // redirected through the catch boundary. The handler goes back to the normal
  // path at a block that is not return-only, so it is not refused as a return
  // block first.
  const char* code = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (.try_start handler)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 3 (1.0 1.0))
      (invoke-virtual (v0) "Ljava/lang/Object;.hashCode:()I")
      (.try_end handler)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (const v1 0)
      (return-void)
      (.catch (handler))
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (move-exception v0)
      (goto :rejoin)
    ))";
  msi::Stats stats;
  EXPECT_TRUE(discoverRegions("(Ljava/lang/Object;)V", code, stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_ResultReadingHead),
            1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_DiscoveryRejectsThrowEdge) {
  // A cold block inside a try, with `region_try_with_handler` off: an exception
  // thrown in the split would reach the host's handler without the register
  // writes the split made before it, so the per-block check refuses any block
  // with a throw edge.
  const char* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.try_start handler)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (invoke-static (v0) "LFoo;.mayThrow:(I)V")
      (.try_end handler)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
      (.catch (handler))
      (.src_block "LFoo;.bar:(I)V" 3 (0.0 0.0))
      (move-exception v1)
      (goto :rejoin)
    ))";
  msi::Stats stats;
  EXPECT_TRUE(discoverRegions("(I)V", code, stats,
                              mt::without({"region_try_with_handler"}))
                  .empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_ThrowEdge), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_DiscoveryRejectsNoRejoin) {
  // A cold block that ends in an uncaught `throw` has no goto to hand control
  // back by.
  const char* code = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 0 (1.0 1.0))
      (if-eqz v0 :cold)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 1 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
      (:cold)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (throw v1)
    ))";
  msi::Stats stats;
  EXPECT_TRUE(
      discoverRegions("(ILjava/lang/RuntimeException;)V", code, stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_NoRejoin), 1u);
}

// A constructor's put to a final field of its own class must stay in the
// constructor. The control writes a field that is not final and is admitted,
// which shows the fixture is otherwise a region.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryRejectsFinalFieldPut) {
  static size_t classes = 0;
  const auto discover_init = [](std::string_view field, msi::Stats& stats) {
    const std::string cls = "LFinalPut" + std::to_string(classes++) + ";";
    ClassCreator cc(DexType::make_type(cls));
    cc.set_super(type::java_lang_Object());
    cc.add_field(DexField::make_field(cls + ".f:I")
                     ->make_concrete(ACC_PUBLIC | ACC_FINAL));
    cc.add_field(DexField::make_field(cls + ".g:I")->make_concrete(ACC_PUBLIC));
    const std::string init = cls + ".<init>:(I)V";
    const std::string sb = "(.src_block \"" + init + "\" ";
    const std::string put =
        "(iput v0 v1 \"" + cls + "." + std::string(field) + ":I\")";
    const std::string code = "((load-param-object v1) (load-param v0) " + sb +
                             "0 (1.0 1.0)) (if-eqz v0 :rejoin) " + sb +
                             "1 (0.0 0.0)) " + put + " (:rejoin) " + sb +
                             "2 (1.0 1.0)) (add-int v0 v0 v0) (return-void))";
    auto* method = DexMethod::make_method(init)->make_concrete(
        ACC_PUBLIC | ACC_CONSTRUCTOR, assembler::ircode_from_string(code),
        /* is_virtual */ false);
    cc.add_method(method);
    cc.create();
    method->get_code()->build_cfg();
    msi::normalize_cfg_for_splitting(method);
    auto rcfg = msi::reduce_cfg(method);
    const auto config = mt::regionTestConfig();
    return msi::RegionStrategy(config, stats).discover(method, *rcfg);
  };
  msi::Stats control_stats;
  EXPECT_EQ(discover_init("g", control_stats).size(), 1u);
  msi::Stats stats;
  EXPECT_TRUE(discover_init("f", stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_FinalFieldPut), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_FlagOffEmitsNothing) {
  auto cfg = mt::regionTestConfig();
  cfg.enable_region_splitting = false;
  auto res =
      mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")), cfg);
  EXPECT_EQ(mt::admittedSeeds(res), 0u);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// The remaining floor is compared with what the host keeps once the region is
// split. A floor equal to that amount admits the region; a floor one higher
// refuses it.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RemainingFloorAtItsBoundary) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "pre") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << mt::sputChain(10, "post") << "  (return-void)\n"
      << ")\n";
  constexpr size_t kKept = 30 * mt::kSputCodeUnits + 2 /* if-eqz */ +
                           2 /* add-int */ + 10 * mt::kSputCodeUnits +
                           1 /* return-void */;
  // No suffix competes for the cold block.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  cfg.min_region_remaining_code_units = kKept;
  auto at = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(at.region_splits.size(), 1u) << mt::describeSelection(at);
  cfg.min_region_remaining_code_units = kKept + 1;
  auto above = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(above.region_splits.size(), 0u) << mt::describeSelection(above);
}

// The split floor is compared with the code units the region evicts: its cold
// block. A floor equal to that admits the region; a floor one higher refuses
// it at that floor.
TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_SplitFloorAtItsBoundary) {
  constexpr size_t kEvicted = 20 * mt::kSputCodeUnits;
  // No suffix competes for the cold block.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  cfg.min_region_evicted_code_units = kEvicted;
  const auto code = mt::hotColdHotCfg(mt::sputChain(20, ""));
  auto at = mt::runSplitter("(I)V", code, cfg);
  EXPECT_EQ(at.region_splits.size(), 1u) << mt::describeSelection(at);
  cfg.min_region_evicted_code_units = kEvicted + 1;
  auto above = mt::runSplitter("(I)V", code, cfg);
  EXPECT_EQ(above.region_splits.size(), 0u) << mt::describeSelection(above);
  EXPECT_EQ(
      above.stats.region_fates[msi::CandidateFate::Scoring_BelowSplitFloor], 1u)
      << mt::describeSelection(above);
}

// Regions are scored once, outside the overhead-ratio sweep, so each region a
// size floor refuses is booked once however many ratios the sweep tries.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ScoringBooksEachRefusalOnce) {
  // Two cold regions: one big enough to survive scoring, one far below the
  // split floor.
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "hf") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(30, "cold") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sputChain(30, "hot2") << "  (if-eqz v0 :rejoin2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(2, "tiny") << "  (goto :rejoin2)\n"
      << "  (:rejoin2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto cfg = mt::regionTestConfig();
  // Make the suffix sweep escalate. The first ratio is tiny but non-zero,
  // since `r *= 2` on 0.0 never terminates. The ceiling is unreachable, and
  // `huge_threshold = 0` makes the method `is_huge`, so the ceiling is the
  // huge ratio rather than `end == begin`.
  cfg.max_overhead_ratio = 0.0001f;
  cfg.max_huge_overhead_ratio = 10.0f;
  cfg.huge_threshold = 0;
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);

  EXPECT_EQ(mt::admittedSeeds(res), 2u) << mt::describeSelection(res);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Scoring_BelowSplitFloor],
            1u)
      << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Scoring_BelowRemainingFloor],
      0u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
}

// A method marked `no_outlining` is not split at all, and none of its
// candidates is even evaluated; the same method unmarked gets a region split.
TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_NoOutliningMethodSkipped) {
  const auto code = mt::hotColdHotCfg(mt::sputChain(20, ""));
  auto unmarked = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(unmarked.region_splits.size(), 1u)
      << mt::describeSelection(unmarked);
  auto marked =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo", {},
                      [](DexMethod* m) { m->rstate.set_no_outlining(); });
  EXPECT_EQ(marked.region_splits.size(), 0u) << mt::describeSelection(marked);
  EXPECT_EQ(marked.suffix_splits.size(), 0u) << mt::describeSelection(marked);
  EXPECT_TRUE(marked.evaluations.empty()) << mt::describeSelection(marked);
}

// A method marked `no_optimizations` is never split, so discovery looks for no
// region in it and counts no region candidate. The same method unmarked gets a
// region split. (After every run the fixture also checks that each counted
// candidate has a recorded outcome.)
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_NoOptimizationsMethodCountsNoRegionCandidate) {
  const auto code = mt::hotColdHotCfg(mt::sputChain(20, ""));
  auto unmarked = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(unmarked.region_splits.size(), 1u)
      << mt::describeSelection(unmarked);
  auto marked =
      mt::runSplitter("(I)V", code, mt::regionTestConfig(), "LFoo", {},
                      [](DexMethod* m) { m->rstate.set_no_optimizations(); });
  EXPECT_EQ(marked.stats.region_fates.candidates, 0u)
      << mt::describeSelection(marked);
  EXPECT_TRUE(mt::evaluationsOf(marked, msi::SplitKind::Region).empty())
      << mt::describeSelection(marked);
  EXPECT_EQ(marked.region_splits.size(), 0u) << mt::describeSelection(marked);
}

// A region pays only by moving compiled code. So on a host that no profile
// compiles, it is refused at scoring, before any typing or evaluation, and its
// record carries no net saving.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_UncompiledHostRefusedBeforeEvaluation) {
  auto res = mt::runSplitterOnUncompiledHost(
      "(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u);
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Scoring_HostUncompiled],
            1u)
      << mt::describeSelection(res);
  auto refused = mt::evaluationsOf(res, msi::SplitKind::Region,
                                   msi::CandidateFate::Scoring_HostUncompiled);
  ASSERT_EQ(refused.size(), 1u);
  EXPECT_FALSE(refused.front().terms.has_value());
}

// A region that needs more arguments than `max_live_in` is refused for that:
// the cold body reads both parameters, and the limit is one.
TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_TooManyLiveInsRefused) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "a") << "  (sput v1 \"LFoo;.b_0:I\")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  auto cfg = mt::regionTestConfig();
  cfg.max_live_in = 1;
  auto res = mt::runSplitter("(II)V", oss.str(), cfg);
  EXPECT_EQ(res.region_splits.size(), 0u);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_TooManyLiveIns], 1u)
      << mt::describeSelection(res);
}

// A class initializer's put to one of its own final static fields must stay in
// the initializer, so a cold block holding one cannot be a region's head.
TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_FinalFieldPutSeedRefused) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (sget \"LFoo;.n:I\")\n"
      << "  (move-result-pseudo v0)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 1 " << mt::kColdWeights << ")\n"
      << "  (sput v0 \"LFinal;.ff:I\")\n"
      << mt::sputChain(20, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LInit;.<clinit>:()V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v0 \"LFoo;.rj:I\")\n"
      << "  (return-void)\n)\n";
  auto res =
      mt::runSplitterOnClassInitializer(oss.str(), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u);
  auto seed = mt::dispositionOfSeedWith(res, "cold");
  ASSERT_TRUE(seed.has_value()) << mt::describeSeeds(res);
  EXPECT_EQ(seed->refused, msi::CandidateFate::Discovery_FinalFieldPut)
      << mt::describeSeeds(res);
}

// =================================================================
// Emission
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_EmissionRegionSplitNameContainsRegion) {
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_EmissionHotSplitKindIsNeverHot) {
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  // No Hot kind, and a cold one. The search is for `$hot$` with both dollar
  // signs, because `$hot_cold$` also contains `hot`.
  std::string name(res.region_splits.front()->str());
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
  bool has_hot_cold = name.find("$hot_cold$") != std::string::npos;
  bool has_cold = name.find("$cold$") != std::string::npos;
  EXPECT_TRUE(has_hot_cold || has_cold) << name;
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_EmissionDontInlineSet) {
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  EXPECT_TRUE(res.region_splits.front()->rstate.dont_inline());
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_NetRejectsWhenSavingsBelowCost) {
  // Two sputs (4 code units) are above the region floor (3), so the net-saving
  // check decides. The host is compiled, so the moved code is credited, but the
  // body is tiny: net = W*(SAVED - ADDED_ccuc) - dex_added with W =
  // `net_oat_weight` is negative, and the region is refused. This tells the
  // net-saving refusal apart from the size-floor refusal.
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(2, "")),
                             mt::regionTestConfig());
  EXPECT_GE(
      res.stats.region_fates[msi::CandidateFate::Evaluation_NetNotPositive],
      1u);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_NetAdmitsWhenSavingsBeatCost) {
  // The net counterpart of the rejection above: a larger cold body (20 sputs ~
  // 40 cu SAVED on the compiled host) makes net = W*(SAVED - ADDED_ccuc) -
  // dex_added positive, so the same shape is admitted.
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             mt::regionTestConfig());
  EXPECT_GE(res.region_splits.size(), 1u);
}

// The emitted-region counters sum the predicted terms of the emitted regions
// and of no other candidate. Of the two regions here, the large one is emitted
// and the small one is refused by its net saving.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_PredictedCountersSumTheEmittedRegions) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :r1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "big") << "  (:r1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (if-eqz v0 :r2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(2, "small") << "  (:r2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v0 \"LFoo;.tail:I\")\n"
      << "  (return-void)\n"
      << ")\n";
  // No suffix competes for either cold block.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  const auto emitted = mt::evaluationsOf(res, msi::SplitKind::Region,
                                         msi::CandidateFate::Emitted);
  ASSERT_EQ(emitted.size(), 1u) << mt::describeSelection(res);
  ASSERT_EQ(mt::evaluationsOf(res, msi::SplitKind::Region,
                              msi::CandidateFate::Evaluation_NetNotPositive)
                .size(),
            1u)
      << mt::describeSelection(res);
  ASSERT_TRUE(emitted.front().terms.has_value());
  const auto& terms = *emitted.front().terms;
  EXPECT_GT(terms.saved, 0);
  EXPECT_EQ(res.stats.region_emitted_predicted_saved, terms.saved);
  EXPECT_EQ(res.stats.region_emitted_predicted_added_ccuc, terms.added_ccuc);
  EXPECT_EQ(res.stats.region_emitted_predicted_dex_added, terms.dex_added);
}

// Registers live at a region's entry also include every register the code after
// the region reads and the region does not write. The split never reads those,
// so they must not become arguments: passing them would widen the call in the
// compiled host, inflate dex_added, and could refuse the candidate over a
// register the split never touches.
//
// v1/v2/v3 are written by `sget` and read only after the region; the cold body
// reads v0 alone. They are not written by `const`: a value with a single
// `const` definition is recreated in the split instead of passed as an
// argument, which would make this test vacuous.
//
// The region clears both region floors and the net-saving check, so the test
// checks the split's argument count, not whether the region is admitted.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RegionArgsExcludePassThroughs) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (sget \"LFoo;.p1:I\")\n  (move-result-pseudo v1)\n"
      << "  (sget \"LFoo;.p2:I\")\n  (move-result-pseudo v2)\n"
      << "  (sget \"LFoo;.p3:I\")\n  (move-result-pseudo v3)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "c") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.q1:I\")\n"
      << "  (sput v2 \"LFoo;.q2:I\")\n"
      << "  (sput v3 \"LFoo;.q3:I\")\n"
      << mt::sputChain(17, "t") << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_args()->size(), 1u)
      << "split takes pass-through registers it never reads";
}

// Selection must reserve every block a candidate takes, not only its entry
// blocks. Otherwise a region nested inside the blocks a suffix reaches looks
// disjoint from that suffix, whose first block sits above the region, and both
// are selected. The suffix then copies everything it reaches, so the region's
// body is emitted twice, and it redirects the predecessor of the region's call
// block, so that split is never called: its method ref is spent, the code it
// was chosen to move stays in the host, and it is still counted as emitted.
//
// Shape: the hot entry branches so :mid has two predecessors (otherwise
// normalize_cfg_for_splitting folds it into the entry); :mid is a large hot
// block ending in the cold branch; the cold region has one entry and one exit
// and continues at a hot tail. Correct selection gives a region over the cold
// block and a suffix over the tail: two disjoint splits. Wrong selection gives
// the same count, with a suffix rooted at :mid that also holds the cold block,
// so the test checks where the cold body lands, not how many splits there are.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RegionInsideSuffixCoverIsDeduped) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :mid)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(8, "pre") << "  (:mid)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << mt::sputChain(120, "mid") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  ASSERT_EQ(res.region_splits.size(), 1u);
  size_t in_region = countFieldRefs(res.region_splits.front(), "cold");
  size_t in_suffixes = 0;
  for (auto* m : res.suffix_splits) {
    in_suffixes += countFieldRefs(m, "cold");
  }
  EXPECT_EQ(in_region, 20u) << "the region split should carry the cold body";
  std::ostringstream detail;
  for (auto* m : res.suffix_splits) {
    detail << "\n  suffix " << show(m) << " cold=" << countFieldRefs(m, "cold")
           << " mid=" << countFieldRefs(m, "mid")
           << " pre=" << countFieldRefs(m, "pre")
           << " cu=" << m->get_code()->estimate_code_units();
  }
  EXPECT_EQ(in_suffixes, 0u)
      << "cold body duplicated into a suffix split -- a region nested in a "
         "suffix cover escaped dedup"
      << detail.str();
}

// A region's call block must jump to the region's continuation as it is in the
// current CFG, not to the block discovery recorded. Splits of one method are
// emitted one at a time, so an earlier split may already have redirected this
// region's exit into that earlier split's call block. The recorded continuation
// is then unreachable but not yet deleted, and jumping to it would make it
// reachable again: its code runs in the host again, undoing the move it was
// split out for. Nothing asserts, because the revived code is byte-identical.
//
// Shape: two cold regions chained so the first's head is the second's
// continuation: entry -> {b, h2}; b -> a; h2 -> a | `:rejoin`; a -> `:rejoin`.
// Region A takes {a} (two predecessors: b and h2), region B takes {b}. When A
// is emitted first, it redirects a's predecessors into A's call block, and B
// must then continue at that call block rather than at a.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ChainedRegionsFollowLiveContinuation) {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :h2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(25, "bodyb") << "  (goto :a)\n"
      << "  (:h2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:a)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(25, "bodya") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());

  // Whatever was extracted must be GONE from the host, not merely detached and
  // then re-reached through a stale goto.
  size_t total_extracted = 0;
  for (auto* m : res.region_splits) {
    total_extracted += countFieldRefs(m, "bodya") + countFieldRefs(m, "bodyb");
  }
  ASSERT_GT(total_extracted, 0u) << "fixture extracted nothing";
  EXPECT_EQ(countFieldRefs(res.main_method, "bodya") +
                countFieldRefs(res.main_method, "bodyb"),
            50u - total_extracted)
      << "extracted body still reachable in the host -- a launchpad followed a "
         "stale continuation pointer and resurrected an orphaned block";
}

// A region's remaining-size floor must be the region floor, not the suffix
// floor. A region is always a hot-cold split, so the suffix floor would be
// `min_hot_split_size`, and admission would require
// `region_size <= original_size - min_hot_split_size`. That refuses the
// largest, most profitable region of a host while admitting smaller ones.
//
// The test keeps a realistic `min_hot_split_size` (at the standard fixture's 4,
// the wrong floor would pass unnoticed) and a host only a little larger than
// it, and checks that a big cold region is still split.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RegionFloorNotCoupledToSuffixFloor) {
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1500; // realistic suffix floor
  // The default region floors.
  cfg.min_region_evicted_code_units =
      msi::Config{}.min_region_evicted_code_units;
  cfg.min_region_remaining_code_units =
      msi::Config{}.min_region_remaining_code_units;
  // Hot prefix ~120 code units, cold region ~800. What remains after the split
  // lands between the region's remaining floor (24) and the suffix floor
  // (1500), a band that only the region's own floor admits.
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sputChain(60, "hot") << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(400, "cold") << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), cfg);
  EXPECT_EQ(res.region_splits.size(), 1u)
      << "a large cold region was rejected because the suffix remaining-size "
         "floor was applied to it";
}

// For a switch group, the net saving may credit only the code that actually
// leaves the host. A single region leaves the host whole, because
// `apply_code_changes` redirects every predecessor of its head. A switch group
// redirects only the switch's edges into its cases, so a case also entered from
// elsewhere stays in the host while the split holds a copy. Crediting that copy
// would overstate the compiled code removed and leave the duplicate out of
// `dex_added`, both of which push toward admitting it.
//
// Here `:case1` is reached from the switch and from `:ext`. Credited whole, the
// switch group scores net +72 and holds both case bodies; charged for the
// duplicate, it scores net -48, and only the region of `:case1` alone survives.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_FanDoesNotCreditADuplicatedCaseHead) {
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", switchFanExternalPredCfg(), cfg);

  ASSERT_GE(res.region_splits.size(), 1u) << "fixture admitted no region";
  size_t b_total = 0;
  for (auto* s : res.region_splits) {
    b_total += countFieldRefs(s, "zzB");
  }
  EXPECT_GT(b_total, 0u) << "nothing was extracted";
  for (auto* s : res.region_splits) {
    EXPECT_FALSE(countFieldRefs(s, "zzA") > 0 && countFieldRefs(s, "zzB") > 0)
        << "a fan aggregated a case head that stays reachable in the host";
  }
  // The switch group is still scored; its net saving refuses it.
  auto fans = mt::fanEvaluations(res);
  ASSERT_EQ(fans.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(fans.front().fate, msi::CandidateFate::Evaluation_NetNotPositive)
      << "a fan carrying duplicated mass was admitted";
}

// The region floor counts the code a candidate moves out of the host. The
// switch group of the fixture above takes 56 code units but moves out only
// `:case0`'s 16, since the host keeps `:case1`'s 40. A floor of 50 refuses the
// switch group and each case alone, even though a heavy OAT weight would make
// them pay.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_RegionFloorCountsOnlyWhatTheFanEvicts) {
  auto cfg = mt::regionTestConfig();
  cfg.net_oat_weight = 100;
  cfg.min_region_evicted_code_units = 50;
  auto res = mt::runSplitter("(I)V", switchFanExternalPredCfg(), cfg);
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::splitSignature(res);
  EXPECT_TRUE(mt::fanEvaluations(res).empty())
      << "the fan was scored past the floor";
}

// The remaining floor counts what the host keeps, `:case1` included: the switch
// group's split copies it while the host still reaches it from `:ext`. The host
// keeps the entry (24 sputs and its `if-eqz`), the switch (11 code units with
// its payload), `:ext`'s sput, `:case1` (20 sputs) and the continuation
// (`add-int`, `return-void`). The switch keeps both keys: the switch group
// does not take the default, so emission retargets its edges instead of
// deleting their keys, and no `cost_split_switch_case` comes off. A floor of
// exactly that scores the switch group; one more refuses it. A floor that took
// the host to be the method less the blocks the switch group takes would see
// 40 code units fewer.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_RemainingFloorCountsADuplicatedCaseHead) {
  auto cfg = mt::regionTestConfig();
  const size_t kept = 24 * mt::kSputCodeUnits + 2 + 11 + mt::kSputCodeUnits +
                      20 * mt::kSputCodeUnits + 2 + 1;
  cfg.min_region_remaining_code_units = kept;
  auto at = mt::runSplitter("(I)V", switchFanExternalPredCfg(), cfg);
  EXPECT_EQ(mt::fanEvaluations(at).size(), 1u) << mt::describeSelection(at);
  cfg.min_region_remaining_code_units = kept + 1;
  auto above = mt::runSplitter("(I)V", switchFanExternalPredCfg(), cfg);
  EXPECT_TRUE(mt::fanEvaluations(above).empty())
      << mt::describeSelection(above);
}

// When every case of the switch group is reached only through the switch,
// nothing is duplicated and `saved` is unchanged.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_SwitchOnlyFanHasNoDuplicatedMass) {
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", switchFanCfg(3, 20), cfg);
  EXPECT_GE(res.region_splits.size(), 1u);
  EXPECT_EQ(res.stats.region_emitted_dup_code_units, 0u);
}

// A region parameter must satisfy every use of the value inside the region, not
// only describe the value arriving at its entry. Here the object argument `v1`
// is the receiver of an `Integer` call and of a `String` call in one cold
// block, so no type satisfies both. Declaring the flow type,
// `java.lang.Object`, would give a split whose calls do not type-check, so the
// region is refused instead.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RefusesALiveInWhoseUsesHaveNoMeet) {
  const std::string code = R"(
    (
      (load-param-object v1)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(10, "cold") +
                           R"(
      (invoke-virtual (v1) "Ljava/lang/Integer;.hashCode:()I")
      (move-result v2)
      (invoke-virtual (v1) "Ljava/lang/String;.hashCode:()I")
      (move-result v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (const v3 1)
      (return-void)
    ))";
  auto res = mt::runSplitter("(Ljava/lang/Object;)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// This input reads one register as an `Integer` and as a `String`, which ART
// rejects. With suffix splitting on, the tail from the cold block is split, and
// the type check every split gets when it is built stops the run and names the
// split.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       SuffixSplitThatFailsTheTypeCheckStopsTheRun) {
  ::testing::FLAGS_gtest_death_test_style = "threadsafe";
  // The type check accepts any reference for a class it does not see, which
  // may be an interface, so it is shown both classes.
  for (auto* type : {type::java_lang_Integer(), type::java_lang_String()}) {
    if (type_class(type) == nullptr) {
      ClassCreator creator(type);
      creator.set_super(type::java_lang_Object());
      creator.set_access(ACC_PUBLIC | ACC_FINAL);
      creator.set_external();
      creator.create();
    }
  }
  const std::string code = R"(
    (
      (load-param-object v1)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 0 (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 1 (0.0 0.0))
      )" + mt::sputChain(10, "cold") +
                           R"(
      (invoke-virtual (v1) "Ljava/lang/Integer;.hashCode:()I")
      (move-result v2)
      (invoke-virtual (v1) "Ljava/lang/String;.hashCode:()I")
      (move-result v2)
      (:rejoin)
      (.src_block "LFoo;.bar:(Ljava/lang/Object;)V" 2 (1.0 1.0))
      (const v3 1)
      (return-void)
    ))";
  // The check throws, and the child matches its message itself: the work queue
  // first writes the failing worker's backtrace to stderr, and on macOS that
  // text holds NUL bytes, past which a death test's regex never looks.
  EXPECT_EXIT(
      {
        try {
          mt::runSplitter("(Ljava/lang/Object;)V", code,
                          mt::regionTestConfig());
        } catch (const RedexException& e) {
          std::cerr << e.what();
          std::_Exit(
              std::regex_search(e.what(),
                                std::regex("split [^ ]*\\$split\\$[a-z_]+[0-9]"
                                           "[^ ]* is not type-consistent at "
                                           "emission"))
                  ? 0
                  : 1);
        }
        std::_Exit(2);
      },
      ::testing::ExitedWithCode(0), "");
}

// A suffix split starts as a copy of its whole host. `split_code_size` counts
// only the code the splits keep, not the host blocks they never reach.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       SuffixSplitCodeSizeCountsOnlyWhatTheSplitKeeps) {
  const std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :cold)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (const v1 1)
      (return-void)
      (:cold)
      (.src_block "LFoo;.bar:(I)V" 2 (0.0 0.0))
      )" + mt::sputChain(30, "cold") +
                           R"(
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_FALSE(res.suffix_splits.empty()) << mt::describeSelection(res);
  // Only the blocks each split reaches, counted here without the pruning the
  // pass does.
  size_t kept = 0;
  for (auto* split : res.suffix_splits) {
    auto& cfg = split->get_code()->cfg();
    const auto reached = cfg.visit();
    for (auto* b : cfg.blocks()) {
      if (reached[b->id()]) {
        kept += b->estimate_code_units();
      }
    }
  }
  EXPECT_EQ(res.stats.split_code_size, kept);
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_DeterminismRunTwice) {
  // Same fixture twice -> the same splits in the same places
  // (`splitSignature`).
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

// =================================================================
// Switch groups that return no value
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_SwitchFanEmitsSoloWithoutFlag) {
  // Baseline: with aggregation off, each cold case is split as a region of its
  // own.
  std::string code = switchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto cfg = mt::without({"region_aggregation"});
  auto res = mt::runSplitter("(I)V", code, cfg);
  EXPECT_EQ(res.region_splits.size(), 3u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_SwitchFanAggregatesWithFlag) {
  // With aggregation on, the cases with one continuation merge into strictly
  // fewer splits: one switch group, dispatching on a copy of the switch, takes
  // them all and, saving more than the single regions, wins over them in
  // selection.
  std::string code = switchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto off = mt::without({"region_aggregation"});
  auto on = mt::regionTestConfig();
  auto res_off = mt::runSplitter("(I)V", code, off);
  auto res_on = mt::runSplitter("(I)V", code, on);
  EXPECT_GE(res_on.region_splits.size(), 1u);
  EXPECT_LT(res_on.region_splits.size(), res_off.region_splits.size())
      << "aggregation should merge co-rejoining cases: off="
      << res_off.region_splits.size() << " on=" << res_on.region_splits.size();
  // The switch group's split copies the switch to dispatch on the case.
  for (auto* split : res_on.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(split), "") << show(split);
  }
}

// The split's copy of the switch must keep only the grouped case keys. The host
// sends only the grouped keys' edges to the call block, so an ungrouped key
// cannot reach the split, and leaving it on the copy would keep a dead key in
// the switch's payload table. That table is real dex that DedupBlocks cannot
// fold: it is data on the instruction, not a duplicated block.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_SplitSwitchCarriesOnlyGroupedKeys) {
  std::string code = switchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_GE(res.region_splits.size(), 1u) << "fixture produced no aggregate";

  // Every assertion below lives inside `if (is_switch)`, so if no emitted split
  // contains a switch the loop body never runs and the test passes having
  // checked nothing. Track that and assert it after the walk.
  bool saw_switch = false;
  for (auto* split : res.region_splits) {
    auto& scfg = split->get_code()->cfg();
    for (auto* b : scfg.blocks()) {
      auto last = b->get_last_insn();
      if (last == b->end() || !opcode::is_switch(last->insn->opcode())) {
        continue;
      }
      saw_switch = true;
      auto branch_edges = scfg.get_succ_edges_of_type(b, cfg::EDGE_BRANCH);
      EXPECT_GT(branch_edges.size(), 0u)
          << "a case-less switch is malformed; it should have been collapsed";
      // Every remaining case edge must land on a real case body, never on the
      // shared return block a dropped key would have been retargeted to.
      //
      // This asserts that property directly rather than bounding the edge
      // count. A count bound is slack by construction, and deduplicating
      // targets would be wrong: two case keys may legitimately share one target
      // (`case 1: case 2:` compiles to exactly that), so distinct targets are
      // not a property of correct grouping.
      for (auto* e : branch_edges) {
        auto* t = e->target();
        auto first = t->get_first_insn();
        bool is_return_block =
            first != t->end() && opcode::is_a_return(first->insn->opcode());
        EXPECT_FALSE(is_return_block)
            << "case key retargeted to the shared return block B" << t->id();
      }
    }
  }
  EXPECT_TRUE(saw_switch)
      << "no emitted split contains a switch; the per-key assertions never ran";
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_AggregateIsRegionAndNeverHot) {
  std::string code = switchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

namespace {

// The config for the switch-group cost tests below. A single case takes at most
// 40 code units out of the host and a two-case switch group 80, so a floor of
// 59 drops the single cases but keeps the switch group. No suffix may take the
// cases.
method_splitting_impl::Config fanCostConfig() {
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.min_region_evicted_code_units = 59;
  return cfg;
}

// For the one switch group that `code` emits: the dex growth the model charges
// it, and the dex code units its emission added.
std::pair<int64_t, int64_t> fanDexCostAndEmission(
    const std::string& code, const method_splitting_impl::Config& cfg) {
  auto res = mt::runSplitter("(I)V", code, cfg);
  auto fans = mt::evaluationsOf(res, msi::SplitKind::Region,
                                msi::CandidateFate::Emitted);
  EXPECT_EQ(fans.size(), 1u) << mt::describeSelection(res);
  if (fans.size() != 1 || fans.front().heads.size() < 2) {
    ADD_FAILURE() << "no switch fan was emitted" << mt::describeSelection(res);
    return {0, 0};
  }
  return {fans.front().terms->dex_added,
          mt::emittedDexDelta(res, "(I)V", code)};
}

} // namespace

// Two switch groups whose copied switch, pruned to the grouped keys, is packed
// in one and sparse in the other. The model must charge the sparse one exactly
// the extra dex code units it emits.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_ChargesPrunedPackedAndSparseDispatchersAsEmitted) {
  const auto cfg = fanCostConfig();
  const auto [packed_cost, packed_emitted] =
      fanDexCostAndEmission(prunedSwitchFanCfg(0, 1, 100), cfg);
  const auto [sparse_cost, sparse_emitted] =
      fanDexCostAndEmission(prunedSwitchFanCfg(0, 100, 1), cfg);
  EXPECT_GT(sparse_emitted, packed_emitted) << "the payloads do not differ";
  EXPECT_EQ(sparse_cost - packed_cost, sparse_emitted - packed_emitted);
}

// The model charges every return block the switch group's split is emitted
// with: one for each member block that leaves the group, and one for the
// ungrouped default. The base fixture's split has four, and later passes keep
// three of them. A twin whose first case's head branches to a cold block of its
// own instead of the continuation also has four, and keeps four. Each is
// charged what it emits.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_ChargesEveryReturnSiteAsEmitted) {
  const auto cfg = fanCostConfig();
  const auto code = twoExitMemberSwitchFanCfg();
  const std::string branch = "(if-eqz v0 :rejoin)";
  const auto at = code.find(branch);
  ASSERT_NE(at, std::string::npos);
  auto side_exit = code;
  side_exit.replace(at, branch.size(), "(if-eqz v0 :side)");
  side_exit.insert(
      side_exit.rfind(')'),
      "  (:side)\n  (.src_block \"LFoo;.bar:(I)V\" 6 (0.0 0.0))\n" +
          mt::sputChain(3, "returnASide") + "  (goto :rejoin)\n");
  // The returns the switch group's split is emitted with, and those the later
  // passes leave.
  auto returns = [&](const std::string& c) {
    auto res = mt::runSplitter("(I)V", c, cfg);
    EXPECT_TRUE(hasAggregateMarkers(res, "returnA", "returnB"))
        << mt::describeSelection(res);
    std::pair<size_t, size_t> counts{0, 0};
    for (auto* split : res.region_splits) {
      if (findSwitchBlock(split) != nullptr) {
        counts.first = mt::countReturns(split);
        counts.second = mt::countReturnsAfterCleanup(split);
      }
    }
    return counts;
  };
  EXPECT_EQ(returns(code), std::make_pair(size_t{4}, size_t{3}));
  EXPECT_EQ(returns(side_exit), std::make_pair(size_t{4}, size_t{4}));
  const auto [base_cost, base_emitted] = fanDexCostAndEmission(code, cfg);
  const auto [side_cost, side_emitted] = fanDexCostAndEmission(side_exit, cfg);
  EXPECT_EQ(side_cost - base_cost, side_emitted - base_emitted);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_AllDuplicatedMassHasZeroEviction) {
  auto cfg = mt::regionTestConfig();
  // Isolate region aggregation. Suffix splitting could copy these cold chains
  // too, and the marker counts over the host and splits below would double.
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  // The two 40-code-unit cases alone fall below this floor, and so does the
  // 80-code-unit switch group, which evicts nothing: the floor counts what a
  // split evicts. Generous ratio caps leave the floor the only thing that
  // refuses it.
  cfg.min_region_evicted_code_units = 59;
  cfg.max_overhead_ratio = 1000.0f;
  cfg.max_hot_overhead_ratio = 1000.0f;
  cfg.max_huge_overhead_ratio = 1000.0f;

  // With no floor, the two cases form a switch group, and it evicts nothing:
  // the hot `ext0` and `ext1` still enter each case, so the host keeps both.
  auto no_floor = cfg;
  no_floor.min_region_evicted_code_units = 0;
  auto formed =
      mt::runSplitter("(III)V", allDuplicatedSwitchFanCfg(), no_floor);
  const auto fans = mt::fanEvaluations(formed);
  ASSERT_EQ(fans.size(), 1u) << mt::describeSelection(formed);
  EXPECT_EQ(fans.front().heads.size(), 2u);
  ASSERT_TRUE(fans.front().terms.has_value());
  EXPECT_EQ(fans.front().terms->saved, 0);

  auto res = mt::runSplitter("(III)V", allDuplicatedSwitchFanCfg(), cfg);

  EXPECT_EQ(mt::admittedSeeds(res), 2u);
  EXPECT_TRUE(mt::fanEvaluations(res).empty()) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_NetNotPositive],
      0u);
  EXPECT_TRUE(res.region_splits.empty());
  auto conserved_count = [&](std::string_view marker) {
    size_t count = countFieldRefs(res.main_method, marker);
    for (auto* split : res.region_splits) {
      count += countFieldRefs(split, marker);
    }
    for (auto* split : res.suffix_splits) {
      count += countFieldRefs(split, marker);
    }
    return count;
  };
  EXPECT_EQ(conserved_count("fan0"), 20u);
  EXPECT_EQ(conserved_count("fan1"), 20u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOut_TryCatchMethodRegion) {
  // A cold region (no throw edges itself) in a method that HAS a try/catch
  // elsewhere (the hot prefix). create_region_split deep-copies the WHOLE
  // method (incl. the try) then trims the non-region blocks; if the trim leaves
  // dangling try markers, build_cfg of the split trips Block::same_try. The try
  // block and the `if` after it carry hot source blocks, so the cold block is
  // the region's head. The suffix floors are out of reach, so no suffix takes
  // it first.
  std::string code = R"(
    (
      (load-param v1)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (.try_start a)
      (.src_block "LFoo;.bar:(I)V" 4 (1.0 1.0))
      (invoke-static () "LBar;.foo:()V")
      (.try_end a)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
)" + mt::sputChain(20, "cold", "v1") +
                     R"(
      (goto :rejoin)
      (.catch (a))
      (.src_block "LFoo;.bar:(I)V" 3 (1.0 1.0))
      (move-exception v2)
      (return-void)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v1 v1 v1)
      (return-void)
    ))";
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  cfg.min_suffix_sub_floor_split_size = 1000000;
  auto res = mt::runSplitter("(I)V", code, cfg);

  // Exactly one split: the region, holding all 20 cold `sput`s and nothing
  // else of the host. It must not carry the host's try structure: the region
  // has no throw edges of its own, so a THROW edge in the split means the trim
  // left a dangling try marker, which `build_cfg` of the split rejects at
  // `Block::same_try`. The host keeps its try and catch, and calls the split
  // where the cold block was.
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_TRUE(res.suffix_splits.empty());
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countFieldRefs(split, "cold"), 20u);
  EXPECT_EQ(mt::countFieldRefs(res.main_method, "cold"), 0u);
  size_t split_throw_edges = 0;
  size_t split_move_exceptions = 0;
  for (auto* b : split->get_code()->cfg().blocks()) {
    for (auto* e : b->succs()) {
      split_throw_edges += e->type() == cfg::EDGE_THROW ? 1 : 0;
    }
    for (const auto& mie : InstructionIterable(b)) {
      split_move_exceptions +=
          mie.insn->opcode() == OPCODE_MOVE_EXCEPTION ? 1 : 0;
    }
  }
  EXPECT_EQ(split_throw_edges, 0u)
      << "split carries a throw edge the region never had: " << show(split);
  EXPECT_EQ(split_move_exceptions, 0u) << show(split);
  size_t host_throw_edges = 0;
  size_t host_calls_to_split = 0;
  for (auto* b : res.main_method->get_code()->cfg().blocks()) {
    for (auto* e : b->succs()) {
      host_throw_edges += e->type() == cfg::EDGE_THROW ? 1 : 0;
    }
    for (const auto& mie : InstructionIterable(b)) {
      host_calls_to_split += opcode::is_a_method_invoke(mie.insn->opcode()) &&
                                     mie.insn->get_method() == split
                                 ? 1
                                 : 0;
    }
  }
  EXPECT_EQ(host_throw_edges, 1u) << show(res.main_method);
  EXPECT_EQ(host_calls_to_split, 1u) << show(res.main_method);
  EXPECT_EQ(mt::typeCheckFailure(split), "");
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// =================================================================
// Debug info fidelity
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_EmissionPreservesPositionsAndSourceBlocks) {
  // The split body must retain DexPositions (stack-trace line numbers) and
  // SourceBlocks (PGO coverage), which deep_copy + trim preserves. The cold
  // (region) block here carries a `.pos` and a `.src_block`; both must survive
  // into the split method.
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (.pos:dbg_0 "LFoo;.bar:(I)V" "Foo.java" 100)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (.pos:dbg_1 "LFoo;.bar:(I)V" "Foo.java" 200)
      )" + mt::sputChain(20, "") +
                     R"(
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  // The split also gets a synthetic entry position and a synthetic SourceBlock
  // on its return block, so the cold body's own entries are found in the block
  // that holds its field writes.
  cfg::Block* body = nullptr;
  for (auto* b : split->get_code()->cfg().blocks()) {
    for (const auto& mie : InstructionIterable(b)) {
      if (mie.insn->opcode() == OPCODE_SPUT) {
        body = b;
      }
    }
  }
  ASSERT_NE(body, nullptr) << show(split);
  const SourceBlock* sb = source_blocks::get_first_source_block(body);
  ASSERT_NE(sb, nullptr) << "split body lost its SourceBlock: " << show(split);
  EXPECT_EQ(sb->src->str(), "LFoo;.bar:(I)V");
  EXPECT_EQ(sb->id, 1u);
  ASSERT_EQ(sb->vals_size, 1u);
  EXPECT_EQ(sb->get_val(0), 0.0f);
  EXPECT_EQ(sb->get_appear100(0), 0.0f);
  const DexPosition* pos = nullptr;
  for (const auto& mie : *body) {
    if (mie.type == MFLOW_POSITION) {
      pos = mie.pos.get();
      break;
    }
  }
  ASSERT_NE(pos, nullptr) << "split body lost its DexPosition: " << show(split);
  EXPECT_EQ(pos->method->str(), "LFoo;.bar:(I)V");
  EXPECT_EQ(pos->file->str(), "Foo.java");
  EXPECT_EQ(pos->line, 200u);
  EXPECT_EQ(pos->parent, nullptr);
}

// Once the split is linearized, the position in force at its `return` is the
// cold body's line 200: not the hot prefix's 100, and not the split's
// synthetic entry position.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_LinearizedReturnIsAttributedToTheExitLine) {
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (.pos:dbg_0 "LFoo;.bar:(I)V" "Foo.java" 100)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (.pos:dbg_1 "LFoo;.bar:(I)V" "Foo.java" 200)
      )" + mt::sputChain(20, "") +
                     R"(
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split_code = res.region_splits.front()->get_code();
  split_code->clear_cfg();
  const DexPosition* in_force = nullptr;
  size_t returns = 0;
  for (const auto& mie : *split_code) {
    if (mie.type == MFLOW_POSITION) {
      in_force = mie.pos.get();
    } else if (mie.type == MFLOW_OPCODE &&
               mie.insn->opcode() == OPCODE_RETURN_VOID) {
      returns++;
      ASSERT_NE(in_force, nullptr);
      EXPECT_EQ(in_force->line, 200u) << show(split_code);
    }
  }
  EXPECT_EQ(returns, 1u) << show(split_code);
  split_code->build_cfg();
}

// =================================================================
// Chained splitting across the 3x MethodSplittingPass pipeline
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ChainedSplittingIsBoundedAndSafe) {
  // The pass pipeline runs MethodSplittingPass 3x; each instance re-scans the
  // FULL scope, so a split method emitted by instance N is visited by instance
  // N+1. This must be BOUNDED (it converges) and SAFE (no malformed IR). A
  // cold region extract is all-cold, so it has no hot->cold transition to
  // re-region-split, and region emission asserts that every split it emits
  // type-checks. So running 3 instances on the same stores must not abort and
  // must converge: instance 0 splits the cold region, instances 1 and 2 find
  // nothing new.
  auto per_instance =
      mt::runSplitterChained("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             /* n_instances */ 3);
  ASSERT_EQ(per_instance.size(), 3u);
  EXPECT_EQ(per_instance[0], 1u); // instance 0 splits the cold region
  EXPECT_EQ(per_instance[1], 0u); // extract is all-cold -> nothing to re-split
  EXPECT_EQ(per_instance[2], 0u); // converged
}

// =================================================================
// Single-exit region boundary
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_FarthestBoundaryAbsorbsColdRejoin) {
  // No hot suffix may take the hot continuation, so the host keeps all that the
  // region leaves in it.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<uint64_t>::max();
  auto res = mt::runSplitter("(I)V", farthestBoundaryCfg(20), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSeeds(res);
  // The cold join `cold3` is split out with the arms, and nothing cold stays in
  // the host. The region ends at the hot continuation, whose `add-int` stays in
  // the host.
  auto* split = res.region_splits.front();
  for (const char* marker : {"fb1", "fb2a", "fb2b", "fb3"}) {
    EXPECT_GT(countFieldRefs(split, marker), 0u) << marker;
    EXPECT_EQ(countFieldRefs(res.main_method, marker), 0u) << marker;
  }
  EXPECT_EQ(mt::countOpcode(split, OPCODE_ADD_INT), 0u);
  EXPECT_EQ(mt::countOpcode(res.main_method, OPCODE_ADD_INT), 1u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RefusedReturnAtFartherEndKeepsNearerRegion) {
  // The farther end returns a `PrintStream`, a type this test treats as
  // unloadable, so evaluation refuses that region. The nearer end at cold3
  // returns nothing, and that region still splits.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<uint64_t>::max();
  auto res = mt::runSplitter("(I)V", farthestBoundaryObjectCfg(20), cfg);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutTypeIllegal],
      1u)
      << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  for (const char* marker : {"fb1", "fb2a", "fb2b"}) {
    EXPECT_GT(countFieldRefs(split, marker), 0u) << marker;
  }
  EXPECT_EQ(countFieldRefs(split, "fb3"), 0u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RefusedReturnAtFartherEndKeepsNearerValueRegion) {
  // The farther end returns a `PrintStream`, which evaluation refuses. The
  // nearer end at cold3 returns the int `n`, and that region still splits.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<uint64_t>::max();
  auto res = mt::runSplitter("(I)V", farthestBoundaryIntThenObjectCfg(20), cfg);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutTypeIllegal],
      1u)
      << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype()->str(), "I");
  for (const char* marker : {"fb1", "fb2a", "fb2b"}) {
    EXPECT_GT(countFieldRefs(split, marker), 0u) << marker;
  }
  EXPECT_EQ(countFieldRefs(split, "fb3"), 0u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_FarthestBoundaryDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    auto cfg = mt::regionTestConfig();
    return mt::runSplitter("(I)V", farthestBoundaryCfg(20), cfg, prefix);
  });
  EXPECT_TRUE(ok);
}

// ---- Farthest-fitting boundary -------------------------------------

namespace {
// hot -> cold1(defines v1, branches) -> {cold2|cold3} -> cold4(defines v2) ->
// hot_rejoin(uses v1,v2). The arms of cold1 meet again at cold4, the first
// block every path from cold1 reaches, and only v1 is live there. Ending at
// the farther hot_rejoin would leave both v1 and v2 live. With the array
// returns off, a region returns at most one value, so it ends at cold4 and
// takes {cold1,cold2,cold3}.
std::string boundaryDiamondCfg(size_t body = 30) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v1 0)\n  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold1
      // Each cold block gets its own marker prefix, so a test can tell where
      // the region ended. With one shared prefix, every cold block would write
      // the same fields and the end would not be visible.
      << mt::sputChain(body, "bd1") << "  (add-int v1 v0 v0)\n"
      << "  (if-eqz v0 :cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold2
      << mt::sputChain(body, "bd2") << "  (goto :cold4)\n"
      << "  (:cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" // cold3
      << mt::sputChain(body, "bd3") << "  (goto :cold4)\n"
      << "  (:cold4)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n" // cold4
      << mt::sputChain(body, "bd4") << "  (add-int v2 v0 v0)\n"
      << "  (:hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v1 v2)\n"
      // The rest of the method. A suffix from cold1 would take cold4, which
      // the region leaves behind, but it would also have to copy this hot
      // code. At the OAT weight, that copy costs at least as much as taking
      // cold4 saves.
      << mt::hotContinuation(15 * mt::kRealisticCodeUnits)
      << "  (return-void)\n)\n";
  return oss.str();
}
} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_FarthestFittingRetreatsAndAdmits) {
  // A region returns at most one value when every array return is off. Only
  // v1 is live at cold4, so the region ends there and is split. With one array
  // return on, a region may return up to `max_region_outputs` values and the
  // farther boundary fits.
  auto single_value = mt::without(mt::kMultiOutputTiers);
  auto res = mt::runSplitter("(I)V", boundaryDiamondCfg(), single_value);
  ASSERT_EQ(res.region_splits.size(), 1u);
  // Check where the region ended, not only that it was split. Ending at cold4
  // means the split holds cold1 but not cold4. A region that took cold4 too
  // would still give one split, so the count alone would miss it.
  auto* split = res.region_splits.front();
  EXPECT_GT(countFieldRefs(split, "bd1"), 0u)
      << "split does not reach the first cold block";
  EXPECT_EQ(countFieldRefs(split, "bd4"), 0u)
      << "split extended past the retreat boundary to the far cold block";
  EXPECT_GT(countFieldRefs(split, "bd2"), 0u);
  EXPECT_GT(countFieldRefs(split, "bd3"), 0u);
}

namespace {
// `boundaryDiamondCfg` with a float v1 and an int v2. At cold4 only v1 is
// live, which the split returns directly. At hot_rejoin both are live, and no
// array holds a float and an int together.
std::string boundaryDiamondMixedCfg(size_t body = 30) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (const v1 0)\n  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" // cold1
      << mt::sputChain(body, "bd1") << "  (int-to-float v1 v0)\n"
      << "  (if-eqz v0 :cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" // cold2
      << mt::sputChain(body, "bd2") << "  (goto :cold4)\n"
      << "  (:cold3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" // cold3
      << mt::sputChain(body, "bd3") << "  (goto :cold4)\n"
      << "  (:cold4)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n" // cold4
      << mt::sputChain(body, "bd4") << "  (add-int v2 v0 v0)\n"
      << "  (:hot_rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-float v1 v1 v1)\n"
      << "  (add-int v0 v2 v2)\n"
      << mt::hotContinuation(15 * mt::kRealisticCodeUnits)
      << "  (return-void)\n)\n";
  return oss.str();
}
} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       FarthestUnpackableBoundaryKeepsNearerRegion) {
  // The farther end returns a float and an int. No typed array packs them,
  // and with boxing off no array return does. The nearer end returns the float
  // alone, so that region still splits.
  auto res = mt::runSplitter("(I)V", boundaryDiamondMixedCfg(),
                             mt::without({"region_multi_boxed_array"}));
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_GT(countFieldRefs(split, "bd1"), 0u);
  EXPECT_GT(countFieldRefs(split, "bd2"), 0u);
  EXPECT_GT(countFieldRefs(split, "bd3"), 0u);
  EXPECT_EQ(countFieldRefs(split, "bd4"), 0u);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_FarthestFittingDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    auto c = mt::regionTestConfig();
    return mt::runSplitter("(I)V", boundaryDiamondCfg(), c, prefix);
  });
  EXPECT_TRUE(ok);
}

// =================================================================
// Switch groups whose cases have different continuations
// =================================================================

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinAggregatesWithFlag) {
  // With the flag, the cold cases form one switch group by their switch alone,
  // with one call block per continuation; each case goes back through the call
  // block for its continuation.
  auto off = mt::without({"region_aggregation_different_rejoin"});
  auto on = mt::regionTestConfig();
  auto res_off = mt::runSplitter("(I)V", switchDiffRejoinCfg(2, 20), off);
  auto res_on = mt::runSplitter("(I)V", switchDiffRejoinCfg(2, 20), on);
  EXPECT_EQ(res_off.region_splits.size(), 2u);
  EXPECT_LT(res_on.region_splits.size(), res_off.region_splits.size())
      << "different-rejoin merging should merge different-rejoin cases: off="
      << res_off.region_splits.size() << " on=" << res_on.region_splits.size();
  EXPECT_GE(res_on.region_splits.size(), 1u);
}

// Each grouped case key's switch edge enters the call block for that case's
// continuation, which calls the split and then jumps to that continuation. Here
// every case has a continuation of its own.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinLaunchpadsGoToTheirOwnRejoin) {
  // No suffix may take a case's continuation and the code after it.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<size_t>::max();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", switchDiffRejoinCfg(2, 20), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  auto* sw = findSwitchBlock(res.main_method);
  ASSERT_NE(sw, nullptr);
  size_t launchpads = 0;
  for (auto* e : sw->succs()) {
    if (!e->case_key()) {
      continue;
    }
    auto* lp = e->target();
    bool calls_split = false;
    for (const auto& mie : InstructionIterable(lp)) {
      calls_split |= mie.insn->has_method() && mie.insn->get_method() == split;
    }
    EXPECT_TRUE(calls_split) << "key " << *e->case_key();
    auto* rejoin = lp->goes_to();
    ASSERT_NE(rejoin, nullptr);
    std::vector<std::string> fields;
    for (const auto& mie : InstructionIterable(rejoin)) {
      if (mie.insn->has_field()) {
        fields.push_back(mie.insn->get_field()->get_name()->str_copy());
      }
    }
    EXPECT_EQ(fields,
              std::vector<std::string>{"rejoin" +
                                       std::to_string(*e->case_key()) + "_0"})
        << "key " << *e->case_key();
    ++launchpads;
  }
  EXPECT_EQ(launchpads, 2u);
}

// Each case gives two regions that return no value, ending at its join and at
// its continuation. The switch group takes each case once, by the region that
// ends at its continuation.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinFanTakesEachCaseOnce) {
  // No suffix may take a case's continuation and the code after it.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_split_size = std::numeric_limits<size_t>::max();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", switchDiffRejoinColdJoinCfg(2, 20), cfg);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  for (const char* marker : {"case0", "case1", "join0", "join1"}) {
    EXPECT_GT(countFieldRefs(split, marker), 0u) << marker;
    EXPECT_EQ(countFieldRefs(res.main_method, marker), 0u) << marker;
  }
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinAggregateIsValidRegionSplit) {
  // The split of a switch group whose cases have different continuations must
  // pass the IRTypeChecker run before emission (no abort) and be a $region
  // split that is never Hot.
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", switchDiffRejoinCfg(2, 20), cfg);
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

namespace {

// Two cold switch cases with different continuations, each reading `live_ins`
// int registers besides the switch selector, so their split takes
// `live_ins + 1` arguments and has one call block per case.
std::string diffRejoinFanWithLiveIns(size_t live_ins) {
  std::ostringstream oss;
  oss << "(\n";
  for (size_t r = 0; r <= live_ins; ++r) {
    oss << "  (load-param v" << r << ")\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "spillHot") << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (goto :end)\n";
  for (size_t i = 0; i < 2; ++i) {
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + i) << " (0.0 0.0))\n";
    for (size_t r = 1; r <= live_ins; ++r) {
      oss << "  (sput v" << r << " \"LFoo;.spillIn" << i << "_" << r
          << ":I\")\n";
    }
    oss << mt::sputChain(20, i == 0 ? "spillA" : "spillB") << "  (goto :rejoin"
        << i << ")\n";
  }
  for (size_t i = 0; i < 2; ++i) {
    oss << "  (:rejoin" << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (4 + i) << " (1.0 1.0))\n"
        << "  (add-int v0 v0 v0)\n"
        << "  (goto :end)\n";
  }
  oss << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
      // The rest of the method, which a suffix taking a case has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

// The dex growth `split_net_saving` charges the switch group of
// `diffRejoinFanWithLiveIns(live_ins)`.
int64_t diffRejoinFanDexAdded(size_t live_ins,
                              const method_splitting_impl::Config& cfg) {
  const auto code = diffRejoinFanWithLiveIns(live_ins);
  std::string sig = "(";
  for (size_t r = 0; r <= live_ins; ++r) {
    sig += "I";
  }
  sig += ")V";
  auto res = mt::runSplitter(sig, code, cfg);
  for (const auto& fan : mt::fanEvaluations(res)) {
    if (fan.terms) {
      return fan.terms->dex_added;
    }
  }
  ADD_FAILURE() << "the fan is never evaluated" << mt::describeSelection(res);
  return 0;
}

} // namespace

// Six argument registers need an invoke/range, whose spill moves are paid in
// every call block, and a switch group whose cases have different continuations
// has one call block per continuation. Going from five argument registers (no
// spill) to six costs one more load-param and six spill moves in each of the
// switch group's two call blocks.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinChargesTheRangeSpillAtEveryLaunchpad) {
  auto cfg = mt::regionTestConfig();
  // Above either case alone, below the aggregate.
  cfg.min_region_evicted_code_units = 59;
  // No suffix may take the cases.
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  const int64_t no_spill = diffRejoinFanDexAdded(4, cfg);
  const int64_t spill = diffRejoinFanDexAdded(5, cfg);
  constexpr int64_t kArgRegs = 6;
  constexpr int64_t kLaunchpads = 2;
  EXPECT_EQ(
      spill - no_spill,
      static_cast<int64_t>(cfg.net_cu_load_param) + kArgRegs * kLaunchpads);
}

namespace {

// Two cold switch cases, `a` falling through into `b`: `a` continues at `b`'s
// head, and `b` at `end`. The continuations differ, so grouping by the switch
// alone puts both cases in one switch group.
std::string fallThroughFanCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (switch v0 (:a :b))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(1, "dflt") << "  (goto :end)\n"
      << "  (:a 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights
      << ")\n"
      // No terminator: `a` falls through into `b`. A `goto :b` is not
      // possible: the IR assembler refuses a label that is both a switch-case
      // target and a branch target.
      << mt::sputChain(20, "caseA") << "  (:b 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseB") << "  (goto :end)\n"
      << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

// A case that falls through into another grouped case shares its split. The
// split runs on from `a` into `b`, and the call block for `a` continues at
// `end`, where `b` continues, so the host runs neither case again.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinFanTakesACaseThatFallsThrough) {
  auto res =
      mt::runSplitter("(I)V", fallThroughFanCfg(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* split = res.region_splits.front();
  EXPECT_GT(countFieldRefs(split, "caseA"), 0u) << show(split);
  EXPECT_GT(countFieldRefs(split, "caseB"), 0u) << show(split);
  EXPECT_EQ(countFieldRefs(res.main_method, "caseA"), 0u)
      << show(res.main_method->get_code()->cfg());
  EXPECT_EQ(countFieldRefs(res.main_method, "caseB"), 0u)
      << show(res.main_method->get_code()->cfg());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "")
      << show(res.main_method->get_code()->cfg());
  EXPECT_EQ(mt::typeCheckFailure(split), "") << show(split);
}

namespace {

// Three cold switch cases: `b` and `c` continue at `end`, and `a` continues
// elsewhere -- at its own continuation `ra`, or, when `a_falls_through`, at
// `b`'s head, inside `b`'s region. The cases sort a, b, c by head id, so `b`
// and `c`, which share a continuation, are not a prefix of the cases.
std::string mixedRejoinFanCfg(bool a_falls_through) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (switch v0 (:a :b :c))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(1, "dflt") << "  (goto :end)\n"
      << "  (:a 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseA") << (a_falls_through ? "" : "  (goto :ra)\n")
      << "  (:b 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseB") << "  (goto :end)\n"
      << "  (:c 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseC") << "  (goto :end)\n";
  if (!a_falls_through) {
    oss << "  (:ra)\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kHotWeights << ")\n"
        << "  (add-int v0 v0 v0)\n"
        << "  (goto :end)\n";
  }
  oss << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// Whether `res` evaluated a switch group of exactly the cases whose heads write
// the fields `<cases[0]>_*`, `<cases[1]>_*`, ..., in head order.
bool evaluatedFanOf(const mt::SplitResult& res,
                    std::initializer_list<std::string_view> cases) {
  const auto marks_of = [&](cfg::BlockId head) -> std::string {
    auto it = res.block_markers.find(head);
    return it == res.block_markers.end() || it->second.empty()
               ? std::string()
               : it->second.front();
  };
  for (const auto& fan : mt::fanEvaluations(res)) {
    if (fan.heads.size() != cases.size()) {
      continue;
    }
    size_t i = 0;
    bool all = true;
    for (auto name : cases) {
      all &= marks_of(fan.heads[i++]).find(name) != std::string::npos;
    }
    if (all) {
      return true;
    }
  }
  return false;
}

// Four cold switch cases: `a` falls through into `b`; `b` and `c` continue at
// `end`, `d` at its own hot block `rd`.
std::string fallThroughIntoMixedFanCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (switch v0 (:a :b :c :d))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kHotWeights << ")\n"
      << mt::sputChain(1, "dflt") << "  (goto :end)\n"
      << "  (:a 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseA") << "  (:b 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseB") << "  (goto :end)\n"
      << "  (:c 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseC") << "  (goto :end)\n"
      << "  (:d 3)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 " << mt::kColdWeights << ")\n"
      << mt::sputChain(20, "caseD") << "  (goto :rd)\n"
      << "  (:rd)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 " << mt::kHotWeights << ")\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :end)\n"
      << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

// Grouping cases by their switch alone adds candidates; it must not take away
// the switch group of cases with one continuation. Here `b` and `c` share
// `end`, which is all `region_aggregation` needs, and that switch group is
// still a candidate with `region_aggregation_different_rejoin` on.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinKeepsTheFanOfCasesSharingARejoin) {
  for (bool a_falls_through : {false, true}) {
    SCOPED_TRACE(a_falls_through ? "a falls through into b"
                                 : "a has its own rejoin");
    const auto code = mixedRejoinFanCfg(a_falls_through);
    auto off = mt::runSplitter(
        "(I)V", code, mt::without({"region_aggregation_different_rejoin"}));
    auto on = mt::runSplitter("(I)V", code, mt::regionTestConfig());
    ASSERT_TRUE(evaluatedFanOf(off, {"caseB", "caseC"}))
        << mt::describeSelection(off);
    EXPECT_TRUE(evaluatedFanOf(on, {"caseB", "caseC"}))
        << mt::describeSelection(on);
  }
}

// A case that falls through into another stays in a switch group whose other
// cases have different continuations: `a` falls through into `b`, and the
// switch group of all four cases continues at `end` for `a`, `b` and `c`, and
// at `rd` for `d`.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinFanKeepsACaseThatFallsThrough) {
  auto res = mt::runSplitter("(I)V", fallThroughIntoMixedFanCfg(),
                             mt::regionTestConfig());
  EXPECT_TRUE(evaluatedFanOf(res, {"caseA", "caseB", "caseC", "caseD"}))
      << mt::describeSelection(res);
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiffRejoinDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    auto cfg = mt::regionTestConfig();
    return mt::runSplitter("(I)V", switchDiffRejoinCfg(2, 20), cfg, prefix);
  });
  EXPECT_TRUE(ok);
}

// hot -> cold A -> cold B -> hot. A region's head must be a cold block with a
// hot predecessor, so A can be a head and B, which only A feeds, cannot. B
// still leaves the host: the region grown from A takes it along.
namespace {
std::string coldFedChainCfg() {
  std::ostringstream oss;
  oss << "(\n"
      << "  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "hf")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "colda", "v0")
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(mt::kOversizeCodeUnits, "coldb", "v0")
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n"
      << ")\n";
  return oss.str();
}
} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       ColdBlockFedOnlyByColdCodeIsNoSeedButLeavesWithTheRegion) {
  auto res = mt::runSplitter("(I)V", coldFedChainCfg(), mt::regionTestConfig());
  const std::vector<std::string> markers{"colda", "coldb"};

  auto colda = mt::dispositionOfSeedWith(res, "colda");
  ASSERT_TRUE(colda.has_value()) << mt::describeSeeds(res);
  // Check that A is admitted, not only that it is not refused for one reason:
  // that weaker check would pass if A were refused for another reason, and the
  // checks below would then test a region that is never split.
  EXPECT_TRUE(colda->admitted())
      << "the hot-fed block should still be an admitted seed"
      << mt::describeSeeds(res);

  // No hot block feeds B, so it is no candidate head: no record, no outcome.
  EXPECT_FALSE(mt::dispositionOfSeedWith(res, "coldb").has_value())
      << mt::describeSeeds(res);

  // B is no head, yet it leaves the host inside A's region: having no record of
  // its own does not keep a block in the host.
  const size_t colda_in_split =
      mt::countFieldRefsIn(res, "colda", mt::Where::RegionSplits);
  const size_t coldb_in_split =
      mt::countFieldRefsIn(res, "coldb", mt::Where::RegionSplits);
  EXPECT_GT(colda_in_split, 0u)
      << "the hot-fed seed's own code did not reach a split"
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
  EXPECT_GT(coldb_in_split, 0u)
      << "the cold-fed block, which is no seed, was left in the host, so "
         "growth does not carry it out with the region"
      << mt::describeSeeds(res) << mt::describePlacement(res, markers);
}

// A value the region passes to a `(B)V` and to a `(C)V` call. On the hot side
// it holds the constant 5 or 7, which ART accepts for both, but no parameter
// type is accepted by both calls: `I` by neither, `Z` would not take the
// constant. The candidate must be refused rather than typed `I`.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_ByteAndCharDemandsRefuseTheParameter) {
  std::string code = R"(
    (
      (load-param v1)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (const v0 5)
      (if-eqz v1 :c)
      (.src_block "LFoo;.bar:(I)V" 5 (1.0 1.0))
      (const v0 7)
      (:c)
      (.src_block "LFoo;.bar:(I)V" 6 (1.0 1.0))
      (if-eqz v1 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(20, "", "v1") +
                     R"(
      (invoke-static (v0) "LFoo;.takeByte:(B)V")
      (invoke-static (v0) "LFoo;.takeChar:(C)V")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (sput v1 "LFoo;.r:I")
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      1u)
      << mt::describeSelection(res);
  EXPECT_TRUE(res.region_splits.empty());
}

// An argument whose only use in the region is `sput-boolean`. ART accepts any
// integral value for a primitive put, so the host's `add-int` result is stored
// as is; but a parameter declared `Z` would make the call block pass that int
// where `Z` is required, which ART rejects. The parameter is `I`.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_NarrowPutTypesTheParameterInt) {
  std::string code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (add-int v2 v0 v0)
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      )" + mt::sputChain(40, "", "v0") +
                     R"(
      (sput-boolean v2 "LFoo;.z:Z")
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(show(res.region_splits.front()->get_proto()), "(II)V");
}

namespace {

// A switch whose two cold cases and its cold default all have one hot
// continuation, beside one hot case. The switch group takes the default with
// the cold cases.
std::string groupedDefaultFanCfg(size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (switch v0 (:case0 :case1 :hot))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "dflt") << "  (goto :rejoin)\n";
  for (size_t i = 0; i < 2; ++i) {
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "fan" + std::to_string(i))
        << "  (goto :rejoin)\n";
  }
  oss << "  (:hot 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << "  (add-int v0 v0 v0)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_GroupedDefaultDeletesGroupedKeysInTheHost) {
  // When the switch group takes the switch's default too, the grouped case keys
  // can simply go: they fall through to the default, which now goes to the call
  // block. The host switch keeps only the hot key, before any later pass cleans
  // up.
  auto res =
      mt::runSplitter("(I)V", groupedDefaultFanCfg(20), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  for (const auto* marker : {"dflt", "fan0", "fan1"}) {
    EXPECT_EQ(mt::countFieldRefsIn(res, marker, mt::Where::RegionSplits), 20u)
        << marker;
  }
  auto* sw = findSwitchBlock(res.main_method);
  ASSERT_NE(sw, nullptr);
  auto keys = rawSwitchKeys(sw);
  std::sort(keys.begin(), keys.end());
  EXPECT_EQ(keys, (std::vector<std::optional<int32_t>>{std::nullopt, 2}));
}

namespace {

// A switch whose two cold cases continue at the same block, beside a hot case
// and a hot default. Each block writes its own field marker.
std::string ungroupedDefaultFanCfg(size_t body_instrs) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (switch v0 (:case0 :hot1 :case2))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << mt::sputChain(1, "hotDefault") << "  (goto :rejoin)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fan0") << "  (goto :rejoin)\n"
      << "  (:hot1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << mt::sputChain(1, "hotCase") << "  (goto :rejoin)\n"
      << "  (:case2 2)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "fan2") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      << mt::sputChain(1, "after") << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_UngroupedDefaultRetargetsGroupedKeys) {
  // A switch group that leaves the default in the host keeps the host switch
  // and points each grouped key at the call block, so every cold case is still
  // entered by its own key. Deleting the grouped keys instead would send them
  // to the hot default, and the cold cases would never run.
  std::map<std::optional<int32_t>, cfg::BlockId> target_before;
  auto before_split = [&](DexMethod* method) {
    auto* sw = findSwitchBlock(method);
    ASSERT_NE(sw, nullptr);
    for (auto* e : sw->succs()) {
      target_before[e->case_key()] = e->target()->id();
    }
  };
  // No suffix split: one would retarget the hot case's and the default's edges
  // after the switch group, and the targets checked are the ones the switch
  // group leaves.
  auto config = mt::regionTestConfig();
  config.min_hot_split_size = config.min_hot_cold_split_size =
      config.min_cold_split_size = config.min_suffix_sub_floor_split_size =
          1000;
  auto res = mt::runSplitter("(I)V", ungroupedDefaultFanCfg(20), config, "LFoo",
                             {}, before_split);
  ASSERT_EQ(res.region_splits.size(), 1u);
  ASSERT_TRUE(res.suffix_splits.empty());
  ASSERT_TRUE(hasAggregateMarkers(res, "fan0", "fan2"));
  auto* sw = findSwitchBlock(res.main_method);
  ASSERT_NE(sw, nullptr);
  auto keys = rawSwitchKeys(sw);
  std::sort(keys.begin(), keys.end());
  EXPECT_EQ(keys, (std::vector<std::optional<int32_t>>{std::nullopt, 0, 1, 2}));
  // The grouped keys 0 and 2 enter the call block; the hot key 1 and the
  // default keep the targets they had.
  const auto* split = res.region_splits.front();
  auto invokes_split = [split](cfg::Block* b) {
    for (const auto& mie : ir_list::InstructionIterable(b)) {
      if (mie.insn->has_method() && mie.insn->get_method() == split) {
        return true;
      }
    }
    return false;
  };
  for (auto* e : sw->succs()) {
    const auto key = e->case_key();
    if (key == 0 || key == 2) {
      EXPECT_TRUE(invokes_split(e->target())) << "key " << *key;
    } else {
      EXPECT_EQ(e->target()->id(), target_before.at(key))
          << "key " << (key ? std::to_string(*key) : "default");
    }
  }
}

namespace {

// A candidate with only what `precedes_by_identity` reads.
struct IdentityOnly {
  bool sw;
  size_t ident;
  std::vector<cfg::BlockId> heads;
  bool is_switch() const { return sw; }
  size_t id() const { return ident; }
  std::vector<cfg::BlockId> head_ids() const { return heads; }
  size_t blocks{0};
  size_t region_block_count() const { return blocks; }
};

} // namespace

// Every switch group off one switch shares its `id()`, so two such groups are
// told apart by their heads' ids. Without that the order is not total, and
// which switch group selection keeps depends on the order the candidates arrive
// in.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOutAgg_FansOffOneSwitchAreOrderedByHeads) {
  const IdentityOnly a{true, 7, {3, 4}};
  const IdentityOnly b{true, 7, {5, 6}};
  EXPECT_TRUE(msi::precedes_by_identity(a, b));
  EXPECT_FALSE(msi::precedes_by_identity(b, a));
}

// One head can give two regions: one that returns a value and a nearer one that
// returns none. They are told apart by size, the nearer, smaller one first.
TEST_F(MethodSplitterRegionNoLiveOutTest, RegionsOfOneSeedAreOrderedBySize) {
  const IdentityOnly near{false, 3, {3}, 2};
  const IdentityOnly far{false, 3, {3}, 4};
  EXPECT_TRUE(msi::precedes_by_identity(near, far));
  EXPECT_FALSE(msi::precedes_by_identity(far, near));
}

namespace {

// The ratio caps and per-split scoring costs at their default values, so the
// overhead-ratio sweep steps through 0.01 and 0.02 for a hot host.
msi::Config defaultSweepConfig() {
  auto cfg = mt::regionTestConfig();
  const msi::Config defaults;
  cfg.max_overhead_ratio = defaults.max_overhead_ratio;
  cfg.max_hot_overhead_ratio = defaults.max_hot_overhead_ratio;
  cfg.max_huge_overhead_ratio = defaults.max_huge_overhead_ratio;
  cfg.cost_split_method = defaults.cost_split_method;
  cfg.cost_split_switch = defaults.cost_split_switch;
  cfg.cost_split_switch_case = defaults.cost_split_switch_case;
  // No Hot or Cold suffix of these hosts reaches its floor.
  cfg.min_hot_split_size = 1000;
  cfg.min_cold_split_size = 1000;
  return cfg;
}

// A hot host of about 2000 code units: a hot prefix, then `middle`, then a
// hot switch on v1 whose default and two keys go to cold, returning tails of
// 60 code units each.
std::string sweepHost(std::string_view middle) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 0 " << mt::kHotWeights << ")\n"
      << mt::sizedChain(1700, "hot") << middle
      << "  (.src_block \"LFoo;.bar:(II)V\" 20 " << mt::kHotWeights << ")\n"
      << "  (switch v1 (:t1 :t2))\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 21 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(60, "td") << "  (return-void)\n"
      << "  (:t1 1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 22 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(60, "ta") << "  (return-void)\n"
      << "  (:t2 2)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 23 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(60, "tb") << "  (return-void)\n)\n";
  return oss.str();
}

// An arm of 100 code units rejoining the code after it: a cold region, or
// hot code that is no candidate.
std::string sweepRegion(bool cold) {
  std::ostringstream oss;
  oss << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 1 "
      << (cold ? mt::kColdWeights : mt::kHotWeights) << ")\n"
      << mt::sizedChain(100, "region") << "  (:rejoin)\n";
  return oss.str();
}

// A switch group of two cold cases of 60 code units each, continuing at the hot
// code after the switch.
std::string sweepFan() {
  std::ostringstream oss;
  oss << "  (switch v0 (:c0 :c1))\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (goto :rejoin)\n"
      << "  (:c0 0)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(60, "fan0") << "  (goto :rejoin)\n"
      << "  (:c1 1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 4 " << mt::kColdWeights << ")\n"
      << mt::sizedChain(60, "fan1") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n";
  return oss.str();
}

} // namespace

// Regions are not part of the overhead-ratio sweep, which stops at the first
// ratio that yields a candidate. A single region's scoring overhead is 16 code
// units of a 2000-unit host (0.008), which passes at the first ratio, 0.01. The
// suffix split of the switch's tails costs 26 (0.013), which passes only at the
// second, 0.02. If the region were in the sweep, it would end the sweep at
// 0.01, and that suffix split would never be scored.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_RegionDoesNotEndTheSuffixSweep) {
  auto cfg = defaultSweepConfig();
  // Each tail alone is below the suffix floor; two together clear it. The sweep
  // admits by size alone, so the suffix net-saving checks, which lower the
  // floors and admit by net saving, are off.
  cfg.min_hot_cold_split_size = 100;
  cfg.suffix_net_gate = false;
  cfg.suffix_net_gate_cold = false;
  for (bool with_region : {false, true}) {
    auto res =
        mt::runSplitter("(II)V", sweepHost(sweepRegion(with_region)), cfg);
    EXPECT_EQ(res.stats.split_count_switches, 1u)
        << (with_region ? "with" : "without") << " the region"
        << mt::splitSignature(res);
    if (with_region) {
      EXPECT_EQ(res.region_splits.size(), 1u) << mt::splitSignature(res);
    }
  }
}

// The other direction: a suffix the sweep admits at the first ratio does not
// hide a switch group, which is scored outside the sweep. Each case alone is
// below the region floor.
TEST_F(MethodSplitterRegionNoLiveOutTest, NoLiveOutAgg_SuffixDoesNotHideAFan) {
  auto cfg = defaultSweepConfig();
  cfg.min_region_evicted_code_units = 64;
  std::ostringstream tail;
  tail << "  (.src_block \"LFoo;.bar:(II)V\" 10 " << mt::kHotWeights << ")\n"
       << "  (if-eqz v1 :tail)\n"
       << "  (.src_block \"LFoo;.bar:(II)V\" 11 " << mt::kHotWeights << ")\n"
       << "  " << mt::nonMergeableRejoin() << "\n  (return-void)\n"
       << "  (:tail)\n"
       << "  (.src_block \"LFoo;.bar:(II)V\" 12 " << mt::kColdWeights << ")\n"
       << mt::sizedChain(100, "tail") << "  (return-void)\n";
  for (bool with_tail : {false, true}) {
    std::ostringstream oss;
    oss << "(\n  (load-param v0)\n  (load-param v1)\n"
        << "  (.src_block \"LFoo;.bar:(II)V\" 0 " << mt::kHotWeights << ")\n"
        << mt::sizedChain(1700, "hot") << sweepFan()
        << "  (.src_block \"LFoo;.bar:(II)V\" 5 " << mt::kHotWeights << ")\n";
    if (with_tail) {
      oss << tail.str();
    } else {
      oss << "  " << mt::nonMergeableRejoin() << "\n  (return-void)\n";
    }
    oss << ")\n";
    auto res = mt::runSplitter("(II)V", oss.str(), cfg);
    EXPECT_TRUE(hasAggregateMarkers(res, "fan0", "fan1"))
        << (with_tail ? "with" : "without") << " the tail"
        << mt::splitSignature(res);
    if (with_tail) {
      EXPECT_EQ(mt::countFieldRefsIn(res, "tail", mt::Where::SuffixSplits),
                mt::countFieldRefsIn(res, "tail", mt::Where::AllSplits))
          << mt::splitSignature(res);
      EXPECT_GT(mt::countFieldRefsIn(res, "tail", mt::Where::SuffixSplits), 0u)
          << mt::splitSignature(res);
    }
  }
}

// The order of two ranks. Net-saving ranks go first, then the larger key. On an
// equal net saving, a suffix goes before a region. In selection only, of two
// suffixes with an equal key, the one holding more nodes goes first.
TEST_F(MethodSplitterRegionNoLiveOutTest, SelectionRankOrder) {
  const auto rank = [](bool net_tier, double key, bool is_region,
                       size_t suffix_nodes) {
    return msi::SelectionRank{.net_tier = net_tier,
                              .key = key,
                              .kind = is_region ? msi::SplitKind::Region
                                                : msi::SplitKind::Suffix,
                              .suffix_nodes = suffix_nodes};
  };
  const auto before = [](const msi::SelectionRank& a,
                         const msi::SelectionRank& b) {
    return std::is_lt(msi::compare_selection_rank(a, b)) &&
           std::is_gt(msi::compare_selection_rank(b, a));
  };
  EXPECT_TRUE(before(rank(true, -100, true, 0), rank(false, 1e9, false, 9)));
  EXPECT_TRUE(before(rank(true, 7, true, 0), rank(true, 5, false, 9)));
  EXPECT_TRUE(before(rank(true, 5, false, 1), rank(true, 5, true, 0)));
  EXPECT_TRUE(before(rank(true, 5, false, 3), rank(true, 5, false, 2)));
  EXPECT_TRUE(std::is_eq(msi::compare_selection_rank(rank(true, 5, true, 0),
                                                     rank(true, 5, true, 0))));
  // Emission does not prefer the suffix that holds more nodes.
  EXPECT_TRUE(std::is_eq(msi::compare_emission_rank(rank(false, 5, false, 3),
                                                    rank(false, 5, false, 2))));
}

TEST_F(MethodSplitterRegionNoLiveOutTest,
       NoLiveOut_DiscoveryRejectsHeadThatIsTheOnlyExit) {
  // The method never returns: every path ends in the cold `throw`, as after a
  // call that exits the process. That block is the method's only exit, so it
  // is the root of the post-dominator tree, its own immediate post-dominator,
  // and the host has no later block to continue at.
  const char* code = R"(
    (
      (load-param v0)
      (load-param-object v1)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 0 (1.0 1.0))
      (if-eqz v0 :cold)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 1 (1.0 1.0))
      (invoke-static (v0) "LFoo;.exit:(I)V")
      (:cold)
      (.src_block "LFoo;.bar:(ILjava/lang/RuntimeException;)V" 2 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (throw v1)
    ))";
  msi::Stats stats;
  EXPECT_TRUE(
      discoverRegions("(ILjava/lang/RuntimeException;)V", code, stats).empty());
  EXPECT_EQ(fateCount(stats, msi::CandidateFate::Discovery_NoRejoin), 1u);
}

// =================================================================
// Regions that contain a loop back edge
//
// A cold block that loops to itself is a `ReducedBlock` of its own, because
// the successor function the WTO uses in `ReducedControlFlowGraph` drops
// self-edges. A region may therefore take it even with `region_cyclic` off,
// which refuses only loops of several blocks. These tests check the two
// things that must hold when such a region is emitted.
// =================================================================

namespace {

// A cold `do {} while` as a single block: the hot entry branches in, the block
// branches back to itself, and falls through to its continuation. `v0` is only
// read, never defined, so the region returns no value.
std::string selfLoopColdCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(30, "selfloop") << "  (if-nez v0 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 " << mt::kHotWeights << ")\n"
      << "  " << mt::nonMergeableRejoin() << "\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

// A real hierarchy, so `type::check_cast(LSpkB;, LSpkA;)` is answerable from
// the scope. Without it the parameter type cannot be computed (nullptr) and
// the candidate is dropped for a test-environment reason rather than the one
// under test.
std::vector<DexClass*> make_back_edge_hierarchy() {
  ClassCreator a(DexType::make_type("LSpkA;"));
  a.set_super(type::java_lang_Object());
  auto* ca = a.create();
  ClassCreator b(DexType::make_type("LSpkB;"));
  b.set_super(DexType::make_type("LSpkA;"));
  auto* cb = b.create();
  // Returned for the caller to pass as `extra_classes`: the argument-type
  // `RefChecker` sees only classes in the stores, not every class that
  // `type_class` can find.
  return {ca, cb};
}

// `v0` enters the loop as an `LSpkA;`, and the loop reads it as one. The loop
// then overwrites it with an `LSpkB;`, reads that as an `LSpkB;`, and carries
// it back to its start on the back edge. The continuation reads only `v1`: an
// integer instruction on `v0` would refuse the region for an unrelated type
// conflict.
std::string selfLoopLiveInTypingCfg() {
  std::ostringstream oss;
  oss << "(\n  (load-param-object v0)\n"
      << "  (.src_block \"LFoo;.bar:(LSpkA;)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (const v1 0)\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (:loop)\n"
      << "  (.src_block \"LFoo;.bar:(LSpkA;)V\" 1 " << mt::kColdWeights << ")\n"
      << "  (invoke-static (v0) \"LFoo;.useA:(LSpkA;)V\")\n"
      << mt::sputChain(30, "", "v1")
      << "  (invoke-static () \"LFoo;.mkB:()LSpkB;\")\n"
      << "  (move-result-object v0)\n"
      << "  (invoke-virtual (v0) \"LSpkB;.useB:()V\")\n"
      << "  (if-nez v1 :loop)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(LSpkA;)V\" 2 " << mt::kHotWeights << ")\n"
      << "  (add-int v1 v1 v1)\n"
      << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

// The split takes the loop whole, its back edge included. The call block takes
// over every predecessor of the loop's head, so the host's copy of the loop is
// left unreachable and removed with the rest of the unreachable code.
TEST_F(MethodSplitterRegionNoLiveOutTest, BackEdge_SelfLoopRegionIsEmitted) {
  auto res = mt::runSplitter("(I)V", selfLoopColdCfg(), mt::regionTestConfig(),
                             "LBackEdgeK0");
  ASSERT_EQ(res.region_splits.size(), 1u);
  // The whole loop moved into the split: all 30 of its instructions are in the
  // split and none is left in the host, which keeps only the call. Both sides
  // are counted because "the split has some of the body" would also hold if the
  // loop had been torn in half.
  EXPECT_EQ(countFieldRefs(res.region_splits.front(), "selfloop"), 30u);
  EXPECT_EQ(countFieldRefs(res.main_method, "selfloop"), 0u);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

// A region parameter's type must describe the value the host passes in, not a
// value the region computes for itself. With a back edge, a definition inside
// the region also reaches its entry; letting that value's uses narrow the
// parameter type below the incoming value gives a split that verifies alone but
// a call the host's verifier rejects.
TEST_F(MethodSplitterRegionNoLiveOutTest,
       BackEdge_LiveInTypedByIncomingValueNotInLoopDef) {
  auto hierarchy = make_back_edge_hierarchy();
  auto res =
      mt::runSplitter("(LSpkA;)V", selfLoopLiveInTypingCfg(),
                      mt::regionTestConfig(), "LBackEdgeTyping", hierarchy);
  ASSERT_EQ(res.region_splits.size(), 1u);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  ASSERT_EQ(args->size(), 1u);
  // `LSpkB;` here would be the defect: the host holds an `LSpkA;` in that
  // register on entry to the loop.
  EXPECT_EQ(*args->begin(), DexType::make_type("LSpkA;"));
}
