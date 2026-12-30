/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Cold regions that compute one int-family or float value the host reads
// afterwards: the region's result. The split returns it, and the call block
// stores it into the host's register with a `move-result`.

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <limits>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>

#include "ControlFlow.h"
#include "DexClass.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "RedexTest.h"
#include "Show.h"
#include "SplitNetSaving.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionIntLiveOutTest : public RedexTest {};

namespace {

// A hot-cold-hot method whose cold block ends with `producer`, which writes v0.
// The continuation reads v0, so v0 is the region's result. The sputs before
// `producer` make the split save more than its call costs.
std::string intLiveOutFixture(std::string_view producer,
                              std::string_view sig = "(I)V") {
  std::string body;
  body.reserve(512);
  body += "  ";
  body += mt::sputChain(20, "");
  body += "  ";
  body.append(producer);
  body += "\n";
  return mt::hotColdHotCfg(body, sig);
}

// Walk a method's instructions in whichever form the code is currently in: the
// pass pipeline may have torn the cfg down, and iterating `code->cfg()` then
// silently visits nothing.
template <typename Fn>
void for_each_insn(DexMethod* m, Fn fn) {
  auto* code = m->get_code();
  if (code == nullptr) {
    return;
  }
  if (code->cfg_built()) {
    for (auto& mie : cfg::InstructionIterable(code->cfg())) {
      fn(mie.insn);
    }
  } else {
    for (auto& mie : ir_list::InstructionIterable(*code)) {
      fn(mie.insn);
    }
  }
}

size_t count_invokes_of(DexMethod* host, DexMethod* callee) {
  size_t n = 0;
  for_each_insn(host, [&](IRInstruction* insn) {
    if (opcode::is_a_method_invoke(insn->opcode()) &&
        insn->get_method() == callee) {
      ++n;
    }
  });
  return n;
}

// True when every invoke of `callee` in `host` is directly followed by a
// move-result, that is, when the host uses the split's return value. An invoke
// with nothing after it does not count as followed. With no invoke of `callee`
// at all the answer is vacuously true, so a call site that means "there is one
// and it is used" asserts the count separately with `count_invokes_of`.
bool invoke_is_followed_by_move_result(DexMethod* host, DexMethod* callee) {
  bool prev_was_invoke = false;
  bool ok = true;
  for_each_insn(host, [&](IRInstruction* insn) {
    if (prev_was_invoke) {
      ok = ok && opcode::is_a_move_result(insn->opcode());
      prev_was_invoke = false;
      return;
    }
    prev_was_invoke = opcode::is_a_method_invoke(insn->opcode()) &&
                      insn->get_method() == callee;
  });
  if (prev_was_invoke) {
    ok = false;
  }
  return ok;
}

// Cold switch cases that all have the same result register and type: a hot
// switch on v0 with `n_cases` cold cases, each writing an INT into v1, which
// their shared continuation reads. The default block also writes v1, so v1 is
// defined on every path to the continuation. `wide` makes the result a long in
// the pair v1/v2 instead.
std::string singleLiveOutSwitchFanCfg(size_t n_cases,
                                      size_t body_instrs,
                                      bool wide = false) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "k1Hot") << "  (switch v0 (";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << ":case" << i << (i + 1 < n_cases ? " " : "");
  }
  oss << "))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << (wide ? "  (const-wide v1 0)\n" : "  (const v1 0)\n")
      << "  (goto :rejoin)\n";
  for (size_t i = 0; i < n_cases; ++i) {
    oss << "  (:case" << i << " " << i << ")\n"
        << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + i) << " (0.0 0.0))\n"
        << mt::sputChain(body_instrs, "fan" + std::to_string(i))
        << (wide ? "  (int-to-long v1 v0)\n" : "  (add-int v1 v0 v0)\n")
        << "  (goto :rejoin)\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" " << (2 + n_cases) << " (1.0 1.0))\n"
      << (wide ? "  (long-to-int v0 v1)\n" : "  (add-int v0 v1 v1)\n")
      // The rest of the method, which a suffix taking a case has to copy.
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  return oss.str();
}

bool hasAggregateFanMarkers(const mt::SplitResult& res) {
  for (auto* split : res.region_splits) {
    auto names = mt::reachableFieldNames(split);
    bool saw_first = false;
    bool saw_second = false;
    for (const auto& name : names) {
      saw_first |= name.find("fan0") != std::string::npos;
      saw_second |= name.find("fan1") != std::string::npos;
    }
    if (saw_first && saw_second) {
      return true;
    }
  }
  return false;
}

} // namespace

// =================================================================
// Structural -- admission
// =================================================================

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_AdmitsAddInt) {
  auto res = mt::runSplitter("(I)V", intLiveOutFixture("(add-int v0 v0 v0)"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_int());
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_AdmitsFloat) {
  // A float result: the split must declare the exact return type `float`,
  // because returning a float through an int-typed proto fails verification.
  //
  // v0 stays an int throughout: the `if-eqz` and the int sputs read it. The
  // region writes a FLOAT into v1 with `int-to-float`, and the continuation
  // reads v1. A float in v0 would make the input itself type-inconsistent (a
  // float sput to an `:I` field), which the validator run before emission
  // rightly rejects. v1 is also defined as a float before the branch, so the
  // hot path that skips the region defines it too; otherwise the read in the
  // continuation would be a use without a def.
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (int-to-float v1 v0)\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (int-to-float v1 v0)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (add-float v1 v1 v1)\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::_float());
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_KilledWriterDoesNotContributeToRtype) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (int-to-float v1 v0)\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sizedChain(400, "killed") +
      "  (add-int v1 v0 v0)\n"
      "  (int-to-float v1 v0)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (add-float v2 v1 v1)\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_GT(mt::admittedSeeds(res), 0u);
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countOpcode(split, OPCODE_ADD_INT), 1u);
  EXPECT_EQ(mt::countOpcode(split, OPCODE_INT_TO_FLOAT), 1u);
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_float());
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_KilledWriterFoundAcrossBlocks) {
  // The last writer of v1, `int-to-float`, is two blocks above the hot block
  // after the region. The arms below it do not write v1, so it is the only
  // definition that reaches that block, and the earlier `add-int` of v1 must
  // not affect the return type.
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (int-to-float v1 v0)\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sizedChain(400, "head") +
      "  (add-int v1 v0 v0)\n"
      "  (int-to-float v1 v0)\n"
      "  (if-eqz v0 :arm_b)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" +
      mt::sizedChain(60, "arm_a") +
      "  (goto :rejoin)\n"
      "  (:arm_b)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
      mt::sizedChain(60, "arm_b") +
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      "  (add-float v2 v1 v1)\n"
      "  (return-void)\n"
      ")\n";
  // Suffixes are disabled so that none competes. A suffix from the cold head
  // would take every cold block, copy the continuation that the entry also
  // reaches, and keep the region out.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_GT(mt::admittedSeeds(res), 0u);
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countOpcode(split, OPCODE_ADD_INT), 1u);
  EXPECT_EQ(split->get_proto()->get_rtype(), type::_float());
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_LiveWritersOnBothArmsAreJoined) {
  // Both arms' writers reach the continuation, so the return type is the join
  // of byte and char, which is int. Collecting the writers of only one
  // predecessor would wrongly keep byte or char.
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (int-to-byte v1 v0)\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sizedChain(400, "join_head") +
      "  (if-eqz v0 :arm_char)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" +
      mt::sizedChain(60, "join_a") +
      "  (int-to-byte v1 v0)\n"
      "  (goto :rejoin)\n"
      "  (:arm_char)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
      mt::sizedChain(60, "join_b") +
      "  (int-to-char v1 v0)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      "  (add-int v2 v1 v1)\n"
      "  (return-void)\n"
      ")\n";
  // Suffixes are disabled so that none competes. A suffix from the cold head
  // would take every cold block, copy the continuation that the entry also
  // reaches, and keep the region out.
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_int());
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_AdmitsByteCharShort) {
  // Each narrowing conversion is admitted with its exact return type:
  // `art::declare_result` gives the producer's exact sub-int type. Byte, char
  // and short only: `v0` is an int throughout, so there is no boolean producer
  // here, and adding one would need a different fixture.
  const std::array<std::pair<const char*, DexType*>, 3> cases = {{
      {"(int-to-byte v0 v0)", type::_byte()},
      {"(int-to-char v0 v0)", type::_char()},
      {"(int-to-short v0 v0)", type::_short()},
  }};
  for (const auto& [producer, expected] : cases) {
    auto res = mt::runSplitter("(I)V", intLiveOutFixture(producer),
                               mt::regionTestConfig());
    ASSERT_EQ(res.region_splits.size(), 1u) << "producer=" << producer;
    EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), expected)
        << "producer=" << producer;
  }
}

// The result is `and-int` of a `char` and a `boolean` parameter. ART types a
// bitwise operation as boolean only when both operands are boolean, so the
// split's `return` presents an int, and a split declared to return `char` (the
// join of the operands) fails verification.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_MixedBitwiseWriterReturnsInt) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (load-param v4)\n"
      "  (.src_block \"LFoo;.bar:(CZ)V\" 0 (1.0 1.0))\n"
      "  (const v1 0)\n"
      "  (const v3 0)\n"
      "  (if-eqz v1 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(CZ)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (and-int v3 v0 v4)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(CZ)V\" 2 (1.0 1.0))\n"
      "  (add-int v2 v3 v3)\n"
      "  (sput v2 \"LFoo;.out:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(CZ)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_int())
      << show(res.region_splits.front());
}

namespace {

// How many markers with each prefix the region splits hold.
size_t markersInSplits(const mt::SplitResult& res, std::string_view prefix) {
  size_t n = 0;
  for (auto* split : res.region_splits) {
    for (const auto& name : mt::reachableFieldNames(split)) {
      n += name.starts_with(prefix) ? 1 : 0;
    }
  }
  return n;
}

} // namespace

// Two regions share register `v1`. The first region writes the constant 74 into
// it, and that value's only use is an `sput-char` in the second region, which
// needs only `int`, so the first region returns `int`. In the second region,
// `v1` is an argument that only the constants 65 and 74 reach, so ART types it
// there by their range rather than by a named type. The second region therefore
// declares its parameter as its uses need, `int`, not `char`, a type the range
// happens to fit (65 is also passed as a `char`). Both regions split, and the
// second one takes the `int` the first returns.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AConstantRangeDoesNotNarrowAParameter) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      // A hot path past both regions into the rest of the method, which a
      // suffix taking them has to copy.
      "  (if-ltz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 9 (1.0 1.0))\n"
      "  (const v1 65)\n"
      "  (invoke-static (v1) \"LFoo;.takeChar:(C)V\")\n"
      "  (if-eqz v0 :join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "first") +
      "  (const v1 74)\n"
      "  (:join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n" +
      mt::sputChain(20, "second") +
      "  (sput-char v1 \"LFoo;.c:C\")\n"
      "  (goto :rejoin)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      "  (add-int v0 v0 v0)\n" +
      mt::hotContinuation(4 * mt::kRealisticCodeUnits) +
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_GT(markersInSplits(res, "first"), 0u);
  EXPECT_GT(markersInSplits(res, "second"), 0u);
  for (auto* split : res.region_splits) {
    for (const auto* arg : *split->get_proto()->get_args()) {
      EXPECT_NE(arg, type::_char()) << show(split);
    }
  }
}

// `v1` reaches the region entry from the constants 200 and 65. Nothing in the
// region reads it, and the region overwrites it on only one path, so the split
// takes `v1` in and returns it unchanged on the other path. With no use inside
// the region, the constants' own uses would type it: 65 is also passed as a
// `byte`, so they say `byte`, which 200 does not fit. Instead, ART types `v1`
// at the entry by the constants' range, and the host passes it as is, so the
// parameter is `int`.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AnUndemandedConstantRangeLiveInIsInt) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (const v1 200)\n"
      "  (if-eqz v0 :join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      "  (const v1 65)\n"
      "  (invoke-static (v1) \"LFoo;.takeByte:(B)V\")\n"
      "  (:join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (if-nez v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      "  (const v1 7)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      "  (sput v1 \"LFoo;.out:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  ASSERT_EQ(res.region_splits.size(), 1u);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_EQ(std::count(args->begin(), args->end(), type::_byte()), 0)
      << show(res.region_splits.front()->get_proto());
}

// The same shape with float constants: `v1` reaches the region entry from two
// of them, nothing in the region reads it, and the continuation stores it into
// a float field. The constants' uses make it a float. Only an integral argument
// is retyped by the value it holds, so this one stays a float: the split takes
// and returns `float`.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AnUndemandedFloatLiveInStaysFloat) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (const v1 1069547520)\n" // 1.5f
      "  (if-eqz v0 :join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      "  (const v1 1075838976)\n" // 2.5f
      "  (:join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (if-nez v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      "  (const v1 1088421888)\n" // 7.0f
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      "  (sput v1 \"LFoo;.out:F\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  ASSERT_EQ(res.region_splits.size(), 1u);
  const auto* proto = res.region_splits.front()->get_proto();
  const auto* args = proto->get_args();
  EXPECT_EQ(std::count(args->begin(), args->end(), type::_float()), 1)
      << show(proto);
  EXPECT_EQ(proto->get_rtype(), type::_float()) << show(proto);
}

// `v1` reaches the region entry from an `and-int` of the constants 1 and 0,
// which ART types `boolean`, and from the constant 65, which is also passed as
// a `char`. Nothing in the region reads it. The constants' uses say `char`, but
// ART merges `boolean` with 65 into a type no `char` parameter accepts, so the
// host passes what the original method holds there, an `int`.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AnUndemandedLiveInIsTypedAsArtMergesIt) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (const v2 1)\n"
      "  (const v3 0)\n"
      "  (and-int v1 v2 v3)\n"
      "  (if-eqz v0 :join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      "  (const v1 65)\n"
      "  (invoke-static (v1) \"LFoo;.takeChar:(C)V\")\n"
      "  (:join)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (if-nez v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      "  (const v1 7)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      "  (sput v1 \"LFoo;.out:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  ASSERT_EQ(res.region_splits.size(), 1u);
  const auto* args = res.region_splits.front()->get_proto()->get_args();
  EXPECT_EQ(std::count(args->begin(), args->end(), type::_char()), 0)
      << show(res.region_splits.front()->get_proto());
}

// The first region writes the constant 74 into `v1`. The path that bypasses it
// holds 65 there, so where the paths meet, ART types `v1` by the two constants'
// values. Further down, a hot path redefines `v1` as a `char`, so at that merge
// ART types it `char`, and the second region, entered there, declares its
// parameter `char`. The constant's uses need only `int`, but returning it as
// `int` would make `v1` an `int` at the second region's entry. Returned as
// `char`, every type downstream stays the one the original method had, so both
// regions split.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_WritesAConstantBackAsTheTypeItMergesInto) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      // A hot path past both regions into the rest of the method, which a
      // suffix taking them has to copy.
      "  (if-ltz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 9 (1.0 1.0))\n"
      "  (const v1 65)\n"
      "  (if-eqz v0 :join1)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "first") +
      "  (const v1 74)\n"
      "  (:join1)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (add-int v2 v1 v1)\n"
      "  (sput v2 \"LFoo;.a:I\")\n"
      "  (if-nez v2 :join2)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      "  (int-to-char v1 v0)\n"
      "  (:join2)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n" +
      mt::sputChain(20, "second") +
      "  (add-int v2 v1 v1)\n"
      "  (sput v2 \"LFoo;.b:I\")\n"
      "  (goto :rejoin)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
      "  (sput v0 \"LFoo;.c:I\")\n" +
      mt::hotContinuation(4 * mt::kRealisticCodeUnits) +
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_GT(markersInSplits(res, "first"), 0u);
  EXPECT_GT(markersInSplits(res, "second"), 0u);
  for (auto* split : res.region_splits) {
    if (!mt::reachableFieldNames(split).empty() &&
        mt::reachableFieldNames(split).front().starts_with("first")) {
      EXPECT_EQ(split->get_proto()->get_rtype(), type::_char());
    }
  }
}

// The first region writes the constant 200 into `v1`, where 300 is held on the
// bypass. Downstream, one path merges `v1` with a `short` and another with a
// `char`, and the region entered at each declares its parameter that type. A
// constant in [128, 32767] merges into either, but no return type does: `short`
// with `char` is `int`. So the first region is refused, and the other two still
// split.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_RefusesAConstantThatMergesIntoShortAndChar) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (const v1 300)\n"
      "  (if-eqz v0 :join1)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "first") +
      "  (const v1 200)\n"
      "  (:join1)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (sput v0 \"LFoo;.a:I\")\n"
      "  (if-eqz v0 :b)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      "  (if-nez v1 :join_s)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      "  (int-to-short v1 v0)\n"
      "  (:join_s)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (0.0 0.0))\n" +
      mt::sputChain(20, "second") +
      "  (add-int v2 v1 v1)\n"
      "  (sput v2 \"LFoo;.b:I\")\n"
      "  (goto :rejoin)\n"
      "  (:b)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
      "  (if-nez v1 :join_c)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 7 (1.0 1.0))\n"
      "  (int-to-char v1 v0)\n"
      "  (:join_c)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 8 (0.0 0.0))\n" +
      mt::sputChain(20, "third") +
      "  (add-int v2 v1 v1)\n"
      "  (sput v2 \"LFoo;.d:I\")\n"
      "  (goto :rejoin)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 9 (1.0 1.0))\n"
      "  (sput v0 \"LFoo;.c:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(markersInSplits(res, "first"), 0u)
      << "a write-back that widens a downstream parameter was admitted";
  EXPECT_GT(markersInSplits(res, "second"), 0u);
  EXPECT_GT(markersInSplits(res, "third"), 0u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_ConstWriterTypedByTheRejoinsFirstUse) {
  // The region's only writer of the result register is a constant, so its type
  // comes from the constant's uses. Its one use is the first instruction of the
  // continuation, which needs `char`. That instruction is outside the region,
  // and the typing must still count it: skipped, the constant would have no use
  // and would come back as `int`. The call block would then store an `int` into
  // a register the continuation passes as a `char`, which ART's verifier
  // rejects hard and Redex's type checker does not see, because it treats every
  // integral type alike.
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (int-to-char v1 v0)\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (const v1 65)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (invoke-static (v1) \"Ljava/lang/Character;.valueOf:(C)"
      "Ljava/lang/Character;\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_char());
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_RejectsWideLong) {
  // A wide result: int-to-long writes v0/v1, and the continuation reads the low
  // half v0 as an int. The wide pair conflicts with that register class, so the
  // region is rejected.
  const char* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (sput v0 "LFoo;.b:I")
      (sput v0 "LFoo;.c:I")
      (sput v0 "LFoo;.d:I")
      (sput v0 "LFoo;.e:I")
      (sput v0 "LFoo;.f:I")
      (sput v0 "LFoo;.g:I")
      (sput v0 "LFoo;.h:I")
      (sput v0 "LFoo;.i:I")
      (sput v0 "LFoo;.j:I")
      (sput v0 "LFoo;.k:I")
      (sput v0 "LFoo;.l:I")
      (sput v0 "LFoo;.m:I")
      (sput v0 "LFoo;.n:I")
      (sput v0 "LFoo;.o:I")
      (sput v0 "LFoo;.p:I")
      (sput v0 "LFoo;.q:I")
      (sput v0 "LFoo;.r:I")
      (sput v0 "LFoo;.s:I")
      (sput v0 "LFoo;.t:I")
      (int-to-long v0 v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_RejectsWideDouble) {
  // int-to-double writes v0/v1, and the continuation reads the low half v0 as
  // an int. The wide pair conflicts with that register class, so the region is
  // rejected.
  const char* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(I)V" 1 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (sput v0 "LFoo;.b:I")
      (sput v0 "LFoo;.c:I")
      (sput v0 "LFoo;.d:I")
      (sput v0 "LFoo;.e:I")
      (sput v0 "LFoo;.f:I")
      (sput v0 "LFoo;.g:I")
      (sput v0 "LFoo;.h:I")
      (sput v0 "LFoo;.i:I")
      (sput v0 "LFoo;.j:I")
      (sput v0 "LFoo;.k:I")
      (sput v0 "LFoo;.l:I")
      (sput v0 "LFoo;.m:I")
      (sput v0 "LFoo;.n:I")
      (sput v0 "LFoo;.o:I")
      (sput v0 "LFoo;.p:I")
      (sput v0 "LFoo;.q:I")
      (sput v0 "LFoo;.r:I")
      (sput v0 "LFoo;.s:I")
      (sput v0 "LFoo;.t:I")
      (int-to-double v0 v0)
      (:rejoin)
      (.src_block "LFoo;.bar:(I)V" 2 (1.0 1.0))
      (add-int v0 v0 v0)
      (return-void)
    ))";
  auto res = mt::runSplitter("(I)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_RejectsTwoLiveOuts) {
  // Two distinct result registers (v0 AND v1) -- rejected.
  const char* code = R"(
    (
      (load-param v0)
      (load-param v1)
      (.src_block "LFoo;.bar:(II)I" 0 (1.0 1.0))
      (if-eqz v0 :rejoin)
      (.src_block "LFoo;.bar:(II)I" 1 (0.0 0.0))
      (sput v0 "LFoo;.a:I")
      (sput v0 "LFoo;.b:I")
      (sput v0 "LFoo;.c:I")
      (sput v0 "LFoo;.d:I")
      (sput v0 "LFoo;.e:I")
      (sput v0 "LFoo;.f:I")
      (sput v0 "LFoo;.g:I")
      (sput v0 "LFoo;.h:I")
      (sput v0 "LFoo;.i:I")
      (sput v0 "LFoo;.j:I")
      (sput v0 "LFoo;.k:I")
      (sput v0 "LFoo;.l:I")
      (sput v0 "LFoo;.m:I")
      (sput v0 "LFoo;.n:I")
      (sput v0 "LFoo;.o:I")
      (sput v0 "LFoo;.p:I")
      (sput v0 "LFoo;.q:I")
      (sput v0 "LFoo;.r:I")
      (sput v0 "LFoo;.s:I")
      (sput v0 "LFoo;.t:I")
      (add-int v0 v0 v0)
      (add-int v1 v1 v1)
      (:rejoin)
      (.src_block "LFoo;.bar:(II)I" 2 (1.0 1.0))
      (add-int v0 v0 v1)
      (return v0)
    ))";
  // Two results are refused only while no array return can carry them.
  auto c = mt::without(mt::kMultiOutputTiers);
  auto res = mt::runSplitter("(II)I", code, c);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Discovery_TooManyLiveOuts], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_MultiBlockRegionWithOneLiveOut) {
  // Multi-block region: the producer of the result v0 sits in the non-entry
  // branch arm; admitted.
  std::string body_a = "  " + mt::sputChain(8, "");
  std::string body_b = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  std::string body_c = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  auto res =
      mt::runSplitter("(I)V", mt::multiBlockHammockCfg(body_a, body_b, body_c),
                      mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_GE(res.region_splits.size(), 1u);
}

// The split's arguments must include every register it returns, not only the
// registers the region reads. A register the region writes on some but not all
// of its paths also enters the region, and the split's return block returns it.
// Dropping it from the arguments leaves that `return` reading an undefined
// register, and the IRTypeChecker run before emission aborts.
//
// Here `v1` is a parameter, so the path that skips the region defines it as
// well. Arm B writes `v1`, arm C does not, neither arm reads it, and the code
// after the region does. If only the registers the region reads were kept, this
// test would abort the process rather than fail an assertion.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_PartialDefLiveOutStaysAnArg) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n  (load-param v1)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 0 " << mt::kHotWeights << ")\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 1 " << mt::kColdWeights << ")\n"
      << mt::sputChain(8, "") << "  (if-eqz v0 :cold_c)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 2 " << mt::kColdWeights << ")\n"
      << mt::sputChain(8, "") << "  (add-int v1 v0 v0)\n  (goto :rejoin)\n"
      << "  (:cold_c)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 3 " << mt::kColdWeights << ")\n"
      << mt::sputChain(8, "") << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(II)V\" 4 " << mt::kHotWeights << ")\n"
      << "  (sput v1 \"LFoo;.sink:I\")\n"
      << "  (add-int v0 v0 v0)\n  (return-void)\n)\n";
  auto res = mt::runSplitter("(II)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << "fixture admitted no region";
  // Reaching this line already shows that the split's `return v1` has a
  // definition.
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_args()->size(), 2u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_RejectsMixedIntFloatLiveOut) {
  // Diamond where the result v0 is produced as int on one arm and float on the
  // other. Both are NORMAL to regalloc, so a regalloc-based classifier would
  // call the result int and emit a verifier-illegal proto.
  // `art::declare_result` cannot join int and float, returns nullptr, and the
  // region is dropped. The float arm defines its own operand, so the argument
  // `v0` is read only as an int and the refusal comes from the result.
  std::string body_a = "  " + mt::sputChain(8, "");
  std::string body_b = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  std::string body_c =
      "  " + mt::sputChain(8, "") + "  (const v0 0)\n  (add-float v0 v0 v0)\n";
  auto res = mt::runSplitter("(I)V",
                             mt::multiBlockHammockCfg(body_a, body_b, body_c),
                             mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// NOTE (an IOPCODE_UNREACHABLE as a use's type):
// `OutlinerTypeAnalysis::value_of_defs` keeps the synthetic unreachable out of
// `const_insns`, so the narrow literal-range checks never call `get_literal()`
// on it. A use-without-def fixture cannot reach it here (the reaching-defs
// replay in LiveRange.cpp debug-asserts "Found use without def" first), so do
// not add one.
namespace {

// Build a diamond where the cold region writes v0 as an INT that the hot code
// after it reads, and the hot sibling block outside the region also writes v0
// with `sibling_v0_def` (an S-expression that writes v0). Both definitions
// reach the block after the diamond, which reads v0. Params: v2 = object
// source, v1 = int control/source. The region body is padded with sputs of v1
// so the split saves more than its call costs.
std::string outOfRegionSiblingFixture(std::string_view sibling_v0_def) {
  constexpr std::string_view kSig = "(Ljava/lang/Object;I)V";
  auto sb = [&](int id, std::string_view w) {
    return "  (.src_block \"LFoo;.bar:" + std::string(kSig) + "\" " +
           std::to_string(id) + " " + std::string(w) + ")\n";
  };
  std::string s = "(\n  (load-param-object v2)\n  (load-param v1)\n";
  s += sb(0, "(1.0 1.0)"); // HOT entry
  s += "  (if-eqz v1 :sibling)\n"; // not-taken -> cold region; taken -> sibling
  s += sb(1, "(0.0 0.0)"); // COLD region
  for (int i = 0; i < 20; i++) {
    s += "  (sput v1 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
  }
  s += "  (add-int v0 v1 v1)\n"; // region writes v0 = INT (its result)
  s += "  (goto :rejoin)\n";
  s += "  (:sibling)\n";
  s += sb(2, "(1.0 1.0)"); // HOT sibling (out-of-region)
  s += "  ";
  s += sibling_v0_def; // out-of-region writer of v0
  s += "\n  (goto :rejoin)\n";
  s += "  (:rejoin)\n";
  s += sb(3, "(1.0 1.0)"); // HOT continuation
  s += "  (if-eqz v0 :end)\n"; // reads v0, the region's result
  s += sb(4, "(1.0 1.0)");
  s += "  (:end)\n  (return-void)\n)";
  return s;
}

} // namespace

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AdmitsDeadOutOfRegionClassReuse) {
  // The region returns an int in v0. The sibling block, outside the region,
  // first writes an object to v0 that nothing reads and then overwrites it with
  // an int, so only ints reach the code after the diamond. The object is a live
  // range of its own: register allocation renumbers live ranges before it gives
  // each one a class, so the object write does not meet the int the call block
  // stores, and the region splits.
  auto admitted = [](const mt::SplitResult& res) {
    EXPECT_EQ(
        res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass],
        0u)
        << mt::describeSelection(res);
    ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
    EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
  };

  // (a) The object comes from a producer without a dest (sget-object), so the
  // writer of v0 is its move-result-pseudo-object.
  admitted(mt::runSplitter(
      "(Ljava/lang/Object;I)V",
      outOfRegionSiblingFixture("(sget-object \"LFoo;.o:Ljava/lang/Object;\")\n"
                                "  (move-result-pseudo-object v0)\n"
                                "  (add-int v0 v1 v1)"),
      mt::regionTestConfig()));

  // (b) The object is written by move-object, which has a dest of its own.
  admitted(mt::runSplitter("(Ljava/lang/Object;I)V",
                           outOfRegionSiblingFixture("(move-object v0 v2)\n"
                                                     "  (add-int v0 v1 v1)"),
                           mt::regionTestConfig()));

  // The sibling writes v0 as an INT only: the region splits and returns an
  // int.
  auto control =
      mt::runSplitter("(Ljava/lang/Object;I)V",
                      outOfRegionSiblingFixture("(add-int v0 v1 v1)"),
                      mt::regionTestConfig());
  ASSERT_EQ(control.region_splits.size(), 1u);
  EXPECT_EQ(control.region_splits.front()->get_proto()->get_rtype(),
            type::_int());
}

// The sibling writes a `const 0` to v0, which the `add-int` after the diamond
// reads as an int, and which another path from the sibling stores as an object.
// ART accepts that zero as both. The int the call block stores reaches the
// `add-int`, which the zero reaches too, so the `sput-object` is in that
// store's live range: one register class cannot serve it, and the region is
// refused. Typing the result does not see the `sput-object`, which the region's
// writers do not reach.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_RejectsAClassConflictInTheLiveRange) {
  auto fixture = outOfRegionSiblingFixture(
      "(const v0 0)\n"
      "  (if-gtz v1 :object)\n"
      "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 5 (1.0 1.0))");
  const std::string read = "  (if-eqz v0 :end)\n";
  const auto at = fixture.find(read);
  ASSERT_NE(at, std::string::npos);
  fixture.replace(at, read.size(), "  (add-int v3 v0 v1)\n");
  ASSERT_EQ(fixture.back(), ')');
  fixture.pop_back();
  fixture +=
      "  (:object)\n"
      "  (.src_block \"LFoo;.bar:(Ljava/lang/Object;I)V\" 6 (1.0 1.0))\n"
      "  (sput-object v0 \"LFoo;.o:Ljava/lang/Object;\")\n"
      "  (return-void)\n)";
  auto res = mt::runSplitter("(Ljava/lang/Object;I)V", fixture,
                             mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

namespace {

// A hot entry branches to a cold region, which ends with `region_v0`, or to a
// hot sibling, which writes the constant 0 into v0 and then runs
// `sibling_tail`. Both continue at `rejoin`. The handler `t` of a `try` in
// `sibling_tail` or `rejoin` stores v0 as an object; ART accepts a zero as an
// object.
std::string throwingDefinitionFixture(std::string_view region_v0,
                                      std::string_view sibling_tail,
                                      std::string_view rejoin) {
  constexpr std::string_view kSig = "(I)V";
  auto sb = [&](int id, std::string_view w) {
    return "  (.src_block \"LFoo;.bar:" + std::string(kSig) + "\" " +
           std::to_string(id) + " " + std::string(w) + ")\n";
  };
  std::string s = "(\n  (load-param v1)\n";
  s += sb(0, "(1.0 1.0)");
  s += "  (if-eqz v1 :sibling)\n";
  s += sb(1, "(0.0 0.0)");
  s += "  " + mt::sputChain(20, "", "v1") + "  ";
  s += region_v0;
  s += "\n  (goto :rejoin)\n  (:sibling)\n";
  s += sb(2, "(1.0 1.0)");
  s += "  (const v0 0)\n";
  s += sibling_tail;
  s += "  (:rejoin)\n";
  s += sb(3, "(1.0 1.0)");
  s += rejoin;
  s += "  (return-void)\n  (.catch (t))\n";
  s += sb(5, "(1.0 1.0)");
  s += "  (sput-object v0 \"LFoo;.o:Ljava/lang/Object;\")\n  (return-void)\n)";
  return s;
}

// In a `try`, `sget` into `reg`: a definition that may throw. It writes `reg`
// in the `move-result-pseudo` after it, so its handler sees the value `reg`
// held before it.
std::string throwingSget(std::string_view reg) {
  return "  (.try_start t)\n"
         "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
         "  (sget \"LFoo;.i:I\")\n"
         "  (move-result-pseudo " +
         std::string(reg) +
         ")\n"
         "  (.try_end t)\n"
         "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n";
}

} // namespace

// The handler of a definition that may throw sees the register's old value,
// and the result is checked along that exception edge like along any other.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AHandlerOfAThrowingDefinitionSeesTheOldValue) {
  // (a) The sibling's `sget v0` overwrites its zero with an int, which meets
  // the region's int at the rejoin's `add-int`. Only the zero, from before the
  // `sget`, reaches the handler: a live range of its own. So the region splits,
  // and register allocation gives each live range one class.
  {
    auto res = mt::runSplitter(
        "(I)V",
        throwingDefinitionFixture("(add-int v0 v1 v1)",
                                  throwingSget("v0"),
                                  "  (add-int v3 v0 v1)\n"
                                  "  (sput v3 \"LFoo;.out:I\")\n"),
        mt::regionTestConfig());
    EXPECT_EQ(
        res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass],
        0u)
        << mt::describeSelection(res);
    ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
    EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
              type::_int());
    EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
  }
  // (b) The sibling's zero meets the region's int at the rejoin's `add-int`,
  // and reaches the handler of the sibling's `sget v2`, which stores it as an
  // object. That store is in the stored-back result's live range only along
  // the exception edge, so the register-class check refuses the region.
  {
    auto res = mt::runSplitter(
        "(I)V",
        throwingDefinitionFixture("(add-int v0 v1 v1)",
                                  throwingSget("v2"),
                                  "  (add-int v3 v0 v1)\n"
                                  "  (sput v3 \"LFoo;.out:I\")\n"),
        mt::regionTestConfig());
    EXPECT_EQ(
        res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass],
        1u)
        << mt::describeSelection(res);
    EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  }
  // (c) The region's int reaches the handler of an `sget v2` after the
  // rejoin, which adds it to an int. The sibling's zero reaches that handler
  // too, through the throw edge of the sibling's own `sget v2`, and the
  // sibling then stores the zero as an object. Only the walk back from the
  // handler's `add-int` along the exception edge finds the zero, so the
  // register-class check refuses the region.
  {
    std::string code =
        "(\n"
        "  (load-param v1)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
        "  (if-eqz v1 :sibling)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
        "  " +
        mt::sputChain(20, "", "v1") +
        "  (add-int v0 v1 v1)\n"
        "  (goto :rejoin)\n"
        "  (:sibling)\n"
        "  (.try_start t)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
        "  (const v0 0)\n"
        "  (sget \"LFoo;.i:I\")\n"
        "  (move-result-pseudo v2)\n"
        "  (.try_end t)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
        "  (sput-object v0 \"LFoo;.o:Ljava/lang/Object;\")\n"
        "  (return-void)\n"
        "  (:rejoin)\n"
        "  (.try_start t)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
        "  (sget \"LFoo;.j:I\")\n"
        "  (move-result-pseudo v2)\n"
        "  (.try_end t)\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 7 (1.0 1.0))\n"
        "  (return-void)\n"
        "  (.catch (t))\n"
        "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n"
        "  (add-int v3 v0 v1)\n"
        "  (sput v3 \"LFoo;.out:I\")\n"
        "  (return-void)\n"
        ")\n";
    auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
    EXPECT_EQ(
        res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass],
        1u)
        << mt::describeSelection(res);
    EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  }
}

// The `if-eqz v0` after the diamond meets an int from the region and an object
// from the sibling, so the type it needs for `v0` is unknown. An unknown type
// accepts no result type, so typing the result refuses the region before the
// register-class scan is asked.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AnUnknownDemandAcceptsNoWriteBack) {
  auto res =
      mt::runSplitter("(Ljava/lang/Object;I)V",
                      outOfRegionSiblingFixture(
                          "(iget-object v2 \"LFoo;.o:Ljava/lang/Object;\")\n"
                          "  (move-result-pseudo-object v0)"),
                      mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 0u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

namespace {
// Diamond where the region's INT result v0 is written as an int on BOTH edges
// into the block after it, which reads v0 and overwrites it with another int.
// `downstream_v0`, a writer or use of v0, follows. It mirrors coroutine
// state-machine code that reuses a register for an object downstream.
std::string downstreamFixture(std::string_view downstream_v0) {
  constexpr std::string_view kSig = "(Ljava/lang/Object;I)V";
  auto sb = [&](int id, std::string_view w) {
    return "  (.src_block \"LFoo;.bar:" + std::string(kSig) + "\" " +
           std::to_string(id) + " " + std::string(w) + ")\n";
  };
  std::string s = "(\n  (load-param-object v2)\n  (load-param v1)\n";
  s += sb(0, "(1.0 1.0)");
  s += "  (if-eqz v1 :sibling)\n";
  s += sb(1, "(0.0 0.0)"); // COLD region
  for (int i = 0; i < 20; i++) {
    s += "  (sput v1 \"LFoo;.f" + std::to_string(i) + ":I\")\n";
  }
  s += "  (add-int v0 v1 v1)\n"; // region writes v0 = INT (its result)
  s += "  (goto :rejoin)\n";
  s += "  (:sibling)\n";
  s += sb(2, "(1.0 1.0)");
  s += "  (add-int v0 v1 v1)\n"; // sibling writes v0 = INT (same class)
  s += "  (goto :rejoin)\n";
  s += "  (:rejoin)\n";
  s += sb(3, "(1.0 1.0)"); // reads v0 (int from both edges)
  s += "  (add-int v0 v0 v1)\n";
  s += "  ";
  s += downstream_v0; // DOWNSTREAM writer/use of v0
  s += "\n  (return-void)\n)";
  return s;
}
} // namespace

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AdmitsAnObjectAfterTheLiveRange) {
  // v0 holds an OBJECT once the int the region returns is dead. Register
  // allocation renumbers live ranges before it gives each one a class, so the
  // object is not in the live range of the host's `move-result`, and the region
  // splits.
  auto treatment = mt::runSplitter(
      "(Ljava/lang/Object;I)V",
      downstreamFixture("(sget-object \"LFoo;.s:Ljava/lang/Object;\")\n"
                        "  (move-result-pseudo-object v0)"),
      mt::regionTestConfig());
  ASSERT_EQ(treatment.region_splits.size(), 1u)
      << mt::describeSelection(treatment);
  EXPECT_EQ(mt::allocatedTypeCheckFailure(treatment.main_method), "");

  auto control = mt::runSplitter("(Ljava/lang/Object;I)V",
                                 downstreamFixture("(add-int v0 v1 v1)"),
                                 mt::regionTestConfig());
  EXPECT_EQ(control.region_splits.size(), 1u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_AdmitsAnObjectUseOfANewValue) {
  // The coroutine invokeSuspend shape: a store of null from a reused spill
  // slot. The null is a new `const 0`, a live range of its own, so the object
  // use does not meet the int the call block stores, and the region splits.
  auto treatment = mt::runSplitter(
      "(Ljava/lang/Object;I)V",
      downstreamFixture("(const v0 0)\n"
                        "  (sput-object v0 \"LFoo;.o:Ljava/lang/Object;\")"),
      mt::regionTestConfig());
  ASSERT_EQ(treatment.region_splits.size(), 1u)
      << mt::describeSelection(treatment);
  EXPECT_EQ(mt::allocatedTypeCheckFailure(treatment.main_method), "");

  auto control = mt::runSplitter("(Ljava/lang/Object;I)V",
                                 downstreamFixture("(add-int v3 v0 v1)"),
                                 mt::regionTestConfig());
  EXPECT_EQ(control.region_splits.size(), 1u);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_DeterminismMultiDefLiveOut) {
  // Two region blocks both define v0 along their respective paths; their
  // join is order-independent, so the splits are identical across runs.
  std::string body_a = "  " + mt::sputChain(8, "");
  std::string body_b = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  std::string body_c = "  " + mt::sputChain(8, "") + "  (add-int v0 v0 v0)\n";
  bool ok = mt::runTwiceAndCompare([&](std::string_view prefix) {
    return mt::runSplitter("(I)V",
                           mt::multiBlockHammockCfg(body_a, body_b, body_c),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V",
                           mt::hotColdHotCfg("  " + mt::sputChain(20, "") +
                                             "  (add-int v0 v0 v0)\n"),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_RegionWithNoLiveOutReturnsVoid) {
  // The region writes nothing the code after it reads: admitted with a void
  // return.
  auto res = mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(20, "")),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_void());
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_NetAccountsForMoveResult) {
  // A region that returns a value pays for the host's `move-result` in BOTH
  // dex_added and added_ccuc, which a region that returns nothing does not. The
  // twin that returns nothing differs only in the producer, which moves with
  // the region, so the two net savings differ by exactly the `move-result`.
  const std::string body_k0 = mt::sputChain(20, "");
  const std::string body_k1 = body_k0 + "  (add-int v0 v0 v0)\n";
  auto k1_res = mt::runSplitter("(I)V", mt::hotColdHotCfg(body_k1),
                                mt::regionTestConfig());
  // Fatal, and on the container that is about to be dereferenced: the day this
  // fixture stops splitting, a non-fatal expectation would let execution reach
  // `front()` on an empty vector and take the whole target down with a
  // segfault instead of reporting one clean failure.
  ASSERT_EQ(k1_res.region_splits.size(), 1u);
  EXPECT_EQ(k1_res.region_splits.front()->get_proto()->get_rtype(),
            type::_int());
  auto k0_res = mt::runSplitter("(I)V", mt::hotColdHotCfg(body_k0),
                                mt::regionTestConfig());
  ASSERT_EQ(k0_res.region_splits.size(), 1u);
  EXPECT_EQ(k0_res.region_splits.front()->get_proto()->get_rtype(),
            type::_void());
  const auto k1 = mt::firstNetSaving(k1_res);
  const auto k0 = mt::firstNetSaving(k0_res);
  ASSERT_TRUE(k1.has_value() && k0.has_value());
  const auto move_result =
      static_cast<int64_t>(msi::opcode_code_units(OPCODE_MOVE_RESULT));
  EXPECT_EQ(k1->added_ccuc - k0->added_ccuc, move_result);
  EXPECT_EQ(k1->dex_added - k0->dex_added, move_result);
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_LaunchpadShape) {
  // For an admitted region with one result, the call block holds exactly:
  // invoke-static + move-result + (edge to the continuation). No extraneous
  // instructions.
  std::string body = "  " + mt::sputChain(20, "") + "  (add-int v0 v0 v0)\n";
  auto res =
      mt::runSplitter("(I)V", mt::hotColdHotCfg(body), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  // Assert on the call block, which is what this test is named for.
  //
  // Count invokes OF THIS SPLIT, not invoke-statics in general: the host also
  // invokes a suffix split, so a bare opcode count is 2 and says nothing about
  // the call block. Because the split returns a value, that one invoke must be
  // immediately followed by a move-result.
  EXPECT_EQ(count_invokes_of(res.main_method, res.region_splits.front()), 1u);
  EXPECT_TRUE(invoke_is_followed_by_move_result(res.main_method,
                                                res.region_splits.front()))
      << "the k=1 launchpad does not consume the split's return value";
}

// `v1` enters the region and leaves it unchanged on one arm; the other arm
// redefines it and then reads it. No use in the region reads the value `v1`
// entered with, so no use constrains its type: the parameter is the entry
// value's own type, `int`, and the region splits.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_ALiveInReadOnlyAfterItIsRedefinedIsPassedThrough) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (load-param v1)\n"
      "  (.src_block \"LFoo;.bar:(II)V\" 0 (1.0 1.0))\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(II)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (if-nez v0 :keep)\n"
      "  (.src_block \"LFoo;.bar:(II)V\" 3 (0.0 0.0))\n"
      "  (const v1 5)\n"
      "  (add-int v2 v1 v1)\n"
      "  (sput v2 \"LFoo;.a:I\")\n"
      "  (:keep)\n"
      "  (.src_block \"LFoo;.bar:(II)V\" 4 (0.0 0.0))\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(II)V\" 2 (1.0 1.0))\n"
      "  (sput v1 \"LFoo;.out:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(II)V", code,
                             mt::withoutSuffixSplits(mt::regionTestConfig()));
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveInDemandUnmet],
      0u);
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(show(res.region_splits.front()->get_proto()), "(II)I");
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The split returns a `boolean`, a `char` or the constant 2. ART merges
// those into `char` or into `int`, depending on the order it visits the
// paths, so no one type is what every order ends at. `int` holds every
// order, the code after the region accepts it, and the host holds `int`
// there already, so the split returns `int`.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_ReturnsATypeThatHoldsEveryMergeOrder) {
  std::string code =
      "(\n"
      "  (load-param v0)\n"
      "  (invoke-static () \"LFoo;.big:()I\")\n"
      "  (move-result v1)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      "  (if-eqz v0 :rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n" +
      mt::sputChain(20, "") +
      "  (if-gtz v0 :c)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      "  (if-ltz v0 :two)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      "  (invoke-static () \"LFoo;.z:()Z\")\n"
      "  (move-result v1)\n"
      "  (goto :rejoin)\n"
      "  (:two)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 5 (0.0 0.0))\n"
      "  (const v1 2)\n"
      "  (goto :rejoin)\n"
      "  (:c)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 6 (0.0 0.0))\n"
      "  (invoke-static () \"LFoo;.c:()C\")\n"
      "  (move-result v1)\n"
      "  (:rejoin)\n"
      "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      "  (add-int v0 v1 v1)\n"
      "  (sput v0 \"LFoo;.out:I\")\n"
      "  (return-void)\n"
      ")\n";
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_int());
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The first cold arm copies v0, which only the constants 65 and 66 define,
// into v1 and passes v0 to `int` fields, so its split declares the parameter
// `int` and returns it. Only constants reach v1 where that arm rejoins, so the
// host could store the result back there as an `int`. But v1 then meets a
// `char` field load, and the second cold arm, typed against the original
// method, declares its parameter `char`. Stored back as `int`, the result
// would reach that `char` parameter as an `int`, which ART rejects. The
// write-back is traced from the call block's `move-result` through the host,
// although no instruction of the first arm produced the value it returns, so
// the first arm is refused: no type narrower than its `int` parameter holds
// the value it returns.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_ACopiedResultIsTracedThroughTheHost) {
  constexpr std::string_view kSig = "(II)V";
  auto sb = [&](int id, std::string_view w) {
    return "  (.src_block \"LFoo;.bar:" + std::string(kSig) + "\" " +
           std::to_string(id) + " " + std::string(w) + ")\n";
  };
  std::string code = "(\n  (load-param v8)\n  (load-param v7)\n";
  code += sb(0, "(1.0 1.0)");
  code += "  (const v0 65)\n  (if-eqz v8 :b)\n";
  code += sb(1, "(1.0 1.0)");
  code += "  (const v0 66)\n  (:b)\n";
  code += sb(2, "(1.0 1.0)");
  code += "  (const v1 0)\n  (if-nez v7 :cold1)\n";
  code += "  (:j1)\n";
  code += sb(3, "(1.0 1.0)");
  code += "  (if-eqz v8 :k)\n";
  code += sb(4, "(1.0 1.0)");
  code += "  (sget-char \"LFoo;.c:C\")\n  (move-result-pseudo v1)\n";
  code += "  (:k)\n";
  code += sb(5, "(1.0 1.0)");
  code += "  (if-gtz v7 :cold2)\n";
  code += "  (:k2)\n";
  code += sb(6, "(1.0 1.0)");
  code += "  " + mt::hotContinuation(mt::kRealisticCodeUnits, "v8");
  code += "  (return-void)\n";
  code += "  (:cold1)\n";
  code += sb(7, "(0.0 0.0)");
  code += "  " + mt::sputChain(20, "a", "v0");
  code += "  (move v1 v0)\n  (goto :j1)\n";
  code += "  (:cold2)\n";
  code += sb(8, "(0.0 0.0)");
  code += "  " + mt::sputChain(20, "b", "v1");
  code += "  (goto :k2)\n)";
  // `runSplitter` fails if ART rejects what the splitter emitted.
  auto res = mt::runSplitter(std::string(kSig), code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
      1u)
      << mt::describeSelection(res);
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  auto* second = res.region_splits.front();
  EXPECT_EQ(mt::countFieldRefs(second, "b"), 20u);
  EXPECT_EQ(show(second->get_proto()), "(C)V");
}

// =================================================================
// Switch groups that return one result
// =================================================================

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_Agg_AggregatesSwitchFan) {
  // Cases sharing the switch, the continuation, and the result register, with
  // the same int type, form a switch group: strictly fewer splits than when
  // each case is split alone.
  std::string code =
      singleLiveOutSwitchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto off = mt::without({"region_aggregation"});
  auto on = mt::regionTestConfig();
  auto res_off = mt::runSplitter("(I)V", code, off);
  auto res_on = mt::runSplitter("(I)V", code, on);
  EXPECT_GE(res_on.region_splits.size(), 1u);
  EXPECT_LT(res_on.region_splits.size(), res_off.region_splits.size())
      << "a fan that returns one value should merge its cases: off="
      << res_off.region_splits.size() << " on=" << res_on.region_splits.size();
}

TEST_F(MethodSplitterRegionIntLiveOutTest, IntLiveOut_Agg_ReturnsInt) {
  std::string code =
      singleLiveOutSwitchFanCfg(/* n_cases */ 3, /* body_instrs */ 20);
  auto cfg = mt::regionTestConfig();
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_FALSE(res.region_splits.empty());
  // The switch group's split returns the shared int.
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(), type::_int());
}

// One case leaves a `byte` from an `aget-byte` and the other an `int`. The
// split returns from both, so it returns their join, `int`, as one branched
// region would; the host holds an `int` there already.
TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_Agg_CasesOfDifferentTypesReturnTheirJoin) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << mt::sputChain(50, "k1Hot") << "  (switch v0 (:case0 :case1))\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (1.0 1.0))\n"
      << "  (const v1 0)\n"
      << "  (goto :rejoin)\n"
      << "  (:case0 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(20, "fan0") << "  (sget-object \"LFoo;.bytes:[B\")\n"
      << "  (move-result-pseudo-object v2)\n"
      << "  (aget-byte v2 v0)\n"
      << "  (move-result-pseudo v1)\n"
      << "  (goto :rejoin)\n"
      << "  (:case1 1)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(20, "fan1") << "  (add-int v1 v0 v0)\n"
      << "  (goto :rejoin)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (add-int v0 v1 v1)\n"
      << mt::hotContinuation(mt::kRealisticCodeUnits) << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  ASSERT_TRUE(hasAggregateFanMarkers(res)) << mt::describeSelection(res);
  for (auto* split : res.region_splits) {
    EXPECT_EQ(split->get_proto()->get_rtype(), type::_int());
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

TEST_F(MethodSplitterRegionIntLiveOutTest,
       IntLiveOut_Agg_ChargesUngroupedDefaultConstAsEmitted) {
  auto cfg = mt::regionTestConfig();
  // A single 26-sput case takes 54 code units out of the host, including its
  // producer; the two-case switch group takes 108. Floor 79 removes the cheaper
  // single cases but keeps the switch group; no suffix may take the cases.
  cfg.min_region_evicted_code_units = 79;
  cfg.min_hot_split_size = 1000000;
  cfg.min_hot_cold_split_size = 1000000;
  cfg.min_cold_split_size = 1000000;
  const auto code = singleLiveOutSwitchFanCfg(2, 26);
  auto res = mt::runSplitter("(I)V", code, cfg);
  ASSERT_TRUE(hasAggregateFanMarkers(res)) << mt::describeSelection(res);
  // Both cases end in `add-int v1 v0 v0`, which DedupBlocks moves into one
  // block holding their `return v1`; the ungrouped default's `const; return`
  // keeps its own.
  bool saw_switch = false;
  for (auto* split : res.region_splits) {
    auto& split_cfg = split->get_code()->cfg();
    for (auto* b : split_cfg.blocks()) {
      auto last = b->get_last_insn();
      saw_switch |= last != b->end() && opcode::is_switch(last->insn->opcode());
    }
  }
  EXPECT_TRUE(saw_switch) << "no split holds the copied switch, so no fan was "
                             "emitted";
  // The default case returns a dummy `const`. The model charges it once, at its
  // emitted size: `const/4` of 0 for an int, `const-wide/16` of 0 for the long
  // of the wide twin. Everything else the twins add, such as the host's
  // `move-result` and the returns, has the same size in both.
  auto fan_dex_added = [&](const std::string& c) {
    auto fans = mt::evaluationsOf(mt::runSplitter("(I)V", c, cfg),
                                  msi::SplitKind::Region,
                                  msi::CandidateFate::Emitted);
    EXPECT_EQ(fans.size(), 1u);
    return fans.empty() ? 0 : fans.front().terms->dex_added;
  };
  const auto wide_code = singleLiveOutSwitchFanCfg(2, 26, /*wide=*/true);
  EXPECT_EQ(fan_dex_added(wide_code) - fan_dex_added(code),
            static_cast<int64_t>(
                instruction_lowering::const_code_units(OPCODE_CONST_WIDE, 0) -
                instruction_lowering::const_code_units(OPCODE_CONST, 0)));
  auto wide_res = mt::runSplitter("(I)V", wide_code, cfg);
  ASSERT_TRUE(hasAggregateFanMarkers(wide_res))
      << mt::describeSelection(wide_res);
  size_t wide_consts = 0;
  for (auto* split : wide_res.region_splits) {
    wide_consts += mt::countOpcode(split, OPCODE_CONST_WIDE);
  }
  EXPECT_EQ(wide_consts, 1u)
      << "the wide split does not return one dummy for the default";
  size_t consts = 0;
  for (auto* split : res.region_splits) {
    consts += mt::countOpcode(split, OPCODE_CONST);
  }
  EXPECT_EQ(consts, 1u)
      << "the split does not return one dummy for the default";
}
