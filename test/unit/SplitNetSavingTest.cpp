/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// The net-saving model on its own: every term of `split_net_saving`, at the
// default code-unit table, for the launchpads, return shapes and switch edits
// the emitter produces. Each expectation spells out the instructions it costs.

#include <gtest/gtest.h>

#include <memory>
#include <utility>
#include <vector>

#include "ControlFlow.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "InstructionLowering.h"
#include "RedexTest.h"
#include "RegionPlan.h"
#include "SplitNetSaving.h"
#include "SwitchFixture.h"
#include "TypeUtil.h"

namespace msi = method_splitting_impl;
using method_splitting_test::region_closure;
using method_splitting_test::SwitchFixture;

class SplitNetSavingTest : public RedexTest {};

namespace {

// 100 code units evicted from a compiled host, two narrow arguments.
msi::NetSavingInput suffix_input() {
  return msi::NetSavingInput{
      .split = msi::NetSavingInput::Suffix{.returns_value = true},
      .dispatch = std::nullopt,
      .evicted = 100,
      .duplicated = 5,
      .return_sites = 0,
      .passed_args = 2,
      .passed_arg_registers = 2,
      .recreated_defs = 0,
  };
}

msi::NetSavingInput region_input(const msi::RegionPlan& plan,
                                 size_t return_sites,
                                 std::vector<size_t> selectors = {}) {
  return msi::NetSavingInput{
      .split = msi::NetSavingInput::Region{.plan = plan,
                                           .selectors = std::move(selectors)},
      .dispatch = std::nullopt,
      .evicted = 100,
      .duplicated = 0,
      .return_sites = return_sites,
      .passed_args = 2,
      .passed_arg_registers = 2,
      .recreated_defs = 0,
  };
}

// The default costs the expectations below spell out: the per-split metadata,
// and a `load-param` per argument.
int64_t metadata() {
  return static_cast<int64_t>(msi::Config{}.net_cu_method_metadata);
}
int64_t load_params(int64_t args) {
  return args * static_cast<int64_t>(msi::Config{}.net_cu_load_param);
}

void expect_terms(const msi::ClosureNetTerms& terms,
                  int64_t saved,
                  int64_t added_ccuc,
                  int64_t dex_added) {
  EXPECT_EQ(terms.saved, saved);
  EXPECT_EQ(terms.added_ccuc, added_ccuc);
  EXPECT_EQ(terms.dex_added, dex_added);
  EXPECT_DOUBLE_EQ(terms.net,
                   static_cast<double>(msi::Config{}.net_oat_weight) *
                           static_cast<double>(saved - added_ccuc) -
                       static_cast<double>(dex_added));
}

} // namespace

TEST_F(SplitNetSavingTest, DexCodeUnitsSizeEachConstByItsLiteral) {
  // `const/4`, `const/16`, `const/high16`, `const`; `const-wide/16`,
  // `const-wide/32`, `const-wide/high16`, `const-wide`; then `return-void`.
  auto code = assembler::ircode_from_string(R"((
    (const v0 7)
    (const v0 -8)
    (const v0 1000)
    (const v0 65536)
    (const v0 74565)
    (const-wide v2 5)
    (const-wide v2 305419896)
    (const-wide v2 281474976710656)
    (const-wide v2 1311768467463790320)
    (return-void)
  ))");
  code->build_cfg();
  ASSERT_EQ(code->cfg().blocks().size(), 1u);
  const auto* b = code->cfg().blocks().front();
  EXPECT_EQ(b->estimate_code_units(), 5 * 3 + 4 * 5 + 1);
  EXPECT_EQ(msi::dex_code_units(b), 1 + 1 + 2 + 2 + 3 + 2 + 3 + 2 + 5 + 1);
}

TEST_F(SplitNetSavingTest, PartitionSwitchSplitsEveryKeyByItsTarget) {
  SwitchFixture f;
  auto p = f.partition({f.case0, f.dflt});
  EXPECT_EQ(p.all.size(), 2u);
  EXPECT_EQ(p.grouped.size(), 1u);
  EXPECT_EQ(p.kept.size(), 1u);
  EXPECT_TRUE(p.default_grouped);
  EXPECT_FALSE(f.partition({f.case0, f.case1}).default_grouped);
}

TEST_F(SplitNetSavingTest, HostDispatchAfterTheEdit) {
  SwitchFixture f;
  auto p = f.partition({f.case0, f.dflt});
  // packed-switch over keys 0..1: the opcode, and a payload of 4 + 2 per key.
  EXPECT_EQ(host_dispatch_after(p, msi::HostSwitchEdit::Retarget,
                                /*selector_live=*/true),
            3u + 8u);
  // Deleting key 0 leaves a switch over key 1, with a payload of 4 + 2: the
  // selector stays live into the launchpad, so ReduceGotos keeps the switch in
  // any method with 16 registers or more. A switch over key 0 becomes
  // `if-eqz` (2).
  EXPECT_EQ(host_dispatch_after(p, msi::HostSwitchEdit::DeleteGrouped,
                                /*selector_live=*/true),
            3u + 6u);
  auto keeps0 = f.partition({f.case1, f.dflt});
  EXPECT_EQ(host_dispatch_after(keeps0, msi::HostSwitchEdit::DeleteGrouped,
                                /*selector_live=*/true),
            2u);
  // A switch left with no key is removed.
  auto all = f.partition({f.case0, f.case1, f.dflt});
  EXPECT_EQ(host_dispatch_after(all, msi::HostSwitchEdit::DeleteGrouped,
                                /*selector_live=*/true),
            0u);
}

TEST_F(SplitNetSavingTest, SwitchOverOneKeyIsChargedAsReduceGotosLeavesIt) {
  const auto keys = [](std::initializer_list<int32_t> ks) {
    instruction_lowering::CaseKeysExtentBuilder b;
    for (auto k : ks) {
      b.insert(k);
    }
    return b;
  };
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({}), true), 0u);
  // Key 0: `if-eqz` (2), whether the selector is read later or not.
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({0}), true), 2u);
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({0}), false), 2u);
  // Another key: `rsub-int/lit8; if-eqz` (2 + 2) when the selector is dead
  // after the switch. When the selector is read later, or the key needs more
  // than 8 bits, the switch stays, with its packed payload (3 + 4 + 2).
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({5}), false), 4u);
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({5}), true), 9u);
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({200}), false), 9u);
  // Two keys stay a switch.
  EXPECT_EQ(msi::switch_dispatch_code_units(keys({4, 5}), false), 3u + 4u + 4u);
}

TEST_F(SplitNetSavingTest, SuffixTerminalLaunchpad) {
  msi::Config config;
  // The launchpad `invoke; move-result; return` (5) re-enters the compiled
  // host. Dex grows by the launchpad, the metadata, a load-param per argument,
  // and the 5 duplicated code units.
  expect_terms(split_net_saving(suffix_input(), config, /*host_compiled=*/true),
               100, 5, 5 + metadata() + load_params(2) + 5);
  // An uncompiled host evicts nothing from compiled code.
  expect_terms(
      split_net_saving(suffix_input(), config, /*host_compiled=*/false), 0, 0,
      5 + metadata() + load_params(2) + 5);
  // A void host's launchpad has no `move-result`.
  auto void_host = suffix_input();
  void_host.split = msi::NetSavingInput::Suffix{.returns_value = false};
  expect_terms(split_net_saving(void_host, config, true), 100, 4,
               4 + metadata() + load_params(2) + 5);
}

TEST_F(SplitNetSavingTest,
       EveryCompiledCopyLosesTheEvictedCodeAndGainsALaunchpad) {
  msi::Config config;
  // A host ART inlines into three compiled callers: each copy loses the 100
  // evicted code units and gains the 5-unit launchpad, while the dex pays for
  // the split once.
  auto inlined = suffix_input();
  inlined.compiled_copies = 3;
  expect_terms(split_net_saving(inlined, config, /*host_compiled=*/true), 300,
               15, 5 + metadata() + load_params(2) + 5);
  // By default the host itself is the one compiled copy, on both sides of the
  // split.
  EXPECT_EQ(suffix_input().compiled_copies, 1u);
  EXPECT_FALSE(suffix_input().copies_after.has_value());
}

TEST_F(SplitNetSavingTest, ACopyOnlyOneSideOfTheSplitHasCostsTheWholeHost) {
  msi::Config config;
  // A host of 120 compiled code units that keeps 20 and the 5-unit launchpad.
  // Inlined at three call sites before the split and five after it, the
  // three copies on both sides each save 100 and gain the launchpad, and
  // the two new ones each add the 25-unit host the split leaves.
  auto more = suffix_input();
  more.compiled_copies = 3;
  more.copies_after = msi::NetSavingInput::CopiesAfter{
      .copies = 5, .host_before = 120, .host_after = 20};
  expect_terms(split_net_saving(more, config, /*host_compiled=*/true), 300,
               15 + 2 * 25, 5 + metadata() + load_params(2) + 5);
  // Inlined at five before and three after, the two copies that go away
  // each save the whole host.
  auto fewer = suffix_input();
  fewer.compiled_copies = 5;
  fewer.copies_after = msi::NetSavingInput::CopiesAfter{
      .copies = 3, .host_before = 120, .host_after = 20};
  expect_terms(split_net_saving(fewer, config, /*host_compiled=*/true),
               300 + 2 * 120, 15, 5 + metadata() + load_params(2) + 5);
  // The same count on both sides prices the split as without it.
  auto same = suffix_input();
  same.compiled_copies = 3;
  same.copies_after = msi::NetSavingInput::CopiesAfter{
      .copies = 3, .host_before = 120, .host_after = 20};
  expect_terms(split_net_saving(same, config, /*host_compiled=*/true), 300, 15,
               5 + metadata() + load_params(2) + 5);
}

TEST_F(SplitNetSavingTest, AHotSplitKeepsOneCompiledCopyOfWhatItEvicts) {
  msi::Config config;
  // A Hot split is compiled: with one compiled copy of the host, the evicted
  // code moves into the split and stays compiled, so nothing is saved.
  auto hot = suffix_input();
  hot.split_compiled = true;
  expect_terms(split_net_saving(hot, config, /*host_compiled=*/true), 0, 5,
               5 + metadata() + load_params(2) + 5);
  // With three compiled copies, two of them lose the evicted code; each keeps
  // a launchpad.
  hot.compiled_copies = 3;
  expect_terms(split_net_saving(hot, config, /*host_compiled=*/true), 200, 15,
               5 + metadata() + load_params(2) + 5);
}

TEST_F(SplitNetSavingTest, RecreatedConstantsCostTheirDexSizeNotALoadParam) {
  msi::Config config;
  auto in = suffix_input();
  // One argument passed, and a `const/16` recreated in the split.
  in.passed_args = 1;
  in.passed_arg_registers = 1;
  in.recreated_defs = 2;
  expect_terms(split_net_saving(in, config, true), 100, 5,
               5 + metadata() + load_params(1) + 2 + 5);
}

TEST_F(SplitNetSavingTest, SuffixRangeInvokeSpillsEveryArgumentRegister) {
  msi::Config config;
  auto in = suffix_input();
  in.passed_arg_registers = 5;
  expect_terms(split_net_saving(in, config, true), 100, 5,
               5 + metadata() + load_params(2) + 5);
  in.passed_arg_registers = 6;
  expect_terms(split_net_saving(in, config, true), 100, 5 + 6,
               5 + 6 + metadata() + load_params(2) + 5);
}

TEST_F(SplitNetSavingTest, SuffixGroupCopiesTheSwitchAndShedsItsKeys) {
  SwitchFixture f;
  msi::Config config;
  auto p = f.partition({f.case0, f.dflt});
  auto in = suffix_input();
  in.dispatch.emplace(
      msi::NetSavingInput::Dispatch{.partition = p,
                                    .selector_live_in_split = true,
                                    .selector_live_in_host_before = true,
                                    .selector_live_in_host_after = true});
  // The split's copy keeps key 0: `if-eqz` (2). The host's switch goes from
  // keys 0..1 (3 + 8) to key 1 (3 + 6), and the 2 code units shed leave the
  // host.
  expect_terms(split_net_saving(in, config, true), 100 + 2, 5,
               5 + metadata() + load_params(2) + 5 + 2 - 2);
}

TEST_F(SplitNetSavingTest, RegionRejoinLaunchpadVoid) {
  SwitchFixture f;
  msi::Config config;
  auto m = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto plan = msi::RegionPlan::make({&m}, msi::ReturnVoid{}, nullptr);
  // The call block is `invoke; goto`. The invoke (3) is compiled into the host
  // and counts against the saving; the goto (1) costs dex only. The dex also
  // pays the metadata, the load-params and the body's one return.
  expect_terms(split_net_saving(region_input(plan, 1), config, true), 100, 3,
               3 + 1 + metadata() + load_params(2) + 1);
}

TEST_F(SplitNetSavingTest, RegionDirectReturnAddsAMoveResult) {
  SwitchFixture f;
  msi::Config config;
  auto m = region_closure(f.case0, f.dflt);
  auto plan = msi::RegionPlan::make(
      {&m}, msi::ReturnDirect{.value = {.reg = 1, .type = type::_int()}},
      nullptr);
  expect_terms(split_net_saving(region_input(plan, 1), config, true), 100,
               3 + 1, 3 + 1 + 1 + metadata() + load_params(2) + 1);
}

TEST_F(SplitNetSavingTest, RegionArrayChargesEachElementAsEmitted) {
  SwitchFixture f;
  msi::Config config;
  auto m = region_closure(f.case0, f.dflt);
  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  array.elements.push_back(
      {.value = {.reg = 1, .type = type::java_lang_Object()},
       .unpack = msi::Unpack::Plain});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_String()},
       .unpack = msi::Unpack::Cast});
  array.elements.push_back({.value = {.reg = 3, .type = type::_boolean()},
                            .unpack = msi::Unpack::Box});
  auto plan = msi::RegionPlan::make({&m}, std::move(array), nullptr);
  // Call block: `move-result-object`, then per element `const; aget-object`
  // (3), the Cast element's `check-cast` (2), the Box element's
  // `check-cast; invoke-virtual; move-result` (2 + 4). The compiled host counts
  // each index `const` at its widest form (3), as `Block::estimate_code_units`
  // counts the code it evicts; the dex holds a `const/4` (1).
  const int64_t launchpad = 1 + 3 * 3 + 2 + 2 + 4;
  const int64_t compiled_launchpad = launchpad + int64_t{3} * (3 - 1);
  // Split: `const` (the array's size; `new-array` takes it in a register),
  // `new-array`, per element `const; aput-object` (3), the Box element's
  // `invoke-static valueOf; move-result-object` (4).
  const int64_t split = 1 + 2 + 3 * 3 + 4;
  expect_terms(split_net_saving(region_input(plan, 1), config, true), 100,
               3 + compiled_launchpad,
               3 + launchpad + 1 + metadata() + load_params(2) + 1 + split);
}

TEST_F(SplitNetSavingTest, RegionPrimitiveArray) {
  SwitchFixture f;
  msi::Config config;
  auto m = region_closure(f.case0, f.dflt);
  msi::ReturnArray array{.element = type::_int(), .elements = {}};
  for (reg_t r : {1, 2}) {
    array.elements.push_back({.value = {.reg = r, .type = type::_int()},
                              .unpack = msi::Unpack::Plain});
  }
  auto plan = msi::RegionPlan::make({&m}, std::move(array), nullptr);
  const int64_t launchpad = 1 + 2 * 3;
  const int64_t compiled_launchpad = launchpad + int64_t{2} * (3 - 1);
  const int64_t split = 1 + 2 + 2 * 3;
  expect_terms(split_net_saving(region_input(plan, 1), config, true), 100,
               3 + compiled_launchpad,
               3 + launchpad + 1 + metadata() + load_params(2) + 1 + split);
}

TEST_F(SplitNetSavingTest, RegionSelectorDispatchesOnTheExit) {
  SwitchFixture f;
  msi::Config config;
  auto two = region_closure(f.case0, nullptr, {}, {f.dflt, f.case1});
  auto plan2 = msi::RegionPlan::make({&two}, msi::ReturnVoid{}, nullptr);
  // Two exits, one return block each: `move-result; if-eqz` (1 + 2) in the
  // host, a `const` before each of the two returns in the split.
  expect_terms(split_net_saving(region_input(plan2, 2, {0, 1}), config, true),
               100, 3 + 1 + 2,
               3 + 1 + 2 + 1 + metadata() + load_params(2) + 2 + 2);
  auto three = region_closure(f.case0, nullptr, {}, {f.dflt, f.case1, f.sw});
  auto plan3 = msi::RegionPlan::make({&three}, msi::ReturnVoid{}, nullptr);
  // Three exits: a packed switch over exit indexes 0..1 (3 + 8).
  expect_terms(
      split_net_saving(region_input(plan3, 3, {0, 1, 2}), config, true), 100,
      3 + 1 + 11, 3 + 1 + 11 + 1 + metadata() + load_params(2) + 3 + 3);
}

// An `Object[]` costs what a primitive array of the same size costs, plus a
// `check-cast` (2) in the call block for each element whose `Unpack` is `Cast`.
TEST_F(SplitNetSavingTest, RegionObjectArrayChargesACastPerCastElement) {
  SwitchFixture f;
  msi::Config config;
  auto m = region_closure(f.case0, f.dflt);
  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  array.elements.push_back(
      {.value = {.reg = 1, .type = type::java_lang_Object()},
       .unpack = msi::Unpack::Plain});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_String()},
       .unpack = msi::Unpack::Cast});
  auto plan = msi::RegionPlan::make({&m}, std::move(array), nullptr);
  const int64_t launchpad = 1 + 2 * 3 + 2;
  const int64_t compiled_launchpad = launchpad + int64_t{2} * (3 - 1);
  const int64_t split = 1 + 2 + 2 * 3;
  expect_terms(split_net_saving(region_input(plan, 1), config, true), 100,
               3 + compiled_launchpad,
               3 + launchpad + 1 + metadata() + load_params(2) + 1 + split);
}

TEST_F(SplitNetSavingTest, RegionFanCopiesTheSwitchOverItsCases) {
  SwitchFixture f;
  msi::Config config;
  auto c0 = region_closure(f.case0, f.dflt);
  auto c1 = region_closure(f.case1, f.dflt);
  auto p = f.partition({f.case0, f.case1});
  auto plan = msi::RegionPlan::make(
      {&c0, &c1}, msi::ReturnDirect{.value = {.reg = 1, .type = type::_int()}},
      &p);
  ASSERT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::Retarget);
  auto in = region_input(plan, 3);
  in.dispatch.emplace(
      msi::NetSavingInput::Dispatch{.partition = p,
                                    .selector_live_in_split = true,
                                    .selector_live_in_host_before = true,
                                    .selector_live_in_host_after = true});
  // The split's copy of the switch keeps keys 0..1 (3 + 8); its ungrouped
  // default returns a dummy `const`. The host's switch keeps every key.
  expect_terms(split_net_saving(in, config, true), 100, 3 + 1,
               3 + 1 + 1 + metadata() + load_params(2) + 3 + 11 + 1);
}

TEST_F(SplitNetSavingTest, RegionFanDummyIsSizedByItsConst) {
  SwitchFixture f;
  msi::Config config;
  auto c0 = region_closure(f.case0, f.dflt);
  auto c1 = region_closure(f.case1, f.dflt);
  auto p = f.partition({f.case0, f.case1});
  auto plan = msi::RegionPlan::make(
      {&c0, &c1}, msi::ReturnDirect{.value = {.reg = 1, .type = type::_long()}},
      &p);
  auto in = region_input(plan, 3);
  in.dispatch.emplace(
      msi::NetSavingInput::Dispatch{.partition = p,
                                    .selector_live_in_split = true,
                                    .selector_live_in_host_before = true,
                                    .selector_live_in_host_after = true});
  // As `RegionFanCopiesTheSwitchOverItsCases`, but the ungrouped default
  // returns a wide dummy, `const-wide/16` (2).
  expect_terms(split_net_saving(in, config, true), 100, 3 + 1,
               3 + 1 + 1 + metadata() + load_params(2) + 3 + 11 + 2);
}

TEST_F(SplitNetSavingTest, RegionPerCaseFanHasALaunchpadPerContinuation) {
  SwitchFixture f;
  msi::Config config;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case1));
  auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
  auto p = f.partition({f.case0, f.case1, f.dflt});
  auto plan = msi::RegionPlan::make({&c0, &c1, &d}, msi::ReturnVoid{}, &p);
  ASSERT_TRUE(std::holds_alternative<msi::ExitPerCase>(plan.exit()));
  auto in = region_input(plan, 3);
  in.dispatch.emplace(
      msi::NetSavingInput::Dispatch{.partition = p,
                                    .selector_live_in_split = true,
                                    .selector_live_in_host_before = true,
                                    .selector_live_in_host_after = true});
  in.passed_args = 6;
  in.passed_arg_registers = 6;
  // Case 0 and the default have one continuation and share a call block; case 1
  // has its own. Each `invoke; goto` call block spills its six argument
  // registers.
  const int64_t launchpads = 2;
  const int64_t hot = launchpads * (3 + 6);
  expect_terms(split_net_saving(in, config, true), 100, hot,
               hot + launchpads * 1 + metadata() + load_params(6) + 3 + 11);
}

TEST_F(SplitNetSavingTest, RegionFanTakingTheDefaultShedsTheHostKeys) {
  SwitchFixture f;
  msi::Config config;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
  auto p = f.partition({f.case0, f.dflt});
  auto plan = msi::RegionPlan::make({&c0, &d}, msi::ReturnVoid{}, &p);
  ASSERT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::DeleteGrouped);
  auto in = region_input(plan, 2);
  in.dispatch.emplace(
      msi::NetSavingInput::Dispatch{.partition = p,
                                    .selector_live_in_split = true,
                                    .selector_live_in_host_before = true,
                                    .selector_live_in_host_after = true});
  // The split's copy keeps key 0: `if-eqz` (2). The host deletes key 0 and
  // its switch goes from keys 0..1 (3 + 8) to key 1 (3 + 6); the 2 code units
  // shed leave the host.
  expect_terms(split_net_saving(in, config, true), 100 + 2, 3,
               3 + 1 + metadata() + load_params(2) + 2 + 2 - 2);
}
