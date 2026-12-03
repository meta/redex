/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// The region plan on its own: which typed results a primitive array carries,
// what `RegionPlan::make` derives from a candidate's members, the shapes it
// refuses, and the live exits `resolve_live_exits` finds for them.

#include <gtest/gtest.h>

#include <initializer_list>
#include <memory>
#include <optional>
#include <variant>
#include <vector>

#include "ControlFlow.h"
#include "IRCode.h"
#include "RedexTest.h"
#include "RegionPlan.h"
#include "SplitNetSaving.h"
#include "SwitchFixture.h"
#include "TypeUtil.h"

namespace msi = method_splitting_impl;
using method_splitting_test::region_closure;
using method_splitting_test::SwitchFixture;

class RegionPlanTest : public RedexTest {};

namespace {

// Each result may be returned only as its own type.
bool only_its_own_type(const msi::TypedLiveOut& lo, const DexType* t) {
  return lo.type == t;
}

// Each result may be returned as its own type, and an integral one also as
// `int`.
bool also_as_int(const msi::TypedLiveOut& lo, const DexType* t) {
  return lo.type == t || (type::is_integral(lo.type) && t == type::_int());
}

const DexType* element(
    std::initializer_list<const DexType*> types,
    const msi::MayWriteBack& may_write_back = only_its_own_type) {
  std::vector<msi::TypedLiveOut> live_outs;
  reg_t reg = 0;
  for (const auto* t : types) {
    live_outs.push_back({.reg = reg, .type = t});
    reg += 2;
  }
  return msi::primitive_array_element(live_outs, may_write_back);
}

} // namespace

TEST_F(RegionPlanTest, PrimitiveArrayElement_IntOrFloat) {
  // `int` or `float`: what a plain `aget` gives back.
  EXPECT_EQ(element({type::_int(), type::_int()}), type::_int());
  EXPECT_EQ(element({type::_float(), type::_float(), type::_float()}),
            type::_float());
}

TEST_F(RegionPlanTest, PrimitiveArrayElement_RefusesWhatAPlainArrayLoses) {
  // A narrow value comes back from `aget` as an `int`, which these results may
  // not be returned as.
  EXPECT_EQ(element({type::_short(), type::_short()}), nullptr);
  EXPECT_EQ(element({type::_boolean(), type::_boolean()}), nullptr);
  EXPECT_EQ(element({type::_byte(), type::_char()}), nullptr);
  // One array holds one element type.
  EXPECT_EQ(element({type::_int(), type::_float()}), nullptr);
  // A wide value fits neither an `int[]` nor a `float[]`.
  EXPECT_EQ(element({type::_long(), type::_long()}), nullptr);
}

TEST_F(RegionPlanTest, PrimitiveArrayElement_NarrowValuesAnIntMayReplace) {
  // Where an `int` may take the place of each narrow value, an `int[]`
  // carries them.
  EXPECT_EQ(element({type::_byte(), type::_int()}, also_as_int), type::_int());
  EXPECT_EQ(element({type::_boolean(), type::_char()}, also_as_int),
            type::_int());
  // A `float` never becomes an `int`.
  EXPECT_EQ(element({type::_byte(), type::_float()}, also_as_int), nullptr);
}

TEST_F(RegionPlanTest, PlanRegionReturnWritesBackTheArrayElementType) {
  msi::Config config;
  config.region_multi_primitive_array = true;
  const std::vector<msi::TypedLiveOut> live_outs{
      {.reg = 1, .type = type::_byte()}, {.reg = 2, .type = type::_int()}};
  const auto ret = msi::plan_region_return(config, live_outs, also_as_int);
  ASSERT_TRUE(ret.has_value());
  const auto* array = std::get_if<msi::ReturnArray>(&*ret);
  ASSERT_NE(array, nullptr);
  EXPECT_EQ(array->element, type::_int());
  ASSERT_EQ(array->elements.size(), 2u);
  for (const auto& e : array->elements) {
    EXPECT_EQ(e.type, type::_int());
  }
}

TEST_F(RegionPlanTest, PrimitiveArrayElement_RequiresTwoLiveOuts) {
  // An array return carries at least two values.
  EXPECT_THROW(element({}), RedexException);
  EXPECT_THROW(element({type::_int()}), RedexException);
}

TEST_F(RegionPlanTest, MakeSoloRegionSharesItsRejoin) {
  SwitchFixture f;
  auto member = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto plan = msi::RegionPlan::make({&member}, msi::ReturnVoid{}, nullptr);
  EXPECT_TRUE(std::holds_alternative<msi::ExitShared>(plan.exit()));
  EXPECT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::None);
  EXPECT_EQ(plan.split_rtype(), type::_void());
  EXPECT_TRUE(plan.written_registers().empty());
}

TEST_F(RegionPlanTest, MakeWritesBackWhatItReturns) {
  SwitchFixture f;
  auto member = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0), {1});
  auto direct = msi::RegionPlan::make(
      {&member},
      msi::ReturnDirect{.value = {.reg = 1, .type = type::_int()}},
      nullptr);
  ASSERT_EQ(direct.written_registers().size(), 1u);
  EXPECT_EQ(direct.written_registers()[0].reg, 1u);
  EXPECT_EQ(direct.written_registers()[0].type, type::_int());
}

TEST_F(RegionPlanTest, MakeFanRetargetsWhenTheDefaultStays) {
  SwitchFixture f;
  // Both members record case 0's continuation, as two cases with one
  // continuation do; the fixture's case 1 continues elsewhere, but `make` reads
  // only the closures. The default edge stays in the host, so the switch group
  // cannot delete its keys: each grouped edge goes to the call block.
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case0));
  const auto dispatch = f.partition({c0.target, c1.target});
  auto plan = msi::RegionPlan::make({&c0, &c1}, msi::ReturnVoid{}, &dispatch);
  EXPECT_TRUE(std::holds_alternative<msi::ExitShared>(plan.exit()));
  EXPECT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::Retarget);
}

TEST_F(RegionPlanTest, MakeFanDeletesGroupedKeysWhenItTakesTheDefault) {
  SwitchFixture f;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
  const auto dispatch = f.partition({c0.target, d.target});
  auto plan = msi::RegionPlan::make({&c0, &d}, msi::ReturnVoid{}, &dispatch);
  EXPECT_TRUE(std::holds_alternative<msi::ExitShared>(plan.exit()));
  EXPECT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::DeleteGrouped);
}

TEST_F(RegionPlanTest, MakeFanWhoseMembersRejoinApartHasPerCaseExits) {
  SwitchFixture f;
  ASSERT_NE(SwitchFixture::rejoin_of(f.case0),
            SwitchFixture::rejoin_of(f.case1));
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case1));
  auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
  // One call block per continuation needs every grouped edge, even with the
  // default taken.
  const auto dispatch = f.partition({c0.target, c1.target, d.target});
  auto plan =
      msi::RegionPlan::make({&c0, &c1, &d}, msi::ReturnVoid{}, &dispatch);
  const auto* per_case = std::get_if<msi::ExitPerCase>(&plan.exit());
  ASSERT_NE(per_case, nullptr);
  // Case 0 and the default continue at one block, case 1 at another.
  EXPECT_EQ(per_case->continuations, 2u);
  EXPECT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::Retarget);
}

TEST_F(RegionPlanTest, MakeRefusesAFanWithoutDispatcher) {
  SwitchFixture f;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case0));
  EXPECT_THROW(msi::RegionPlan::make({&c0, &c1}, msi::ReturnVoid{}, nullptr),
               RedexException);
  const auto solo = f.partition({c0.target});
  EXPECT_THROW(msi::RegionPlan::make({&c0}, msi::ReturnVoid{}, &solo),
               RedexException);
}

// A switch group returns at most one result; an array return belongs to a
// single region.
TEST_F(RegionPlanTest, MakeRefusesAnArrayFromAFan) {
  SwitchFixture f;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0), {1, 2});
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case0), {1, 2});
  const msi::TypedLiveOut v1{.reg = 1, .type = type::_int()};
  const msi::TypedLiveOut v2{.reg = 2, .type = type::_int()};
  msi::ReturnArray array{.element = type::_int(), .elements = {v1, v2}};
  const auto fan = f.partition({c0.target, c1.target});
  EXPECT_THROW(msi::RegionPlan::make({&c0, &c1}, array, &fan), RedexException);
}

namespace {

// Redirects `member`'s exit edge to a new block that goes on to the old
// target, as an earlier split in the same method can.
void redirect_exit(const msi::Closure& member) {
  auto edges = member.region->members.exit_edges();
  ASSERT_EQ(edges.size(), 1u);
  auto* e = edges.front();
  auto& cfg = e->src()->cfg();
  auto* trampoline = cfg.create_block();
  cfg.add_edge(trampoline, e->target(), cfg::EDGE_GOTO);
  cfg.set_edge_target(e, trampoline);
}

} // namespace

// The cases of a switch group have one continuation. Once an earlier split
// redirects the exit of any case, the front one or another, the switch group is
// stale.
TEST_F(RegionPlanTest, LiveExitsOfAFanNeedEveryMemberAtTheRejoin) {
  for (size_t redirected = 0; redirected <= 2; ++redirected) {
    SwitchFixture f;
    auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
    auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
    const std::vector<const msi::Closure*> members{&c0, &d};
    const auto dispatch = f.partition({c0.target, d.target});
    auto plan = msi::RegionPlan::make(members, msi::ReturnVoid{}, &dispatch);
    if (redirected < members.size()) {
      redirect_exit(*members[redirected]);
      EXPECT_FALSE(msi::resolve_live_exits(plan, members).has_value())
          << "member " << redirected;
    } else {
      auto live = msi::resolve_live_exits(plan, members);
      ASSERT_TRUE(live.has_value());
      EXPECT_EQ(std::get<msi::SharedExit>(*live).target,
                SwitchFixture::rejoin_of(f.case0));
    }
  }
}

// A switch group whose cases have different continuations is charged one call
// block per continuation. Once an earlier split redirects the exit of a case
// that shared its continuation, the switch group would need more call blocks
// than it was charged for, so it is stale.
TEST_F(RegionPlanTest,
       LiveExitsOfAPerCaseFanNeedNoMoreContinuationsThanCharged) {
  SwitchFixture f;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case1));
  auto d = region_closure(f.dflt, SwitchFixture::rejoin_of(f.dflt));
  const std::vector<const msi::Closure*> members{&c0, &c1, &d};
  const auto dispatch = f.partition({c0.target, c1.target, d.target});
  auto plan = msi::RegionPlan::make(members, msi::ReturnVoid{}, &dispatch);
  ASSERT_EQ(std::get<msi::ExitPerCase>(plan.exit()).continuations, 2u);
  auto live = msi::resolve_live_exits(plan, members);
  ASSERT_TRUE(live.has_value());
  EXPECT_TRUE(std::holds_alternative<msi::PerCaseExits>(*live));
  redirect_exit(d);
  EXPECT_FALSE(msi::resolve_live_exits(plan, members).has_value());
}
