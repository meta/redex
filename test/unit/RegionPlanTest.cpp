/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// The region plan on its own: which kind of array a set of typed results calls
// for, what `RegionPlan::make` derives from a candidate's members, the shapes
// it refuses, and the exits `resolve_live_exits` finds for them in the current
// CFG.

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

std::optional<msi::ArrayTier> tier_of(
    std::initializer_list<const DexType*> types) {
  std::vector<msi::TypedLiveOut> live_outs;
  reg_t reg = 0;
  for (const auto* t : types) {
    live_outs.push_back({.reg = reg, .type = t});
    reg += 2;
  }
  return msi::classify_array_tier(live_outs, only_its_own_type);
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
    EXPECT_EQ(e.value.type, type::_int());
  }
}

TEST_F(RegionPlanTest, PrimitiveArrayElement_RequiresTwoLiveOuts) {
  // An array return carries at least two values.
  EXPECT_THROW(element({}), RedexException);
  EXPECT_THROW(element({type::_int()}), RedexException);
}

TEST_F(RegionPlanTest, ClassifyArrayTier_Primitive) {
  EXPECT_EQ(tier_of({type::_int(), type::_int()}), msi::ArrayTier::Primitive);
}

TEST_F(RegionPlanTest, ClassifyArrayTier_Object) {
  EXPECT_EQ(tier_of({type::java_lang_String(), type::java_lang_Object()}),
            msi::ArrayTier::Object);
}

TEST_F(RegionPlanTest, ClassifyArrayTier_Wide) {
  EXPECT_EQ(tier_of({type::_long(), type::_long()}), msi::ArrayTier::Wide);
  EXPECT_EQ(tier_of({type::_double(), type::_double()}), msi::ArrayTier::Wide);
  // Boxing has no wide path, and a wide array holds one kind.
  EXPECT_EQ(tier_of({type::_long(), type::_double()}), std::nullopt);
  EXPECT_EQ(tier_of({type::_long(), type::_int()}), std::nullopt);
  EXPECT_EQ(tier_of({type::_double(), type::java_lang_Object()}), std::nullopt);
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

  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  array.elements.push_back({.value = {.reg = 1, .type = type::_boolean()},
                            .unpack = msi::Unpack::Box});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_String()},
       .unpack = msi::Unpack::Cast});
  auto boxed = msi::RegionPlan::make({&member}, std::move(array), nullptr);
  auto written = boxed.written_registers();
  ASSERT_EQ(written.size(), 2u);
  EXPECT_EQ(written[0].type, type::_boolean());
  EXPECT_EQ(written[1].reg, 2u);
  EXPECT_EQ(written[1].type, type::java_lang_String());
}

// An `Object[]` return gives each element back at its own type, and brings the
// class of each cast into the dex besides `Object[]` itself.
TEST_F(RegionPlanTest, MakeObjectArrayWritesBackAndReferencesItsCasts) {
  SwitchFixture f;
  auto member =
      region_closure(f.case0, SwitchFixture::rejoin_of(f.case0), {1, 2});
  const msi::TypedLiveOut v1{.reg = 1, .type = type::java_lang_Object()};
  const msi::TypedLiveOut v2{.reg = 2, .type = type::java_lang_String()};
  auto plan = msi::RegionPlan::make(
      {&member},
      msi::ReturnArray{
          .element = type::java_lang_Object(),
          .elements = {{.value = v1, .unpack = msi::Unpack::Plain},
                       {.value = v2, .unpack = msi::Unpack::Cast}}},
      nullptr);
  auto* object_array = type::make_array_type(type::java_lang_Object());
  EXPECT_EQ(plan.split_rtype(), object_array);
  const auto written = plan.written_registers();
  ASSERT_EQ(written.size(), 2u);
  EXPECT_EQ(written[0].reg, 1u);
  EXPECT_EQ(written[0].type, type::java_lang_Object());
  EXPECT_EQ(written[1].reg, 2u);
  EXPECT_EQ(written[1].type, type::java_lang_String());
  std::vector<const DexType*> refs;
  std::vector<DexMethodRef*> method_refs;
  plan.collect_refs(refs, method_refs);
  EXPECT_EQ(
      refs,
      (std::vector<const DexType*>{object_array, type::java_lang_String()}));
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
  msi::ReturnArray array{
      .element = type::_int(),
      .elements = {{.value = v1, .unpack = msi::Unpack::Plain},
                   {.value = v2, .unpack = msi::Unpack::Plain}}};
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

TEST_F(RegionPlanTest, MakeReturnsTheSelectorOfAMultiExitRegion) {
  SwitchFixture f;
  auto member = region_closure(
      f.case0, nullptr, {},
      {SwitchFixture::rejoin_of(f.case0), SwitchFixture::rejoin_of(f.case1)});
  auto plan = msi::RegionPlan::make({&member}, msi::ReturnVoid{}, nullptr);
  EXPECT_TRUE(std::holds_alternative<msi::ReturnSelector>(plan.ret()));
  EXPECT_TRUE(std::holds_alternative<msi::ExitMultiExit>(plan.exit()));
  EXPECT_EQ(plan.split_rtype(), type::_int());
  EXPECT_TRUE(plan.written_registers().empty());
  // A region with several exits cannot return a value.
  EXPECT_THROW(msi::RegionPlan::make(
                   {&member},
                   msi::ReturnDirect{.value = {.reg = 1, .type = type::_int()}},
                   nullptr),
               RedexException);
}

// The plan of a region with several exits is costed for those exits, with an
// exit index and a dispatch arm each. Once an earlier split in the same method
// routes an edge between two of its blocks through a new host block, the region
// has one exit more, and the plan no longer matches it.
TEST_F(RegionPlanTest, LiveExitsOfAMultiExitRegionMatchItsPlan) {
  auto code = assembler::ircode_from_string(R"((
    (load-param v0)
    (if-eqz v0 :head)
    (return-void)
    (:head)
    (const v1 1)
    (if-nez v0 :x1)
    (const v1 2)
    (goto :x0)
    (:x0)
    (const v1 3)
    (return-void)
    (:x1)
    (const v1 4)
    (return-void)
  ))");
  code->build_cfg();
  auto& cfg = code->cfg();
  // The block whose first instruction is `const v1 <literal>`.
  auto block_of = [&](int64_t literal) -> cfg::Block* {
    for (auto* b : cfg.blocks()) {
      auto first = b->get_first_insn();
      if (first != b->end() && first->insn->opcode() == OPCODE_CONST &&
          first->insn->get_literal() == literal) {
        return b;
      }
    }
    return nullptr;
  };
  auto* head = block_of(1);
  auto* mid = block_of(2);
  auto* x0 = block_of(3);
  auto* x1 = block_of(4);
  ASSERT_TRUE(head && mid && x0 && x1);
  auto member = region_closure(head, nullptr, {}, {x0, x1});
  member.region->members =
      msi::RegionMembers(std::vector<cfg::Block*>{head, mid});
  auto plan = msi::RegionPlan::make({&member}, msi::ReturnVoid{}, nullptr);
  auto live = msi::resolve_live_exits(plan, {&member});
  ASSERT_TRUE(live.has_value());
  EXPECT_EQ(std::get<msi::MultiExits>(*live).targets,
            (std::vector<cfg::Block*>{x0, x1}));

  cfg::Edge* inner = nullptr;
  for (auto* e : head->succs()) {
    if (e->target() == mid) {
      inner = e;
    }
  }
  ASSERT_NE(inner, nullptr);
  auto* trampoline = cfg.create_block();
  cfg.add_edge(trampoline, mid, cfg::EDGE_GOTO);
  cfg.set_edge_target(inner, trampoline);
  EXPECT_FALSE(msi::resolve_live_exits(plan, {&member}).has_value());
}

TEST_F(RegionPlanTest, CollectRefsChargesOnlyTheRefsTheSplitEmits) {
  SwitchFixture f;
  auto member = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  msi::ReturnArray array{.element = type::java_lang_Object(), .elements = {}};
  // An element already typed `Object` comes back from `aget-object` as is:
  // no `check-cast`, so no type-ref.
  array.elements.push_back(
      {.value = {.reg = 1, .type = type::java_lang_Object()},
       .unpack = msi::Unpack::Plain});
  array.elements.push_back(
      {.value = {.reg = 2, .type = type::java_lang_String()},
       .unpack = msi::Unpack::Cast});
  array.elements.push_back(
      {.value = {.reg = 3, .type = type::_int()}, .unpack = msi::Unpack::Box});
  auto plan = msi::RegionPlan::make({&member}, std::move(array), nullptr);
  std::vector<const DexType*> type_refs;
  std::vector<DexMethodRef*> method_refs;
  plan.collect_refs(type_refs, method_refs);
  // A boxed element adds its wrapper's `valueOf` and `intValue`; their
  // prototypes, the wrapper included, are charged from the method-refs.
  EXPECT_EQ(type_refs,
            (std::vector<const DexType*>{
                type::make_array_type(type::java_lang_Object()),
                type::java_lang_String()}));
  EXPECT_EQ(
      method_refs,
      (std::vector<DexMethodRef*>{
          type::make_value_of_method_for_type(type::java_lang_Integer()),
          type::make_unboxing_method_for_type(type::java_lang_Integer())}));
}

// A boxed `Object[]` is the array return of last resort: every set of results
// that an `int[]`, a `float[]` or a plain `Object[]` can carry gets that array.
TEST_F(RegionPlanTest, ClassifyArrayTier_BoxesOnlyWhatNoTypedArrayCarries) {
  const std::vector<const DexType*> types{type::_boolean(),
                                          type::_byte(),
                                          type::_char(),
                                          type::_short(),
                                          type::_int(),
                                          type::_float(),
                                          type::java_lang_Object(),
                                          type::java_lang_String()};
  for (const auto* a : types) {
    for (const auto* b : types) {
      const auto tier = tier_of({a, b});
      ASSERT_TRUE(tier.has_value()) << show(a) << " " << show(b);
      const bool same_primitive =
          a == b && (a == type::_int() || a == type::_float());
      const bool references = type::is_object(a) && type::is_object(b);
      if (same_primitive) {
        EXPECT_EQ(*tier, msi::ArrayTier::Primitive) << show(a);
      } else if (references) {
        EXPECT_EQ(*tier, msi::ArrayTier::Object) << show(a) << " " << show(b);
      } else {
        EXPECT_EQ(*tier, msi::ArrayTier::Boxed) << show(a) << " " << show(b);
      }
    }
  }
  // A single value is returned directly, whatever its type.
  for (const auto* t : types) {
    const std::vector<msi::TypedLiveOut> one{{.reg = 0, .type = t}};
    const auto ret =
        msi::plan_region_return(msi::Config{}, one, only_its_own_type);
    ASSERT_TRUE(ret.has_value()) << show(t);
    EXPECT_TRUE(std::holds_alternative<msi::ReturnDirect>(*ret)) << show(t);
  }
}
