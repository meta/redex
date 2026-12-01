/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// The region plan on its own: the shapes `RegionPlan::make` refuses.

#include <gtest/gtest.h>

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

TEST_F(RegionPlanTest, MakeSoloRegionSharesItsRejoin) {
  SwitchFixture f;
  auto member = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto plan = msi::RegionPlan::make({&member}, msi::ReturnVoid{});
  EXPECT_EQ(plan.host_switch_edit(), msi::HostSwitchEdit::None);
  EXPECT_EQ(plan.split_rtype(), type::_void());
  EXPECT_TRUE(plan.written_registers().empty());
}

TEST_F(RegionPlanTest, MakeWritesBackWhatItReturns) {
  SwitchFixture f;
  auto member = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0), {1});
  auto direct = msi::RegionPlan::make(
      {&member}, msi::ReturnDirect{.value = {.reg = 1, .type = type::_int()}});
  ASSERT_EQ(direct.written_registers().size(), 1u);
  EXPECT_EQ(direct.written_registers()[0].reg, 1u);
  EXPECT_EQ(direct.written_registers()[0].type, type::_int());
}

TEST_F(RegionPlanTest, MakeRefusesSeveralRegions) {
  SwitchFixture f;
  auto c0 = region_closure(f.case0, SwitchFixture::rejoin_of(f.case0));
  auto c1 = region_closure(f.case1, SwitchFixture::rejoin_of(f.case1));
  EXPECT_NO_THROW(msi::RegionPlan::make({&c0}, msi::ReturnVoid{}));
  EXPECT_THROW(msi::RegionPlan::make({&c0, &c1}, msi::ReturnVoid{}),
               RedexException);
}
