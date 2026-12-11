/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <functional>
#include <memory>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "InstructionSequenceOutliner.h"
#include "KotlinLambdaDeduplicationPass.h"
#include "MakePublicPass.h"
#include "RedexPropertiesManager.h"
#include "RedexTest.h"
#include "VerticalMerging.h"

namespace {

// A pass that can leave a reference that another package cannot access.
struct PassNeedingMakePublic {
  std::string name;
  std::function<std::unique_ptr<Pass>()> create;
};

// Whether `NeedsEverythingPublic` is established after `passes` run in order.
// The pass-order check rejects an order that leaves it established at the end.
bool needs_everything_public_after(const std::vector<Pass*>& passes) {
  ConfigFiles conf(Json::nullValue);
  redex_properties::Manager manager(conf, {});
  for (auto* pass : passes) {
    manager.apply(pass->get_property_interactions());
  }
  return manager.get_established().count(
             redex_properties::names::NeedsEverythingPublic) != 0;
}

} // namespace

class NeedsEverythingPublicTest
    : public RedexTest,
      public ::testing::WithParamInterface<PassNeedingMakePublic> {};

TEST_P(NeedsEverythingPublicTest, holds_until_make_public_pass) {
  auto pass = GetParam().create();
  MakePublicPass make_public;

  EXPECT_TRUE(needs_everything_public_after({pass.get()}));
  EXPECT_FALSE(needs_everything_public_after({pass.get(), &make_public}));
}

INSTANTIATE_TEST_SUITE_P(
    PassesNeedingMakePublic,
    NeedsEverythingPublicTest,
    ::testing::Values(
        PassNeedingMakePublic{
            "VerticalMerging",
            [] { return std::make_unique<VerticalMergingPass>(); }},
        PassNeedingMakePublic{
            "KotlinLambdaDeduplication",
            [] { return std::make_unique<KotlinLambdaDeduplicationPass>(); }},
        PassNeedingMakePublic{
            "InstructionSequenceOutliner",
            [] { return std::make_unique<InstructionSequenceOutliner>(); }}),
    [](const ::testing::TestParamInfo<PassNeedingMakePublic>& info) {
      return info.param.name;
    });
