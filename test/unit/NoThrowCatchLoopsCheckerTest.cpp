/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "NoThrowCatchLoopsChecker.h"
#include "PassManager.h"
#include "ProguardConfiguration.h"
#include "RedexPropertiesManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "ThrowCatchLoopsFixture.h"
#include "TypeUtil.h"

using namespace throw_catch_loops_test;
using redex_properties::NoThrowCatchLoopsChecker;

namespace {

class IdlePass : public Pass {
 public:
  explicit IdlePass(const std::string& name) : Pass(name) {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {}
};

// Gives `LFoo;.m:()V` a throw-catch loop.
class MakeLoopPass : public Pass {
 public:
  MakeLoopPass() : Pass("MakeLoopPass") {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {
    auto* method = DexMethod::get_method("LFoo;.m:()V")->as_def();
    method->set_code(
        assembler::ircode_from_string(merged_retry(kLogException)));
    method->get_code()->build_cfg();
  }
};

class DestroyingMakeLoopPass : public MakeLoopPass {
 public:
  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return {{redex_properties::names::NoThrowCatchLoops,
             redex_properties::interactions::Destroys}};
  }
};

// Runs `passes` over `LFoo;.m:()V`, which has no loop at first. This checker is
// the only one, and runs after each pass if `deep` is set. Returns each pass's
// `methods_with_throw_catch_loops`, -1 where it is not set.
std::vector<int64_t> run(const std::vector<Pass*>& passes, bool deep = true) {
  // Static, since the checker registry keeps a pointer to every checker.
  static NoThrowCatchLoopsChecker checker;
  ClassCreator creator(DexType::make_type("LFoo;"));
  creator.set_super(type::java_lang_Object());
  creator.add_method(
      DexMethod::make_method("LFoo;.m:()V")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC,
              assembler::ircode_from_string("(" + attempt("t", "a") +
                                            handler_of("t") + "(return-void))"),
              false));
  DexStoresVector stores{DexStore("classes")};
  stores.front().add_classes({creator.create()});

  Json::Value json;
  json["pass_manager"]["check_properties_deep"] = deep;
  ConfigFiles config(json);
  config.parse_global_config();
  auto out_dir = redex::make_tmp_dir("NoThrowCatchLoopsCheckerTest%%%%%%%%");
  config.set_outdir(out_dir.path);
  redex_properties::Manager properties(config, {&checker});
  PassManager manager(passes,
                      std::make_unique<keep_rules::ProguardConfiguration>(),
                      config, RedexOptions(), &properties);
  manager.run_passes(stores, config);

  std::vector<int64_t> found;
  for (const auto& info : manager.get_pass_info()) {
    auto it = info.metrics.find("methods_with_throw_catch_loops");
    found.push_back(it == info.metrics.end() ? -1 : it->second);
  }
  return found;
}

} // namespace

class NoThrowCatchLoopsCheckerTest : public RedexTest {};

TEST_F(NoThrowCatchLoopsCheckerTest, findsLoopWithoutChangingTheCode) {
  auto code = assembler::ircode_from_string(merged_retry(kLogException));
  auto linear = show(code.get());
  EXPECT_TRUE(NoThrowCatchLoopsChecker::has_throw_catch_loop(*code));
  EXPECT_EQ(show(code.get()), linear);
  code->build_cfg();
  auto cfg = show(code->cfg());
  EXPECT_TRUE(NoThrowCatchLoopsChecker::has_throw_catch_loop(*code));
  EXPECT_EQ(show(code->cfg()), cfg);
}

// The metric also counts methods that the pass did not change.
TEST_F(NoThrowCatchLoopsCheckerTest, countsMethodsAfterEachPass) {
  IdlePass before("BeforePass");
  MakeLoopPass make_loop;
  IdlePass after("AfterPass");
  EXPECT_EQ(run({&before, &make_loop, &after}),
            (std::vector<int64_t>{0, 1, 1}));
}

TEST_F(NoThrowCatchLoopsCheckerTest, staysOffWithoutDeepChecks) {
  IdlePass before("BeforePass");
  MakeLoopPass make_loop;
  EXPECT_EQ(run({&before, &make_loop}, /* deep */ false),
            (std::vector<int64_t>{-1, -1}));
}

TEST_F(NoThrowCatchLoopsCheckerTest, staysQuietWhenPropertyNotEstablished) {
  IdlePass before("BeforePass");
  DestroyingMakeLoopPass make_loop;
  EXPECT_EQ(run({&before, &make_loop}), (std::vector<int64_t>{0, -1}));
}
