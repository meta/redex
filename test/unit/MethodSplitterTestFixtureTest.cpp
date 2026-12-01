/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Meta-tests for the splitter test fixture library.
// These tests validate the fixture builders themselves before any
// production test depends on them.

#include <gtest/gtest.h>

#include <algorithm>
#include <string>

#include "ControlFlow.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "MethodSplitterTestFixture.h"
#include "MethodSplittingPass.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"

namespace mt = method_splitting_test;

class MethodSplitterTestFixtureTest : public RedexTest {};

TEST_F(MethodSplitterTestFixtureTest, FixtureSmoke_HotColdHotCfgParses) {
  auto code = assembler::ircode_from_string(
      mt::hotColdHotCfg(mt::sputChain(20, ""), "(I)V"));
  ASSERT_NE(code, nullptr);
  code->build_cfg();
  EXPECT_GE(code->cfg().num_blocks(), 3u);
}

TEST_F(MethodSplitterTestFixtureTest, FixtureSmoke_MultiBlockHammockCfgParses) {
  auto code = assembler::ircode_from_string(mt::multiBlockHammockCfg(
      mt::sputChain(5, ""), mt::sputChain(5, ""), mt::sputChain(5, "")));
  ASSERT_NE(code, nullptr);
  code->build_cfg();
  EXPECT_GE(code->cfg().num_blocks(), 5u);
}

TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_TemplatesHaveNoThrowEdgesOnColdBoundary) {
  auto code = assembler::ircode_from_string(
      mt::hotColdHotCfg(mt::sputChain(20, ""), "(I)V"));
  code->build_cfg();
  for (auto* b : code->cfg().blocks()) {
    for (const auto* e : b->preds()) {
      EXPECT_NE(e->type(), cfg::EDGE_THROW);
    }
    for (const auto* e : b->succs()) {
      EXPECT_NE(e->type(), cfg::EDGE_THROW);
    }
  }
}

TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_HotnessConstantsClassifyExpectedBlocks) {
  // Hot constants -> at least one block classifies as hot; cold
  // constants -> at least one block classifies as cold.
  auto code = assembler::ircode_from_string(
      mt::hotColdHotCfg(mt::sputChain(20, ""), "(I)V"));
  code->build_cfg();
  // Named for what it computes: `foreach_val_early` stops at the first
  // positive val, so this is ANY-val, not all-vals. The fixtures emit uniformly
  // (1.0 1.0) or (0.0 0.0) blocks, so the two agree here -- but a future
  // fixture mixing hot and cold vals in one block would be classified hot.
  auto has_any_hot_val = [](cfg::Block* b) -> bool {
    const auto* sb = source_blocks::get_first_source_block(b);
    if (sb == nullptr) {
      return false;
    }
    bool hot = false;
    sb->foreach_val_early([&hot](const auto& v) {
      hot = (v && v->val > 0.0f);
      return hot;
    });
    return hot;
  };
  bool saw_hot = false;
  bool saw_cold = false;
  for (auto* b : code->cfg().blocks()) {
    if (source_blocks::get_first_source_block(b) == nullptr) {
      continue;
    }
    if (has_any_hot_val(b)) {
      saw_hot = true;
    } else {
      saw_cold = true;
    }
  }
  EXPECT_TRUE(saw_hot);
  EXPECT_TRUE(saw_cold);
}

// Every region test relies on `regionTestConfig()` lowering the production
// size floors, so that a fixture a few dozen code units long is split at all.
// The same small cold chain moves out under it, and stays in the host under
// the production defaults with only region splitting turned on.
TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_RegionTestConfigLowersProductionFloors) {
  const auto code = mt::hotColdHotCfg(mt::sputChain(20, "c"));

  auto lowered = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(mt::countFieldRefsIn(lowered, "c", mt::Where::AllSplits), 20u)
      << mt::describeSelection(lowered);
  EXPECT_EQ(mt::countFieldRefs(lowered.main_method, "c"), 0u);

  method_splitting_impl::Config production;
  production.enable_region_splitting = true;
  auto unlowered = mt::runSplitter("(I)V", code, production);
  EXPECT_TRUE(unlowered.region_splits.empty());
  EXPECT_TRUE(unlowered.suffix_splits.empty());
  EXPECT_EQ(mt::countFieldRefs(unlowered.main_method, "c"), 20u);
}

TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_RunRegionSplitterReturnsClassifiedResults) {
  // The harness runs cleanly and the returned splits are classified
  // by `SplitKind` tag (not by name substring). Per-feature tests
  // assert on counts; this only verifies the harness wiring and the
  // typed-tag filter.
  auto res = mt::runSplitter("(I)V",
                             mt::hotColdHotCfg(mt::sputChain(100, "")),
                             mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty())
      << "the harness classified no region split";
  // The fixture sorts splits by the `SplitKind` emission recorded, and
  // emission names a split `$region` from that same `kind`. So matching names
  // show that the fixture reads the recorded tag; they are not an independent
  // check of the tag.
  for (auto* m : res.region_splits) {
    EXPECT_NE(m->get_name()->str().find("$region"), std::string::npos)
        << "tagged Region but not named as one: " << show(m);
  }
  for (auto* m : res.suffix_splits) {
    EXPECT_EQ(m->get_name()->str().find("$region"), std::string::npos)
        << "named as a region split but not tagged Region: " << show(m);
  }
}

TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_DeterminismHarnessRunsTwiceCleanly) {
  // The harness runs the same fixture twice and reports whether the two
  // runs' split signatures (which markers landed in which split) match.
  // Per-feature determinism tests assert on specific behavior; here we only
  // verify the harness on a region-shaped fixture that splits.
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    auto res =
        mt::runSplitter("(I)V", mt::hotColdHotCfg(mt::sputChain(100, "")),
                        mt::regionTestConfig(), prefix);
    // Two runs that split nothing compare equal, so the comparison only says
    // something about determinism when each run actually splits.
    EXPECT_FALSE(res.region_splits.empty())
        << "fixture must produce at least one region split";
    return res;
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterTestFixtureTest, FixtureSmoke_SputChainStoresTheGivenReg) {
  EXPECT_EQ(mt::sputChain(2, "x", "v3"),
            "(sput v3 \"LFoo;.x_0:I\")\n(sput v3 \"LFoo;.x_1:I\")\n");
}

TEST_F(MethodSplitterTestFixtureTest, FixtureSmoke_SizedChainRoundsUp) {
  EXPECT_EQ(mt::sizedChain(4, "c"), mt::sputChain(2, "c"));
  EXPECT_EQ(mt::sizedChain(5, "c"), mt::sputChain(3, "c"));
}

// The hook gets the host before the splitter does: marked `no_outlining`
// there, the host is not split, while the same code unmarked is.
TEST_F(MethodSplitterTestFixtureTest, FixtureSmoke_BeforeSplitSeesTheHost) {
  const auto code = mt::hotColdHotCfg(mt::sputChain(100, ""));
  auto unmarked = mt::runSplitter("(I)V", code);
  ASSERT_FALSE(unmarked.suffix_splits.empty());
  DexMethod* seen = nullptr;
  auto marked = mt::runSplitter("(I)V", code, mt::splitterTestConfig(), "LFoo",
                                {}, [&seen](DexMethod* m) {
                                  seen = m;
                                  m->rstate.set_no_outlining();
                                });
  EXPECT_EQ(seen, marked.main_method);
  EXPECT_TRUE(marked.suffix_splits.empty());
}

TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_TypeCheckFailureNamesErrors) {
  auto make = [](const std::string& name, const std::string& code) {
    auto* m = DexMethod::make_method("LTypeCheckSmoke;." + name + ":(I)V")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                  assembler::ircode_from_string(code),
                                  /* is_virtual */ false);
    m->get_code()->build_cfg();
    return m;
  };
  EXPECT_EQ(mt::typeCheckFailure(make("good", R"(
    (
      (load-param v0)
      (sput v0 "LFoo;.f:I")
      (return-void)
    ))")),
            "");
  EXPECT_NE(mt::typeCheckFailure(make("bad", R"(
    (
      (load-param v0)
      (sput-object v0 "LFoo;.o:Ljava/lang/Object;")
      (return-void)
    ))")),
            "");
}

// `typeCheckFailure` accepts what constructor inlining leaves when it inlines
// a `Sub.<init>` that only calls `super()`: a `new-instance` of `Sub`
// initialized by `Base.<init>`.
TEST_F(MethodSplitterTestFixtureTest,
       FixtureSmoke_TypeCheckFailureAcceptsASuperclassInit) {
  ClassCreator base(DexType::make_type("LBaseTypeCheckSmoke;"));
  base.set_super(type::java_lang_Object());
  auto* base_type = base.create()->get_type();
  ClassCreator sub(DexType::make_type("LSubTypeCheckSmoke;"));
  sub.set_super(base_type);
  sub.create();
  auto* m = assembler::method_from_string(R"(
    (method (public static) "LTypeCheckSmoke;.superInit:()V"
      (
        (new-instance "LSubTypeCheckSmoke;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LBaseTypeCheckSmoke;.<init>:()V")
        (return-void)
      )
    )
  )");
  m->get_code()->build_cfg();
  EXPECT_EQ(mt::typeCheckFailure(m), "");
}

// Every bound `region_*` option of `MethodSplittingPass` has an entry in
// `mt::kCapabilities`, and every entry names a bound option: an option left out
// of the table cannot be switched by name.
TEST_F(MethodSplitterTestFixtureTest, EveryRegionCapabilityHasATableRow) {
  MethodSplittingPass pass;
  const auto params = pass.reflect().params;
  auto has_row = [](const std::string& name) {
    return std::any_of(mt::kCapabilities.begin(), mt::kCapabilities.end(),
                       [&](const auto& cap) { return cap.name == name; });
  };
  for (const auto& [name, param] : params) {
    if (!name.starts_with("region_")) {
      continue;
    }
    EXPECT_TRUE(has_row(name)) << name << " has no row in mt::kCapabilities";
  }
  for (const auto& cap : mt::kCapabilities) {
    EXPECT_TRUE(params.contains(std::string(cap.name)))
        << cap.name << " is not a bound option of MethodSplittingPass";
  }
}

// Each entry switches its own option, and leaves a configuration that
// `Config::validate` accepts.
TEST_F(MethodSplitterTestFixtureTest, CapabilityRowsSwitchTheirCapability) {
  for (const auto& cap : mt::kCapabilities) {
    EXPECT_EQ(cap.is_on(mt::regionTestConfig()),
              cap.is_on(method_splitting_impl::Config{}))
        << cap.name;
    EXPECT_FALSE(cap.is_on(mt::allCapabilitiesOff())) << cap.name;
    auto only = mt::only({cap.name});
    EXPECT_TRUE(cap.is_on(only)) << mt::describeCapabilities(only);
    only.validate();
    auto without = mt::without({cap.name});
    EXPECT_FALSE(cap.is_on(without)) << cap.name;
    without.validate();
  }
}

// Every requirement an entry lists is one `Config::validate` enforces:
// switching the required option off underneath the entry is refused.
TEST_F(MethodSplitterTestFixtureTest,
       DroppingARequiredCapabilityFailsValidation) {
  size_t requirements = 0;
  for (const auto& cap : mt::kCapabilities) {
    for (auto required : cap.required) {
      requirements++;
      auto c = mt::regionTestConfig();
      ASSERT_TRUE(cap.is_on(c)) << cap.name;
      mt::capability(required).set(c, false);
      EXPECT_THROW(c.validate(), RedexException)
          << cap.name << " without " << required;
    }
  }
  EXPECT_GT(requirements, 0u) << "no row lists a requirement to check";
}
