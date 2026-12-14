/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <fstream>
#include <string>
#include <vector>

#include <gtest/gtest.h>
#include <json/value.h>

#include "ConfigFiles.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "InterDexReshuffleImpl.h"
#include "Pass.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"

namespace {

class ReshufflePass : public Pass {
 public:
  explicit ReshufflePass(UnorderedSet<size_t> dynamically_dead_dexes)
      : Pass("ReshufflePass"),
        m_dynamically_dead_dexes(std::move(dynamically_dead_dexes)) {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return {};
  }

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override {
    auto scope = build_class_scope(stores);
    ReshuffleConfig config;
    config.extra_linear_alloc_limit = 1 << 20;
    InterDexReshuffleImpl impl(conf, mgr, config, scope,
                               stores.at(0).get_dexen(),
                               m_dynamically_dead_dexes);
    impl.compute_plan();
    impl.apply_plan();
  }

 private:
  UnorderedSet<size_t> m_dynamically_dead_dexes;
};

class InterDexReshuffleTest : public RedexTest {
 protected:
  // Defines a class from its s-expression and builds the CFG of its methods,
  // as PassManager does before every pass.
  static DexClass* make_class(const std::string& s_expr) {
    auto* cls = assembler::class_from_string(s_expr);
    for (auto* method : cls->get_all_methods()) {
      if (method->get_code() != nullptr) {
        method->get_code()->build_cfg();
      }
    }
    return cls;
  }

  // Runs the reshuffle on `dexen` as a pass, with `dynamically_dead_dexes` as
  // InterDex's record of the dexes it reserved for the dynamically dead
  // classes, and `class_frequencies` as the content of the class frequencies
  // file.
  static void reshuffle(DexClassesVector& dexen,
                        const UnorderedSet<size_t>& dynamically_dead_dexes,
                        const std::string& class_frequencies) {
    DexStore store("classes");
    store.get_dexen() = dexen;
    DexStoresVector stores;
    stores.emplace_back(std::move(store));
    auto tmp_dir = redex::make_tmp_dir("interdex_reshuffle_test_%%%%%%%%");
    auto class_frequencies_path = tmp_dir.path + "/class_freqs.txt";
    std::ofstream(class_frequencies_path) << class_frequencies;
    Json::Value config(Json::objectValue);
    config["class_frequencies"] = class_frequencies_path;
    ConfigFiles conf(config);
    conf.parse_global_config();
    ReshufflePass pass(dynamically_dead_dexes);
    PassManager mgr({&pass}, conf);
    mgr.run_passes(stores, conf);
    dexen = stores.at(0).get_dexen();
  }

  static size_t dex_of(const DexClassesVector& dexen, const char* name) {
    const auto* type = DexType::get_type(name);
    for (size_t i = 0; i < dexen.size(); i++) {
      const auto& dex = dexen.at(i);
      if (std::any_of(dex.begin(), dex.end(), [&](const DexClass* cls) {
            return cls->get_type() == type;
          })) {
        return i;
      }
    }
    return dexen.size();
  }
};

// The layout CleanupDynamicallyDeadPass leaves in last_dexes_only mode:
// InterDex recorded dex 3 for the dynamically dead classes, and Cleanup moved
// them into dex 4, which the record does not name. The dead classes in dex 4
// extend `LBase;` and implement `LShared;` (which extends `LRoot;`), `LCold;`
// and `LStartupIntf;`, which sit alone in dex 1, so moving each of them next to
// the dead classes saves references; the dead classes also name
// `LLoadedByHot;` and `LProfiled;`, which the class frequencies show loading in
// one interaction (`LCold;` is listed with no loads). `LHot;` runs (its method
// has a hot block), extends `LBase;`, implements `LShared;` and, in its hot
// block, names `LLoadedByHot;` with const-class, which loads it without running
// any of its code; the perf-sensitive `LStartup;` implements `LStartupIntf;`.
// ART loads those supertypes, `LRoot;` included, whenever it loads `LHot;` or
// `LStartup;`, so they stay out of dex 4, as do `LHot;`, `LLoadedByHot;` and
// `LProfiled;`. Only `LCold;`, which nothing that runs needs, joins the dead
// classes.
TEST_F(InterDexReshuffleTest, hotClassesStayOutOfDexesWithPinnedDeadClasses) {
  auto* primary = make_class(R"((class (public) "LPrimary;"))");
  auto* root = make_class(R"(
    (interface (public) "LRoot;"
      (method "LRoot;.root:()V")
    )
  )");
  auto* shared = make_class(R"(
    (interface (public) "LShared;" extends "LRoot;"
      (method "LShared;.run:()V")
    )
  )");
  auto* cold = make_class(R"(
    (interface (public) "LCold;"
      (method "LCold;.idle:()V")
    )
  )");
  auto* startup_intf = make_class(R"(
    (interface (public) "LStartupIntf;"
      (method "LStartupIntf;.start:()V")
    )
  )");
  auto* base = make_class(R"(
    (class (public abstract) "LBase;")
  )");
  auto* loaded_by_hot = make_class(R"((class (public) "LLoadedByHot;"))");
  auto* profiled = make_class(R"((class (public) "LProfiled;"))");
  auto* hot = make_class(R"(
    (class (public) "LHot;" extends "LBase;" implements "LShared;"
      (method (public) "LHot;.run:()V"
        ((load-param-object v0)
         (.src_block "LHot;.run:()V" 0 (1.0 1.0))
         (const-class "LLoadedByHot;")
         (move-result-pseudo-object v1)
         (return-void)))
    )
  )");
  auto* startup = make_class(R"(
    (class (public) "LStartup;" implements "LStartupIntf;"
      (method (public) "LStartup;.start:()V"
        ((load-param-object v0)
         (.src_block "LStartup;.start:()V" 0 (0.0 0.0))
         (return-void)))
    )
  )");
  startup->set_perf_sensitive(PerfSensitiveGroup::BETAMAP_ORDERED);
  auto* reserved_dead = make_class(R"((class (public) "LReservedDead;"))");
  reserved_dead->set_dynamically_dead();

  DexClasses dead_classes;
  for (int i = 0; i < 4; i++) {
    auto name = "LDead" + std::to_string(i) + ";";
    auto* dead = make_class(
        R"(
      (class (public) ")" +
        name +
        R"(" extends "LBase;" implements ("LShared;" "LCold;" "LStartupIntf;")
        (method (public) ")" +
        name + R"(.go:()V"
          ((load-param-object v0)
           (.src_block ")" +
        name + R"(.go:()V" 0 (0.0 0.0))
           (invoke-interface (v0) "LRoot;.root:()V")
           (invoke-interface (v0) "LShared;.run:()V")
           (invoke-interface (v0) "LCold;.idle:()V")
           (invoke-interface (v0) "LStartupIntf;.start:()V")
           (const-class "LLoadedByHot;")
           (move-result-pseudo-object v1)
           (const-class "LProfiled;")
           (move-result-pseudo-object v1)
           (return-void)))
      )
    )");
    dead->set_dynamically_dead();
    dead_classes.push_back(dead);
  }

  DexClassesVector dexen{
      {primary},
      {root, shared, cold, startup_intf, base, loaded_by_hot, profiled},
      {hot, startup},
      {reserved_dead},
      dead_classes};
  reshuffle(dexen, /* dynamically_dead_dexes */ {3},
            "ColdStart AllClasses\n"
            "LProfiled;,0 1\n"
            "LCold;,0 0\n");

  EXPECT_EQ(dex_of(dexen, "LCold;"), 4);
  EXPECT_NE(dex_of(dexen, "LRoot;"), 4);
  EXPECT_NE(dex_of(dexen, "LShared;"), 4);
  EXPECT_NE(dex_of(dexen, "LBase;"), 4);
  EXPECT_NE(dex_of(dexen, "LStartupIntf;"), 4);
  EXPECT_NE(dex_of(dexen, "LHot;"), 4);
  EXPECT_NE(dex_of(dexen, "LLoadedByHot;"), 4);
  EXPECT_NE(dex_of(dexen, "LProfiled;"), 4);
  EXPECT_EQ(dex_of(dexen, "LStartup;"), 2);
  EXPECT_EQ(dex_of(dexen, "LReservedDead;"), 3);
  for (auto* dead : dead_classes) {
    EXPECT_EQ(dex_of(dexen, dead->get_type()->get_name()->c_str()), 4);
  }
}

} // namespace
