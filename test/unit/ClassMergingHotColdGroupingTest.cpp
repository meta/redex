/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <fstream>
#include <gtest/gtest.h>

#include "BaselineProfile.h"
#include "ClassMerging.h"
#include "ClassMergingPass.h"
#include "ClassMergingTestFixture.h"
#include "ConfigFiles.h"
#include "DexStore.h"
#include "HotColdGrouping.h"
#include "IRAssembler.h"
#include "IRTemplate.h"
#include "MethodProfiles.h"
#include "Model.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "TypeSystem.h"
#include "TypeUtil.h"
#include "VirtualScopes.h"

using namespace class_merging;
using namespace class_merging_test;

namespace {

class ClassMergingHotColdGroupingTest : public ClassMergingTest {
 protected:
  bool is_hot(const DexClass* cls) {
    virtual_scope::VirtualScopes vscopes(m_scope);
    UnorderedSet<const DexMethod*> hot_methods(m_hot_methods.begin(),
                                               m_hot_methods.end());
    return is_hot_mergeable(cls, vscopes, hot_methods);
  }

  // A ClassMergingPass model of four subclasses of a base class in a package,
  // as merging creates its classes there: A and B with a hot constructor.
  Json::Value pass_model_with_mergeables() {
    m_base = make_class("Lcom/redex/test/Base;", type::java_lang_Object());
    add_ctor(m_base);
    add_virtual(m_base, "run");
    make_mergeable("Lcom/redex/test/A;", true);
    make_mergeable("Lcom/redex/test/B;", true);
    make_mergeable("Lcom/redex/test/C;");
    make_mergeable("Lcom/redex/test/D;");
    Json::Value model;
    model["enabled"] = true;
    model["name"] = "HotCold";
    model["class_name_prefix"] = "HotCold";
    model["roots"].append(m_base->get_type()->str_copy());
    model["interdex_grouping"] = "disabled";
    model["include_primary_dex"] = true;
    return model;
  }

  // Builds the model for all subclasses of Base, with `m_hot_methods` hot in
  // the method profiles, and returns the sorted mergeables of each merger.
  std::vector<std::vector<std::string>> merger_groups(
      bool hot_cold_grouping, ModelStats* stats = nullptr) {
    DexStore store("classes");
    store.add_classes(m_scope);
    DexStoresVector stores{store};
    // java.lang.Object is external, as in real builds, so RefChecker only
    // accepts hierarchies rooted at it when the SDK API list has it.
    auto tmp_dir = redex::make_tmp_dir("hot_cold_grouping_test_%%%%%%%%");
    const auto api_file = tmp_dir.path + "/api.txt";
    {
      std::ofstream out(api_file);
      out << "Ljava/lang/Object; 1 Ljava/lang/Object; 1 0\n"
          << "  M Ljava/lang/Object;.<init>:()V 1\n";
    }
    Json::Value json;
    json["android_sdk_api_21_file"] = api_file;
    ConfigFiles conf(json);
    method_profiles::Stats hot_stats;
    hot_stats.appear_percent = 100.0;
    hot_stats.call_count = 100.0;
    UnorderedMap<const DexMethodRef*, method_profiles::Stats> manual_hot_stats;
    for (auto* m : m_hot_methods) {
      manual_hot_stats[m] = hot_stats;
    }
    conf.get_method_profiles() = method_profiles::MethodProfiles::initialize(
        "manual_hot", manual_hot_stats);
    RedexOptions options;
    options.min_sdk = 21;
    PassManager mgr({}, conf, options);

    ModelSpec spec;
    spec.name = "HotCold";
    spec.class_name_prefix = "HotCold";
    spec.roots.insert(m_base->get_type());
    spec.include_primary_dex = true;
    spec.hot_cold_grouping = hot_cold_grouping;

    TypeSystem type_system(m_scope);
    load_roots_subtypes_as_merging_targets(type_system, &spec);
    virtual_scope::VirtualScopes vscopes(m_scope);
    auto model =
        construct_model(type_system, vscopes, m_scope, conf, mgr, stores, spec);
    if (stats != nullptr) {
      *stats = model.get_model_stats();
    }

    std::vector<std::vector<std::string>> groups;
    model.walk_hierarchy([&](const MergerType& merger) {
      if (merger.mergeables.empty()) {
        return;
      }
      std::vector<std::string> group;
      for (const auto* type : merger.mergeables) {
        group.push_back(type->str_copy());
      }
      std::sort(group.begin(), group.end());
      groups.push_back(std::move(group));
    });
    std::sort(groups.begin(), groups.end());
    return groups;
  }

  UnorderedMap<std::string, int64_t> run_merging(
      const std::vector<Json::Value>& models) {
    auto tmp_dir = redex::make_tmp_dir("field_metrics_test_%%%%%%%%");
    const auto api_file = tmp_dir.path + "/api.txt";
    {
      std::ofstream out(api_file);
      out << "Ljava/lang/Object; 1 Ljava/lang/Object; 1 0\n"
          << "  M Ljava/lang/Object;.<init>:()V 1\n";
    }
    Json::Value json;
    json["android_sdk_api_21_file"] = api_file;
    for (const auto& model : models) {
      json["ClassMergingPass"]["models"].append(model);
    }
    for (const auto& key : m_pass_config.getMemberNames()) {
      json["ClassMergingPass"][key] = m_pass_config[key];
    }
    ConfigFiles conf(json);
    conf.parse_global_config();
    method_profiles::Stats hot_stats;
    hot_stats.appear_percent = 100.0;
    hot_stats.call_count = 100.0;
    UnorderedMap<const DexMethodRef*, method_profiles::Stats> manual_hot_stats;
    for (auto* method : m_hot_methods) {
      manual_hot_stats[method] = hot_stats;
    }
    conf.get_method_profiles() = method_profiles::MethodProfiles::initialize(
        "manual_hot", manual_hot_stats);
    RedexOptions options;
    options.min_sdk = 21;
    ClassMergingPass pass;
    PassManager mgr({&pass}, conf, options);
    DexStore store("classes");
    store.add_classes(m_scope);
    DexStoresVector stores{store};
    mgr.run_passes(stores, conf);
    m_scope = build_class_scope(stores);
    return mgr.get_pass_info().at(0).metrics;
  }

  // More ClassMergingPass options for `run_merging`.
  Json::Value m_pass_config{Json::objectValue};
};

class ClassMergingClinitEffectTest : public ClassMergingHotColdGroupingTest {
 protected:
  void SetUp() override {
    m_scope = create_empty_scope();
    auto* log = make_class("Lclinit/Log;", type::java_lang_Object());
    log->add_field(DexField::make_field("Lclinit/Log;.count:I")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC));
    m_base = make_class("Lclinit/Base;", type::java_lang_Object());
    add_ctor(m_base);
    add_virtual(m_base, "run");
    m_a = make_mergeable("Lclinit/A;");
    make_mergeable("Lclinit/B;");
    make_mergeable("Lclinit/C;");
    m_make =
        add_method(make_class("Lclinit/Maker;", type::java_lang_Object()), R"(
      (method (public static) "Lclinit/Maker;.make:()Ljava/lang/Object;"
       (
        (new-instance "Lclinit/A;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "Lclinit/A;.<init>:()V")
        (return-object v0)
       )
      )
    )");
  }

  int64_t run() {
    Json::Value model;
    model["enabled"] = true;
    model["name"] = "Clinit";
    model["class_name_prefix"] = "Clinit";
    model["roots"].append(m_base->get_type()->str_copy());
    model["interdex_grouping"] = "disabled";
    model["include_primary_dex"] = true;
    return run_merging({model}).at(" total_class_merged");
  }

  bool contains_class(const DexClass* cls) const {
    return std::find(m_scope.begin(), m_scope.end(), cls) != m_scope.end();
  }

  // The type that the new-instance in Maker.make() creates.
  const DexType* made_type() const {
    for (const auto& mie : InstructionIterable(m_make->get_code())) {
      if (mie.insn->opcode() == OPCODE_NEW_INSTANCE) {
        return mie.insn->get_type();
      }
    }
    return nullptr;
  }

  DexClass* m_a{nullptr};
  DexMethod* m_make{nullptr};
};

} // namespace

TEST_F(ClassMergingHotColdGroupingTest, DedupTransfersProfilesToSurvivor) {
  m_base = make_class("Lprofile/Base;", type::java_lang_Object());
  add_ctor(m_base);
  add_virtual(m_base, "run");
  auto* a = make_mergeable("Lprofile/A;");
  auto* b = make_mergeable("Lprofile/B;");
  auto add_value = [](DexClass* cls) {
    return add_method(cls,
                      ir(R"(
      (method (public static) "$CLS.value:()I"
        ((const v0 7) (return v0)))
    )",
                         {{"$CLS", cls->get_type()->str_copy()}}));
  };
  auto* a_value = add_value(a);
  auto* b_value = add_value(b);

  DexStore store("classes");
  store.add_classes(m_scope);
  DexStoresVector stores{store};
  auto tmp_dir = redex::make_tmp_dir("dedup_method_profiles_test_%%%%%%%%");
  const auto api_file = tmp_dir.path + "/api.txt";
  {
    std::ofstream out(api_file);
    out << "Ljava/lang/Object; 1 Ljava/lang/Object; 1 0\n"
        << "  M Ljava/lang/Object;.<init>:()V 1\n";
  }
  Json::Value json;
  json["android_sdk_api_21_file"] = api_file;
  json["update_method_profiles_stats"] = true;
  Json::Value model;
  model["name"] = "DedupProfiles";
  model["class_name_prefix"] = "DedupProfiles";
  model["roots"].append("Lprofile/Base;");
  model["include_primary_dex"] = true;
  json["ClassMergingPass"]["models"].append(model);
  ConfigFiles conf(json);
  conf.parse_global_config();
  conf.set_outdir(tmp_dir.path);
  method_profiles::Stats hot_stats{100.0, 10.0, 0.0, 21};
  conf.get_method_profiles() = method_profiles::MethodProfiles::initialize(
      "manual_hot", {{b_value, hot_stats}});
  RedexOptions options;
  options.min_sdk = 21;
  ClassMergingPass pass;
  PassManager mgr({&pass}, conf, options);
  mgr.run_passes(stores, conf);
  EXPECT_TRUE(a_value->is_def());
  EXPECT_EQ(DexMethod::get_method("Lprofile/B;.value:()I"), nullptr);
  auto profile =
      conf.get_method_profiles().get_method_stat("manual_hot", a_value);
  ASSERT_TRUE(profile.has_value());
  EXPECT_EQ(*profile, hot_stats);
  auto baseline = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), {{"default", {}}}, conf.get_method_profiles());
  EXPECT_TRUE(baseline_profiles::is_compiled(baseline, a_value));
}

TEST_F(ClassMergingHotColdGroupingTest, NoHotMethodIsCold) {
  auto* a = make_mergeable("LA;");
  EXPECT_FALSE(is_hot(a));
}

TEST_F(ClassMergingHotColdGroupingTest, HotCtorIsHot) {
  auto* a = make_mergeable("LA;", /* hot_ctor */ true);
  EXPECT_TRUE(is_hot(a));
}

TEST_F(ClassMergingHotColdGroupingTest, HotOverrideIsHot) {
  auto* a = make_mergeable("LA;", /* hot_ctor */ false, /* hot_run */ true);
  EXPECT_TRUE(is_hot(a));
}

// A virtual method only A declares is effectively final: merging relocates it
// instead of folding it into a dispatch, so its hotness does not count.
TEST_F(ClassMergingHotColdGroupingTest, HotEffectivelyFinalMethodIsIgnored) {
  auto* a = make_mergeable("LA;");
  m_hot_methods.push_back(add_virtual(a, "helper"));
  EXPECT_FALSE(is_hot(a));
}

TEST_F(ClassMergingHotColdGroupingTest, DisabledKeepsOneGroup) {
  make_mergeable("LA;", false, true);
  make_mergeable("LB;", false, true);
  make_mergeable("LC;");
  make_mergeable("LD;");

  ModelStats stats;
  EXPECT_EQ(
      merger_groups(false, &stats),
      (std::vector<std::vector<std::string>>{{"LA;", "LB;", "LC;", "LD;"}}));
  EXPECT_EQ(stats.m_hot_mergeables + stats.m_cold_mergeables, 0u);
}

TEST_F(ClassMergingHotColdGroupingTest, EnabledSplitsHotAndCold) {
  make_mergeable("LA;", false, true);
  make_mergeable("LB;", true);
  make_mergeable("LC;");
  make_mergeable("LD;");

  ModelStats stats;
  EXPECT_EQ(
      merger_groups(true, &stats),
      (std::vector<std::vector<std::string>>{{"LA;", "LB;"}, {"LC;", "LD;"}}));
  EXPECT_EQ(stats.m_hot_mergeables, 2u);
  EXPECT_EQ(stats.m_cold_mergeables, 2u);
  EXPECT_EQ(stats.m_hot_cold_split_groups, 1u);
  EXPECT_EQ(stats.m_hot_cold_dropped, 0u);
}

// ClassMergingPass's `hot_cold_grouping` is the default for models that do not
// set their own.
TEST_F(ClassMergingHotColdGroupingTest, PassOptionIsTheModelDefault) {
  auto model = pass_model_with_mergeables();
  m_pass_config["hot_cold_grouping"] = true;

  auto metrics = run_merging({model});

  EXPECT_EQ(metrics.at("HotCold_hot_mergeables"), 2);
  EXPECT_EQ(metrics.at("HotCold_cold_mergeables"), 2);
  EXPECT_EQ(metrics.at("HotCold_hot_cold_split_groups"), 1);
}

TEST_F(ClassMergingHotColdGroupingTest, ModelOptionOverridesThePassOption) {
  auto model = pass_model_with_mergeables();
  model["hot_cold_grouping"] = false;
  m_pass_config["hot_cold_grouping"] = true;

  auto metrics = run_merging({model});

  EXPECT_EQ(metrics.count("HotCold_hot_mergeables"), 0u);
  EXPECT_EQ(metrics.at("HotCold_class_merged"), 4);
}

TEST_F(ClassMergingHotColdGroupingTest, UndersizedPartStaysUnmerged) {
  make_mergeable("LA;", false, true);
  make_mergeable("LB;");
  make_mergeable("LC;");
  make_mergeable("LD;");

  ModelStats stats;
  EXPECT_EQ(merger_groups(true, &stats),
            (std::vector<std::vector<std::string>>{{"LB;", "LC;", "LD;"}}));
  EXPECT_EQ(stats.m_hot_cold_dropped, 1u);
  EXPECT_EQ(stats.m_dropped, 1u);
}

TEST_F(ClassMergingHotColdGroupingTest, AllHotIsNotSplit) {
  make_mergeable("LA;", false, true);
  make_mergeable("LB;", false, true);
  make_mergeable("LC;", true);

  ModelStats stats;
  EXPECT_EQ(merger_groups(true, &stats),
            (std::vector<std::vector<std::string>>{{"LA;", "LB;", "LC;"}}));
  EXPECT_EQ(stats.m_hot_cold_split_groups, 0u);
}

// class A extends Base { static { Log.count = 1; } }
//
// After Maker.make(), Log.count is always 1: `new A()` initializes A. If A
// were merged, make() would create an instance of the class A merges into
// instead, and nothing would run the static initializer of A any more. So A
// must not merge.
TEST_F(ClassMergingClinitEffectTest, InitializerWithOutsideEffectStays) {
  add_method(m_a, R"(
    (method (static constructor) "Lclinit/A;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "Lclinit/Log;.count:I")
      (return-void)
     )
    )
  )");

  EXPECT_EQ(run(), 2);
  EXPECT_TRUE(contains_class(m_a));
  EXPECT_EQ(m_a->get_super_class(), m_base->get_type());
  EXPECT_EQ(made_type(), m_a->get_type());
}

// class A extends Base {
//   static int seen;
//   static { seen = Log.count; }
// }
//
// A's static initializer has no effect outside its class: Log has no static
// initializer, so reading Log.count runs no other code. Exercises L02: the
// static initializer of A need not run once A is merged, so A merges.
TEST_F(ClassMergingClinitEffectTest, InitializerWithoutOutsideEffectMerges) {
  m_a->add_field(DexField::make_field("Lclinit/A;.seen:I")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  add_method(m_a, R"(
    (method (static constructor) "Lclinit/A;.<clinit>:()V"
     (
      (sget "Lclinit/Log;.count:I")
      (move-result-pseudo v0)
      (sput v0 "Lclinit/A;.seen:I")
      (return-void)
     )
    )
  )");

  EXPECT_EQ(run(), 3);
  EXPECT_NE(made_type(), m_a->get_type());
}

// class Base { static { Log.count = 1; } }
// class A extends Base {}
//
// The static initializer with an effect outside its class is Base's, not A's.
// The class that A, B and C merge into extends Base, so creating it still
// initializes Base, and A merges.
TEST_F(ClassMergingClinitEffectTest,
       SuperclassInitializerWithOutsideEffectMerges) {
  add_method(m_base, R"(
    (method (static constructor) "Lclinit/Base;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "Lclinit/Log;.count:I")
      (return-void)
     )
    )
  )");

  EXPECT_EQ(run(), 3);
  EXPECT_NE(made_type(), m_a->get_type());
}
