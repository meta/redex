/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <fstream>
#include <gtest/gtest.h>

#include "ClassMergingPass.h"
#include "ClassMergingTestFixture.h"
#include "ConfigFiles.h"
#include "DexStore.h"
#include "MethodProfiles.h"
#include "PassManager.h"
#include "RedexTestUtils.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "TypeUtil.h"

using namespace class_merging;
using namespace class_merging_test;

namespace {

class ClassMergingFieldMetricsTest : public ClassMergingTest {
 protected:
  void SetUp() override {
    m_scope = create_empty_scope();
    m_base = make_class("Lcom/redex/test/Base;", type::java_lang_Object());
    add_ctor(m_base);
    add_virtual(m_base, "run");
  }

  Json::Value field_metrics_model(DexClass* root = nullptr) {
    if (root == nullptr) {
      root = m_base;
    }
    Json::Value model;
    model["enabled"] = true;
    model["name"] = root->get_type()->str_copy();
    model["class_name_prefix"] = "FieldMetrics";
    model["roots"].append(root->get_type()->str_copy());
    model["interdex_grouping"] = "disabled";
    model["include_primary_dex"] = true;
    model["merge_types_with_static_fields"] = true;
    return model;
  }

  void add_field(DexClass* cls,
                 const char* name,
                 DexType* field_type,
                 DexAccessFlags access) {
    cls->add_field(DexField::make_field(cls->get_type(),
                                        DexString::make_string(name),
                                        field_type)
                       ->make_concrete(access));
  }

  void add_metric_fields(DexClass* cls, DexAccessFlags mixed_access) {
    add_field(cls, "wide", type::_long(), ACC_PUBLIC | ACC_VOLATILE);
    add_field(cls, "mixed", type::_double(), ACC_PUBLIC | mixed_access);
    add_field(cls, "immutable", type::_float(), ACC_PUBLIC | ACC_FINAL);
    add_field(cls, "mutable", type::_int(), ACC_PUBLIC);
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

  void expect_field_metrics(const UnorderedMap<std::string, int64_t>& metrics,
                            int64_t volatile_fields,
                            int64_t final_fields) {
    ASSERT_EQ(metrics.count("num_merged_volatile_fields"), 1u);
    ASSERT_EQ(metrics.count("num_merged_final_fields"), 1u);
    EXPECT_EQ(metrics.at("num_merged_volatile_fields"), volatile_fields);
    EXPECT_EQ(metrics.at("num_merged_final_fields"), final_fields);
  }
};

// Field-type helpers for the recovery-cast test below. Merging erases the
// type of each merged reference field, so reading it back needs a check-cast.
class ClassMergingFieldTypesTest : public ClassMergingFieldMetricsTest {
 protected:
  DexType* make_payload(const char* name = "Lcom/redex/test/Payload;") {
    return make_class(name, type::java_lang_Object())->get_type();
  }

  void add_capture(DexClass* cls, DexType* type) {
    add_field(cls, "capture", type, ACC_PUBLIC);
    add_method(cls, ir(R"(
      (method (public) "$CLS.get:()$TYPE"
        ((load-param-object v0)
         (iget-object v0 "$CLS.capture:$TYPE")
         (move-result-pseudo-object v1)
         (return-object v1)))
    )",
                       {{"$CLS", cls->get_type()->str_copy()},
                        {"$TYPE", type->str_copy()}}));
  }

  // Calls `visit(cfg, it)` for each check-cast to `type` in the scope, where
  // `it` points at the check-cast in `cfg`.
  template <typename Visitor>
  void for_each_cast_to(const DexType* type, const Visitor& visit) {
    for (auto* cls : m_scope) {
      for (auto* method : cls->get_all_methods()) {
        auto* code = method->get_code();
        if (code == nullptr) {
          continue;
        }
        if (!code->cfg_built()) {
          code->build_cfg();
        }
        auto& cfg = code->cfg();
        auto ii = cfg::InstructionIterable(cfg);
        for (auto it = ii.begin(); it != ii.end(); ++it) {
          if (it->insn->opcode() == OPCODE_CHECK_CAST &&
              it->insn->get_type() == type) {
            visit(cfg, it);
          }
        }
      }
    }
  }
};

} // namespace

TEST_F(ClassMergingFieldMetricsTest, FieldMetricsCountSourcesNotSlots) {
  add_metric_fields(make_mergeable("LA;"), ACC_VOLATILE);
  add_metric_fields(make_mergeable("LB;"), ACC_FINAL);

  auto metrics = run_merging({field_metrics_model()});
  EXPECT_EQ(metrics.at(" total_class_merged"), 2);
  expect_field_metrics(metrics, 3, 3);
}

TEST_F(ClassMergingFieldMetricsTest,
       FieldMetricsIgnoreUnmergedAndStaticFields) {
  auto* a = make_mergeable("LA;");
  auto* b = make_mergeable("LB;");
  add_metric_fields(a, ACC_VOLATILE);
  add_metric_fields(b, ACC_FINAL);
  add_field(a, "static_volatile", type::_long(),
            ACC_PUBLIC | ACC_STATIC | ACC_VOLATILE);
  add_field(b, "static_final", type::_long(),
            ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  add_metric_fields(make_mergeable("LC;", true), ACC_VOLATILE);
  add_field(m_base, "inherited", type::_long(), ACC_PUBLIC | ACC_VOLATILE);
  auto model = field_metrics_model();
  model["hot_cold_grouping"] = true;

  auto metrics = run_merging({model});
  EXPECT_EQ(metrics.at(" total_class_merged"), 2);
  expect_field_metrics(metrics, 3, 3);
}

TEST_F(ClassMergingFieldMetricsTest, FieldMetricsIgnoreRejectedMergers) {
  add_metric_fields(make_mergeable("LA;"), ACC_VOLATILE);
  add_metric_fields(make_mergeable("LB;"), ACC_FINAL);
  auto model = field_metrics_model();
  model["type_tag_config"] = "none";

  auto metrics = run_merging({model});
  EXPECT_EQ(metrics.at(" total_class_merged"), 0);
  expect_field_metrics(metrics, 0, 0);
}

TEST_F(ClassMergingFieldMetricsTest, FieldMetricsIgnoreGeneratedTypeTags) {
  make_mergeable("LA;");
  make_mergeable("LB;");

  auto metrics = run_merging({field_metrics_model()});
  EXPECT_EQ(metrics.at(" total_class_merged"), 2);
  expect_field_metrics(metrics, 0, 0);
}

TEST_F(ClassMergingFieldMetricsTest, FieldMetricsSumModelsOnce) {
  add_metric_fields(make_mergeable("LA;"), ACC_VOLATILE);
  add_metric_fields(make_mergeable("LB;"), ACC_FINAL);
  auto* second_base =
      make_class("Lcom/redex/test/SecondBase;", type::java_lang_Object());
  add_ctor(second_base);
  add_virtual(second_base, "run");
  for (const auto* name : {"LSecondA;", "LSecondB;"}) {
    auto* cls = make_class(name, second_base->get_type());
    add_ctor(cls);
    add_virtual(cls, "run");
    add_metric_fields(cls, ACC_FINAL);
  }

  auto metrics =
      run_merging({field_metrics_model(), field_metrics_model(second_base)});
  EXPECT_EQ(metrics.at(" total_class_merged"), 4);
  expect_field_metrics(metrics, 5, 7);
}

TEST_F(ClassMergingFieldMetricsTest, FieldMetricsEmitZeroWithoutModels) {
  auto metrics = run_merging({});
  expect_field_metrics(metrics, 0, 0);
}

// With the `chain` style, one entry holds consecutive source blocks, and the
// last of them governs the code after it. The check-cast that recovers an
// erased field's type gets a copy of that last block.
TEST_F(ClassMergingFieldTypesTest, RecoveryCastCopiesLastSourceBlockOfChain) {
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  auto* payload = make_payload();
  auto* a = make_mergeable("Lcom/redex/test/A;");
  add_field(a, "capture", payload, ACC_PUBLIC);
  add_method(a, ir(R"(
      (method (public) "Lcom/redex/test/A;.get:()$TYPE"
        ((load-param-object v0)
         (.src_block "Lcom/redex/test/A;.get:()$TYPE" 0 (11.0 1.0))
         (.src_block "Lcom/redex/test/A;.get:()$TYPE" 1 (3.0 1.0))
         (iget-object v0 "Lcom/redex/test/A;.capture:$TYPE")
         (move-result-pseudo-object v1)
         (return-object v1)))
    )",
                   {{"$TYPE", payload->str_copy()}}));
  add_capture(make_mergeable("Lcom/redex/test/B;"), payload);

  run_merging({field_metrics_model()});

  size_t casts = 0;
  for_each_cast_to(payload, [&](const auto& cfg, const auto& it) {
    auto* sb =
        source_blocks::get_last_source_block_before(it.block(), it.unwrap());
    if (sb == nullptr) {
      return;
    }
    ++casts;
    EXPECT_EQ(sb->id, SourceBlock::kSyntheticId) << show(cfg);
    EXPECT_EQ(sb->get_val(0), 3.0f) << show(cfg);
  });
  EXPECT_EQ(casts, 1u);
}
