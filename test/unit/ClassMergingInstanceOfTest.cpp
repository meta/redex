/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <fstream>
#include <gtest/gtest.h>

#include "ClassMergingPass.h"
#include "ClassMergingTestFixture.h"
#include "ConfigFiles.h"
#include "DexStore.h"
#include "IRInstruction.h"
#include "ModelMethodMerger.h"
#include "PassManager.h"
#include "RedexTestUtils.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "SourceBlocks.h"

using namespace class_merging;
using namespace class_merging_test;

namespace {

// With type tags, class merging rewrites `instance-of A` on a mergeable A to
// a call of the merged class's `$instanceof(Object, int)` stub, which also
// compares the type tag.
class ClassMergingInstanceOfTest : public ClassMergingTest {
 protected:
  void SetUp() override {
    m_scope = create_empty_scope();
    m_base = make_class("Lcom/redex/test/Base;", type::java_lang_Object());
    add_ctor(m_base);
    add_virtual(m_base, "run");
    m_use = make_class("Lcom/redex/test/Use;", type::java_lang_Object());
  }

  // The flavors' ClassMergingTest has no `run_merging` (D130361967 is not
  // promoted): run ClassMergingPass on `m_scope` with `models`, as the other
  // class merging tests here do.
  UnorderedMap<std::string, int64_t> run_merging(
      const std::vector<Json::Value>& models) {
    auto tmp_dir = redex::make_tmp_dir("class_merging_test_%%%%%%%%");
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
    RedexOptions options;
    options.min_sdk = 21;
    class_merging::ClassMergingPass pass;
    PassManager mgr({&pass}, conf, options);
    DexStore store("classes");
    store.add_classes(m_scope);
    DexStoresVector stores{store};
    mgr.run_passes(stores, conf);
    m_scope = build_class_scope(stores);
    return mgr.get_pass_info().at(0).metrics;
  }

  static Json::Value model(const DexClass* root, const char* prefix) {
    Json::Value model;
    model["enabled"] = true;
    model["name"] = prefix;
    model["class_name_prefix"] = prefix;
    model["roots"].append(root->get_type()->str_copy());
    model["interdex_grouping"] = "disabled";
    model["include_primary_dex"] = true;
    model["type_tag_config"] = "generate";
    return model;
  }

  // Adds `static boolean is<n>(Object)` to Use, which tests whether its
  // argument is an instance of `cls`.
  DexMethod* add_instance_of_site(const DexClass* cls) {
    auto name = m_use->get_type()->str_copy() + ".is" +
                std::to_string(m_num_sites++) + ":(Ljava/lang/Object;)Z";
    return add_method(
        m_use, ir(R"(
      (method (public static) "$METHOD"
       (
        (load-param-object v0)
        (instance-of v0 "$CLS")
        (move-result-pseudo v1)
        (return v1)
       )
      )
    )",
                  {{"$METHOD", name}, {"$CLS", cls->get_type()->str_copy()}}));
  }

  // Puts a source block at the entry of every method in scope, as in a
  // profiled app.
  void add_entry_source_blocks() {
    for (auto* cls : m_scope) {
      for (auto* method : cls->get_all_methods()) {
        auto& cfg = method->get_code()->cfg();
        auto* entry = cfg.entry_block();
        entry->insert_before(entry->get_first_non_param_loading_insn(),
                             std::make_unique<SourceBlock>(
                                 DexString::make_string(show(method)), 0,
                                 std::vector<SourceBlock::Val>{{1, 1}}));
      }
    }
  }

  // The `$instanceof` stubs in scope.
  std::vector<DexMethod*> instance_of_stubs() const {
    std::vector<DexMethod*> stubs;
    for (auto* cls : m_scope) {
      for (auto* method : cls->get_dmethods()) {
        if (method->get_name()->str() == INSTANCE_OF_STUB_NAME) {
          stubs.push_back(method);
        }
      }
    }
    return stubs;
  }

  // The methods that `method` invokes.
  static std::vector<DexMethodRef*> callees(DexMethod* method) {
    auto* code = method->get_code();
    if (!code->cfg_built()) {
      code->build_cfg();
    }
    std::vector<DexMethodRef*> callees;
    for (const auto& mie : cfg::InstructionIterable(code->cfg())) {
      if (opcode::is_an_invoke(mie.insn->opcode())) {
        callees.push_back(mie.insn->get_method());
      }
    }
    return callees;
  }

  DexClass* m_use{nullptr};
  size_t m_num_sites{0};
};

// A merger whose mergeables no `instance-of` names gets no `$instanceof`
// stub: nothing would call it, and a profiled app would get a method whose
// blocks have no source blocks.
TEST_F(ClassMergingInstanceOfTest, NoInstanceOfSiteCreatesNoStub) {
  auto* a = make_mergeable("Lcom/redex/test/A;");
  auto* b = make_mergeable("Lcom/redex/test/B;");
  add_entry_source_blocks();

  run_merging({model(m_base, "Shape")});

  ASSERT_EQ(std::find(m_scope.begin(), m_scope.end(), a), m_scope.end());
  ASSERT_EQ(std::find(m_scope.begin(), m_scope.end(), b), m_scope.end());
  EXPECT_TRUE(instance_of_stubs().empty());
  for (auto* cls : m_scope) {
    for (auto* method : cls->get_all_methods()) {
      auto* code = method->get_code();
      if (!code->cfg_built()) {
        code->build_cfg();
      }
      for (auto* block : code->cfg().blocks()) {
        EXPECT_NE(source_blocks::get_first_source_block(block), nullptr)
            << show(method) << " B" << block->id();
      }
    }
  }
}

// Each merger gets a stub exactly when some `instance-of` of one of its
// mergeables is rewritten, and the rewritten site calls it.
TEST_F(ClassMergingInstanceOfTest, OnlyMergersWithInstanceOfSitesGetStubs) {
  auto* other_base =
      make_class("Lcom/redex/test/OtherBase;", type::java_lang_Object());
  add_ctor(other_base);
  auto* a = make_mergeable("Lcom/redex/test/A;");
  make_mergeable("Lcom/redex/test/B;");
  for (const auto* name : {"Lcom/redex/test/C;", "Lcom/redex/test/D;"}) {
    auto* cls = make_class(name, other_base->get_type());
    add_ctor(cls);
  }
  auto* site = add_instance_of_site(a);

  run_merging({model(m_base, "Shape"), model(other_base, "Other")});

  auto stubs = instance_of_stubs();
  ASSERT_EQ(stubs.size(), 1);
  auto* stub = stubs.front();
  EXPECT_EQ(type_class(stub->get_class())->get_super_class(),
            m_base->get_type());
  EXPECT_EQ(callees(site), std::vector<DexMethodRef*>{stub});
}

} // namespace
