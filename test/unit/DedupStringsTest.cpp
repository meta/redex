/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DedupStrings.h"

#include <gtest/gtest.h>

#include "CppUtil.h"
#include "Creators.h"
#include "DeterministicContainers.h"
#include "IRAssembler.h"
#include "MethodProfiles.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"

namespace {

constexpr const char* kStringA =
    "a string long enough to be worth loading from another dex";
constexpr const char* kStringB =
    "another string long enough to be worth loading from another dex";

class DedupStringsTest : public RedexTest {
 protected:
  void SetUp() override {
    m_stores.emplace_back("classes");
    auto& dexen = m_stores[0].get_dexen();
    // Dex 0 is the primary dex, which DedupStrings never touches.
    dexen.emplace_back();
    dexen.emplace_back();
    dexen.emplace_back();
  }

  DexMethod* add_method(size_t dexnr,
                        const std::string& cls_name,
                        const std::string& body,
                        bool perf_sensitive = false) {
    auto* type = DexType::make_type(cls_name);
    ClassCreator creator(type);
    creator.set_super(type::java_lang_Object());
    auto* cls = creator.create();
    if (perf_sensitive) {
      cls->set_perf_sensitive(PerfSensitiveGroup::BETAMAP_ORDERED);
    }
    auto* method =
        DexMethod::make_method(cls_name + ".load:(I)Ljava/lang/String;")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string(body));
    method->set_deobfuscated_name(show(method));
    cls->add_method(method);
    method->get_code()->build_cfg();
    m_stores[0].get_dexen().at(dexnr).push_back(cls);
    return method;
  }

  void add_static_string_field(size_t dexnr,
                               const std::string& cls_name,
                               const char* str) {
    auto* type = DexType::make_type(cls_name);
    ClassCreator creator(type);
    creator.set_super(type::java_lang_Object());
    auto* cls = creator.create();
    auto* field = DexField::make_field(cls_name + ".S:Ljava/lang/String;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                                      std::make_unique<DexEncodedValueString>(
                                          DexString::make_string(str)));
    cls->add_field(field);
    m_stores[0].get_dexen().at(dexnr).push_back(cls);
  }

  DedupStrings::Stats run_dedup_strings(size_t max_factory_methods = 10) {
    method_profiles::MethodProfiles method_profiles;
    baseline_profiles::BaselineProfile baseline_profile;
    DedupStrings ds(max_factory_methods,
                    /* method_profiles_appear_percent_threshold */ 1,
                    DedupStringsPerfMode::EXCLUDE_HOT_METHODS_OR_CLASSES,
                    m_host_class_name_prefix, method_profiles,
                    baseline_profile);
    ds.run(m_stores);
    return ds.get_stats();
  }

  DexStoresVector m_stores;
  // DedupStrings keeps a reference to it.
  const std::string m_host_class_name_prefix = "Lcom/redex/Strings$";
};

// A method that runs each site behind its own branch, with a source block in
// every block.
std::string load_string_body(const std::string& src,
                             const std::vector<std::string>& sites) {
  std::string body =
      "((load-param v1) (.src_block \"" + src + "\" 0 (1 1)) (const v0 0)";
  for (size_t i = 0; i < sites.size(); ++i) {
    const auto label = ":skip" + std::to_string(i);
    body += "(if-eqz v1 " + label + ")" + sites[i] + "(" + label +
            ") (.src_block \"" + src + "\" " + std::to_string(100 + i) +
            " (1 1))";
  }
  return body + "(return-object v0))";
}

std::string site(const std::string& src,
                 uint32_t id,
                 const char* str,
                 float val,
                 float appear100 = 1) {
  return "(.src_block \"" + src + "\" " + std::to_string(id) + " (" +
         std::to_string(val) + " " + std::to_string(appear100) +
         ")) (const-string \"" + str + "\") (move-result-pseudo-object v0)";
}

// A load without a source block of its own.
std::string unprofiled_site(const char* str) {
  return std::string("(const-string \"") + str +
         "\") (move-result-pseudo-object v0)";
}

// The lookup method that `user`'s rewritten loads call.
DexMethod* find_lookup_method(DexMethod* user) {
  for (const auto& mie : InstructionIterable(user->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      return mie.insn->get_method()->as_def();
    }
  }
  return nullptr;
}

const DexString* loaded_string(const cfg::Block* block) {
  for (const auto& mie : InstructionIterable(block)) {
    if (mie.insn->opcode() == OPCODE_CONST_STRING) {
      return mie.insn->get_string();
    }
  }
  return nullptr;
}

// The string lookup method DedupStrings creates serves the loads it replaces,
// so each of its blocks carries the summed counts of the loads that reach it:
// a case block those of its own string, the dispatch and return blocks those
// of all of them.
TEST_F(DedupStringsTest, LookupMethodBlocksSumTheReplacedLoads) {
  const std::string host_src = "LHost;.load:(I)Ljava/lang/String;";
  const std::string user_src = "LUser;.load:(I)Ljava/lang/String;";
  // The host dex loads each string more often, so it keeps its loads and hosts
  // the lookup method; the other dex's loads are replaced.
  add_method(1, "LHost;",
             load_string_body(host_src, {site(host_src, 1, kStringA, 7),
                                         site(host_src, 2, kStringB, 7),
                                         site(host_src, 3, kStringB, 7),
                                         site(host_src, 4, kStringB, 7)}));
  // Counts add up; appearances, which are shares of traces, take the max.
  auto* user = add_method(
      2, "LUser;",
      load_string_body(user_src, {site(user_src, 1, kStringB, 2, 30),
                                  site(user_src, 2, kStringB, 4, 80),
                                  site(user_src, 3, kStringA, 5, 50)}));

  run_dedup_strings();

  auto* lookup = find_lookup_method(user);
  ASSERT_NE(lookup, nullptr);
  auto& cfg = lookup->get_code()->cfg();

  // The host's own loads stay in place, so they add nothing.
  const auto* string_a = DexString::make_string(kStringA);
  const auto* string_b = DexString::make_string(kStringB);
  const UnorderedMap<const DexString*, SourceBlock::Val> expected_case_vals = {
      {string_a, SourceBlock::Val(5, 50)},
      {string_b, SourceBlock::Val(2 + 4, 80)}};
  const SourceBlock::Val expected_total(5 + 2 + 4, 80);

  size_t case_blocks = 0;
  for (auto* block : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << " of " << show(lookup)
                           << " has no source block:\n"
                           << show(cfg);
    EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
    EXPECT_EQ(sb->src, lookup->get_deobfuscated_name_or_null());
    ASSERT_EQ(sb->vals_size, 1u);
    const auto* str = loaded_string(block);
    const auto expected =
        str == nullptr ? expected_total : expected_case_vals.at(str);
    if (str != nullptr) {
      ++case_blocks;
    }
    EXPECT_EQ(sb->get_at(0), expected) << "B" << block->id() << ":\n"
                                       << show(cfg);
  }
  EXPECT_EQ(case_blocks, 2u);
}

// With `disable_violation_fixes`, the lookup method gets no source blocks, as
// before, even when the loads it replaces have them.
TEST_F(DedupStringsTest, LookupMethodHasNoSourceBlocksWithoutFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  const std::string host_src = "LHost;.load:(I)Ljava/lang/String;";
  const std::string user_src = "LUser;.load:(I)Ljava/lang/String;";
  add_method(1, "LHost;",
             load_string_body(host_src, {site(host_src, 1, kStringA, 0),
                                         site(host_src, 2, kStringB, 0),
                                         site(host_src, 3, kStringB, 0),
                                         site(host_src, 4, kStringB, 0)}));
  auto* user =
      add_method(2, "LUser;",
                 load_string_body(user_src, {site(user_src, 1, kStringB, 2),
                                             site(user_src, 2, kStringB, 4),
                                             site(user_src, 3, kStringA, 5)}));

  run_dedup_strings();

  auto* lookup = find_lookup_method(user);
  ASSERT_NE(lookup, nullptr);
  auto& cfg = lookup->get_code()->cfg();
  for (auto* block : cfg.blocks()) {
    EXPECT_EQ(source_blocks::get_first_source_block(block), nullptr);
  }
}

// A string whose replaced loads all lack a source block gets a case block whose
// count is unknown, not 0; the shared blocks count only the profiled loads.
TEST_F(DedupStringsTest, LookupMethodCaseOfUnprofiledLoadsIsUnknown) {
  const std::string host_src = "LHost;.load:(I)Ljava/lang/String;";
  const std::string user_src = "LUser;.load:(I)Ljava/lang/String;";
  add_method(1, "LHost;",
             load_string_body(host_src, {site(host_src, 1, kStringA, 0),
                                         site(host_src, 2, kStringB, 0),
                                         site(host_src, 3, kStringB, 0),
                                         site(host_src, 4, kStringB, 0)}));
  auto* user =
      add_method(2, "LUser;",
                 load_string_body(user_src, {site(user_src, 1, kStringB, 2),
                                             site(user_src, 2, kStringB, 4),
                                             unprofiled_site(kStringA)}));

  run_dedup_strings();

  auto* lookup = find_lookup_method(user);
  ASSERT_NE(lookup, nullptr);
  auto& cfg = lookup->get_code()->cfg();
  const auto* string_a = DexString::make_string(kStringA);
  for (auto* block : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << show(cfg);
    ASSERT_EQ(sb->vals_size, 1u);
    const auto* str = loaded_string(block);
    if (str == string_a) {
      EXPECT_FALSE(sb->get_val(0).has_value()) << show(cfg);
    } else {
      EXPECT_EQ(sb->get_at(0), SourceBlock::Val(2 + 4, 1)) << show(cfg);
    }
  }
}

// Without any profiled replaced load, the lookup method gets no source blocks,
// like the rest of an unprofiled app.
TEST_F(DedupStringsTest, LookupMethodWithoutProfiledLoadsHasNoSourceBlocks) {
  const auto unprofiled = [](const char* str) {
    return std::string("(const-string \"") + str +
           "\") (move-result-pseudo-object v0)";
  };
  const auto body = [&](const std::vector<const char*>& strs) {
    std::string b = "((load-param v1) (const v0 0)";
    for (size_t i = 0; i < strs.size(); ++i) {
      b += "(if-eqz v1 :skip" + std::to_string(i) + ")" + unprofiled(strs[i]) +
           "(:skip" + std::to_string(i) + ")";
    }
    return b + "(return-object v0))";
  };
  add_method(1, "LHost;", body({kStringA, kStringB, kStringB, kStringB}));
  auto* user = add_method(2, "LUser;", body({kStringB, kStringB, kStringA}));

  run_dedup_strings();

  auto* lookup = find_lookup_method(user);
  ASSERT_NE(lookup, nullptr);
  auto& cfg = lookup->get_code()->cfg();
  for (auto* block : cfg.blocks()) {
    EXPECT_EQ(source_blocks::get_first_source_block(block), nullptr);
  }
}

std::string single_load_body(const char* str) {
  return std::string("((load-param v1) (const-string \"") + str +
         "\") (move-result-pseudo-object v0) (return-object v0))";
}

bool has_const_string(DexMethod* method, const char* str) {
  const auto* target = DexString::make_string(str);
  for (const auto& mie : InstructionIterable(method->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_CONST_STRING &&
        mie.insn->get_string() == target) {
      return true;
    }
  }
  return false;
}

TEST_F(DedupStringsTest,
       DeduplicatesSingleDexLoadWhenPresentInPerfSensitiveDex) {
  auto* hot = add_method(1, "LHot;", single_load_body(kStringA),
                         /* perf_sensitive */ true);
  auto* cold = add_method(2, "LCold;", single_load_body(kStringA));

  const auto stats = run_dedup_strings();

  EXPECT_EQ(stats.duplicate_strings, 1u);
  EXPECT_EQ(stats.factory_methods, 1u);
  EXPECT_TRUE(has_const_string(hot, kStringA));
  EXPECT_FALSE(has_const_string(cold, kStringA));
  auto* lookup = find_lookup_method(cold);
  ASSERT_NE(lookup, nullptr);
  EXPECT_EQ(show(lookup), "Lcom/redex/Strings$1;.lookup:(I)Ljava/lang/String;");
}

TEST_F(DedupStringsTest, DeduplicatesSingleDexLoadWhenPresentInPrimaryDex) {
  auto* primary = add_method(0, "LPrimary;", single_load_body(kStringA));
  auto* secondary = add_method(2, "LSecondary;", single_load_body(kStringA));

  const auto stats = run_dedup_strings();

  EXPECT_EQ(stats.duplicate_strings, 1u);
  EXPECT_EQ(stats.factory_methods, 1u);
  EXPECT_TRUE(has_const_string(primary, kStringA));
  EXPECT_FALSE(has_const_string(secondary, kStringA));
  auto* lookup = find_lookup_method(secondary);
  ASSERT_NE(lookup, nullptr);
  EXPECT_EQ(show(lookup), "Lcom/redex/Strings$0;.lookup:(I)Ljava/lang/String;");
}

TEST_F(DedupStringsTest,
       DeduplicatesSingleDexLoadWhenPresentAsStaticValueInOtherDex) {
  add_static_string_field(1, "LHolder;", kStringA);
  auto* user = add_method(2, "LUser;", single_load_body(kStringA));

  const auto stats = run_dedup_strings();

  EXPECT_EQ(stats.duplicate_strings, 1u);
  EXPECT_EQ(stats.factory_methods, 1u);
  EXPECT_FALSE(has_const_string(user, kStringA));
  auto* lookup = find_lookup_method(user);
  ASSERT_NE(lookup, nullptr);
  EXPECT_EQ(show(lookup), "Lcom/redex/Strings$1;.lookup:(I)Ljava/lang/String;");
}

TEST_F(DedupStringsTest,
       DoesNotMoveSingleDexLoadToDexWithoutStringWhenMaxFactoryMethodsReached) {
  // Dex 0 holds kStringA and takes the sole factory slot when kStringA (which
  // sorts before kStringB) is deduplicated from dex 1 and dex 2.
  add_method(0, "LPrimaryA;", single_load_body(kStringA));
  add_method(1, "LUserA1;", single_load_body(kStringA));
  auto* user_a2 = add_method(2, "LUserA2;", single_load_body(kStringA));

  // kStringB exists in dex 1 (perf-sensitive) and dex 2 (non-perf-sensitive),
  // but not in dex 0. With max_factory_methods == 1, dex 1 cannot become a
  // host and dex 0 must not host kStringB at a net loss.
  add_method(1, "LHotB;", single_load_body(kStringB),
             /* perf_sensitive */ true);
  auto* cold_b = add_method(2, "LColdB;", single_load_body(kStringB));

  const auto stats = run_dedup_strings(/* max_factory_methods */ 1);

  EXPECT_EQ(stats.factory_methods, 1u);
  auto* lookup_a = find_lookup_method(user_a2);
  ASSERT_NE(lookup_a, nullptr);
  EXPECT_EQ(show(lookup_a),
            "Lcom/redex/Strings$0;.lookup:(I)Ljava/lang/String;");
  EXPECT_TRUE(has_const_string(cold_b, kStringB));
  EXPECT_EQ(find_lookup_method(cold_b), nullptr);
  EXPECT_GE(stats.excluded_out_of_factory_methods_strings, 1u);
}

TEST_F(DedupStringsTest, SkipsSingleDexLoadWhenAlsoNonLoadInSameDex) {
  add_method(1, "LHot1;", single_load_body(kStringA),
             /* perf_sensitive */ true);
  add_method(2, "LHot2;", single_load_body(kStringA),
             /* perf_sensitive */ true);
  auto* cold2 = add_method(2, "LCold2;", single_load_body(kStringA));

  const auto stats = run_dedup_strings();

  EXPECT_EQ(stats.duplicate_strings, 0u);
  EXPECT_EQ(stats.factory_methods, 0u);
  EXPECT_TRUE(has_const_string(cold2, kStringA));
  EXPECT_EQ(find_lookup_method(cold2), nullptr);
}

} // namespace
