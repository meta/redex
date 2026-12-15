/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodProfiles.h"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "BaselineProfile.h"
#include "Creators.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"
#include "TypeUtil.h"

using namespace method_profiles;

class MethodProfilesTest : public RedexTest {
 protected:
  DexMethod* make_method(const std::string& name) {
    return DexMethod::make_method("LProfiles;." + name + ":()V")
        ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  }

  void set_body(DexMethod* method, const std::string& code) {
    auto body = assembler::ircode_from_string(code);
    method->set_code(std::move(body));
    method->get_code()->build_cfg();
  }

  DexClass* make_class(std::initializer_list<DexMethod*> methods) {
    ClassCreator creator(DexType::get_type("LProfiles;"));
    creator.set_super(type::java_lang_Object());
    for (auto* method : methods) {
      creator.add_method(method);
    }
    return creator.create();
  }

  void expect_same_stats(const Stats& a, const Stats& b) {
    EXPECT_EQ(std::bit_cast<uint64_t>(a.appear_percent),
              std::bit_cast<uint64_t>(b.appear_percent));
    EXPECT_EQ(std::bit_cast<uint64_t>(a.call_count),
              std::bit_cast<uint64_t>(b.call_count));
    EXPECT_EQ(std::bit_cast<uint64_t>(a.order_percent),
              std::bit_cast<uint64_t>(b.order_percent));
    EXPECT_EQ(a.min_api_level, b.min_api_level);
  }

  void check_permutations(bool substitute) {
    auto* a = make_method("a");
    auto* b = make_method("b");
    auto* c = make_method("c");
    auto* target = make_method("target");
    auto profiles =
        MethodProfiles::initialize(COLD_START, {{a, {0.1, 0.1, 30.0, 23}},
                                                {b, {0.2, 0.2, 20.0, 21}},
                                                {c, {0.3, 0.3, 10.0, 22}}});
    std::vector<DexMethod*> sources{a, b, c};
    std::optional<Stats> expected;
    do {
      auto permutation_profiles = MethodProfiles::initialize(
          COLD_START, profiles.method_stats(COLD_START));
      const auto original_sources = sources;
      auto changed =
          substitute ? permutation_profiles.substitute_stats(target, sources)
                     : permutation_profiles.derive_stats(target, sources);
      EXPECT_EQ(changed, 1u);
      EXPECT_EQ(sources, original_sources);
      auto stats = permutation_profiles.get_method_stat(COLD_START, target);
      ASSERT_TRUE(stats);
      if (expected) {
        expect_same_stats(*expected, *stats);
      } else {
        expected = stats;
      }
      EXPECT_EQ(stats->order_percent, 10.0);
      EXPECT_EQ(stats->min_api_level, 21);
      if (!substitute) {
        EXPECT_EQ(stats->appear_percent, 0.3);
      }
      for (auto* source : sources) {
        expect_same_stats(
            *profiles.get_method_stat(COLD_START, source),
            *permutation_profiles.get_method_stat(COLD_START, source));
      }
    } while (std::next_permutation(sources.begin(), sources.end(),
                                   compare_dexmethods));
  }

  void check_profile_threshold(bool substitute) {
    auto* a = make_method("a");
    auto* b = make_method("b");
    auto* c = make_method("c");
    auto* target = make_method("target");
    target->set_code(assembler::ircode_from_string("((return-void))"));
    target->get_code()->build_cfg();
    ClassCreator creator(target->get_class());
    creator.set_super(type::java_lang_Object());
    creator.add_method(target);
    Scope scope{creator.create()};
    baseline_profiles::BaselineProfileConfig config{};
    config.interaction_configs[COLD_START] = {};
    baseline_profiles::BaselineProfileConfigMap configs{{"default", config}};
    std::vector<DexMethod*> sources{a, b, c};
    do {
      auto profiles =
          MethodProfiles::initialize(COLD_START, {{a, {90.0, 0.1, 10.0, 21}},
                                                  {b, {90.0, 0.2, 10.0, 21}},
                                                  {c, {90.0, 0.7, 10.0, 21}}});
      if (substitute) {
        profiles.substitute_stats(target, sources);
      } else {
        profiles.derive_stats(target, sources);
      }
      auto profile = baseline_profiles::get_default_baseline_profile(
          scope, configs, profiles, /* coldstart_classes */ {},
          baseline_profiles::DEFAULT_ART_HUGE_METHOD_MAX);
      auto it = profile.methods.find(target);
      ASSERT_NE(it, profile.methods.end());
      EXPECT_TRUE(it->second.hot);
    } while (std::next_permutation(sources.begin(), sources.end(),
                                   compare_dexmethods));
  }
};

TEST_F(MethodProfilesTest, derive_stats_is_order_independent) {
  check_permutations(false);
}

TEST_F(MethodProfilesTest, substitute_stats_is_order_independent) {
  check_permutations(true);
}

TEST_F(MethodProfilesTest, derived_profile_membership_is_order_independent) {
  check_profile_threshold(false);
}

TEST_F(MethodProfilesTest,
       substituted_profile_membership_is_order_independent) {
  check_profile_threshold(true);
}

TEST_F(MethodProfilesTest, preserves_missing_duplicate_and_existing_sources) {
  auto* a = make_method("a");
  auto* missing = make_method("missing");
  auto* target = make_method("target");
  const Stats original{20.0, 0.5, 30.0, 21};
  auto profiles = MethodProfiles::initialize(COLD_START, {{a, original}});
  EXPECT_EQ(profiles.derive_stats(target, {}), 0u);
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, target));
  EXPECT_EQ(profiles.derive_stats(target, {missing, a, nullptr, a}), 1u);
  expect_same_stats(*profiles.get_method_stat(COLD_START, target),
                    Stats{20.0, 1.0, 30.0, 21});
  EXPECT_EQ(profiles.derive_stats(target, {a}), 0u);
  EXPECT_EQ(profiles.substitute_stats(target, {a, a, missing, nullptr}), 1u);
  expect_same_stats(*profiles.get_method_stat(COLD_START, target),
                    Stats{40.0, 1.0, 30.0, 21});
  EXPECT_EQ(profiles.substitute_stats(target, {a, a}), 0u);
  EXPECT_EQ(profiles.substitute_stats(target, {target, a}), 1u);
  expect_same_stats(*profiles.get_method_stat(COLD_START, target),
                    Stats{60.0, 1.5, 30.0, 21});
  EXPECT_EQ(profiles.substitute_stats(target, {missing}), 1u);
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, target));
  EXPECT_EQ(profiles.substitute_stats(target, {}), 0u);
  expect_same_stats(*profiles.get_method_stat(COLD_START, a), original);
}

TEST_F(MethodProfilesTest, derive_stats_rejects_null_callee) {
  MethodProfiles profiles;
  EXPECT_THROW(profiles.derive_stats_from_callers({}, {nullptr}),
               RedexException);
}

TEST_F(MethodProfilesTest, derive_stats_from_direct_call_sites) {
  auto* root = make_method("root");
  auto* other = make_method("other");
  auto* caller = make_method("zCaller");
  auto* callee = make_method("aCallee");
  auto* unselected = make_method("unselected");
  auto* uncalled = make_method("uncalled");
  set_body(root, R"(((invoke-static () "LProfiles;.zCaller:()V")
                      (return-void)))");
  set_body(other, R"(((invoke-static () "LProfiles;.aCallee:()V")
                       (invoke-static () "LProfiles;.aCallee:()V")
                       (return-void)))");
  set_body(caller, R"(((invoke-static () "LProfiles;.aCallee:()V")
                        (invoke-static () "LProfiles;.unselected:()V")
                        (return-void)))");
  for (auto* leaf : {callee, unselected, uncalled}) {
    set_body(leaf, "((return-void))");
  }
  auto* cls = make_class({root, other, caller, callee, unselected, uncalled});
  const Scope scope{cls};
  const Stats measured{50.0, 3.0, 15.0, 24};
  auto profiles =
      MethodProfiles::initialize(COLD_START, {{root, {80.0, 10.0, 40.0, 25}},
                                              {other, {100.0, 7.0, 30.0, 21}}});
  // A measured row for aCallee must win over the inferred one.
  auto measured_profiles = MethodProfiles::initialize(
      COLD_START, {{root, {80.0, 10.0, 40.0, 25}}, {callee, measured}});
  const UnorderedSet<DexMethod*> targets{callee, uncalled, caller};
  const auto added = profiles.derive_stats_from_callers(scope, targets);
  EXPECT_EQ(added, 2u);
  const auto caller_stats = profiles.get_method_stat(COLD_START, caller);
  const auto callee_stats = profiles.get_method_stat(COLD_START, callee);
  ASSERT_TRUE(caller_stats && callee_stats);
  expect_same_stats(*caller_stats, Stats{80.0, 10.0, 40.0, 25});
  expect_same_stats(*callee_stats, Stats{100.0, 24.0, 30.0, 21});
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, uncalled));
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, unselected));
  const auto added_again = profiles.derive_stats_from_callers(scope, targets);
  EXPECT_EQ(added_again, 0u);

  const auto with_measured =
      measured_profiles.derive_stats_from_callers(scope, targets);
  EXPECT_EQ(with_measured, 1u);
  const auto retained = measured_profiles.get_method_stat(COLD_START, callee);
  ASSERT_TRUE(retained);
  expect_same_stats(*retained, measured);
}

TEST_F(MethodProfilesTest, derive_stats_through_recursive_callers) {
  auto* root = make_method("root");
  auto* first = make_method("aFirst");
  auto* second = make_method("bSecond");
  auto* leaf = make_method("leaf");
  auto* unprofiled = make_method("unprofiled");
  set_body(root, R"(((invoke-static () "LProfiles;.bSecond:()V")
                      (return-void)))");
  set_body(first, R"(((invoke-static () "LProfiles;.bSecond:()V")
                       (invoke-static () "LProfiles;.leaf:()V")
                       (return-void)))");
  set_body(second, R"(((invoke-static () "LProfiles;.aFirst:()V")
                        (return-void)))");
  set_body(leaf, "((return-void))");
  set_body(unprofiled,
           R"(((invoke-static () "LProfiles;.unprofiled:()V") (return-void)))");
  auto* cls = make_class({root, first, second, leaf, unprofiled});
  const Scope scope{cls};
  const Stats seed{80.0, 10.0, 30.0, 21};
  auto profiles = MethodProfiles::initialize(COLD_START, {{root, seed}});
  const auto added = profiles.derive_stats_from_callers(
      scope, {leaf, second, first, unprofiled});
  EXPECT_EQ(added, 3u);
  for (auto* method : {first, second, leaf}) {
    const auto stats = profiles.get_method_stat(COLD_START, method);
    ASSERT_TRUE(stats);
    expect_same_stats(*stats, seed);
  }
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, unprofiled));
}

TEST_F(MethodProfilesTest, infer_direct_but_not_virtual_calls) {
  auto* caller_ref = DexMethod::make_method("LProfiles;.caller:()V");
  auto* caller = caller_ref->make_concrete(ACC_PUBLIC, true);
  auto* direct_ref = DexMethod::make_method("LProfiles;.direct:()V");
  auto* direct = direct_ref->make_concrete(ACC_PRIVATE, false);
  auto* virtual_ref = DexMethod::make_method("LProfiles;.virtualCall:()V");
  auto* virtual_method = virtual_ref->make_concrete(ACC_PUBLIC, true);
  // Exercise linear IR as well as CFGs (the other tests use CFGs).
  auto body = assembler::ircode_from_string(R"((
    (load-param-object v0)
    (invoke-direct (v0) "LProfiles;.direct:()V")
    (invoke-virtual (v0) "LProfiles;.virtualCall:()V")
    (return-void)
  ))");
  caller->set_code(std::move(body));
  set_body(direct, "((load-param-object v0) (return-void))");
  set_body(virtual_method, "((load-param-object v0) (return-void))");
  auto* cls = make_class({caller, direct, virtual_method});
  const Scope scope{cls};
  const Stats seed{85.0, 7.0, 30.0, 21};
  auto profiles = MethodProfiles::initialize(COLD_START, {{caller, seed}});
  const auto added =
      profiles.derive_stats_from_callers(scope, {direct, virtual_method});
  EXPECT_EQ(added, 1u);
  const auto inferred = profiles.get_method_stat(COLD_START, direct);
  ASSERT_TRUE(inferred);
  expect_same_stats(*inferred, seed);
  EXPECT_FALSE(profiles.get_method_stat(COLD_START, virtual_method));
}

namespace {

const std::string kMetadataHeader = "interaction,appear#";
const std::string kMainHeader =
    "index,name,appear100,appear#,avg_call,avg_order,avg_rank100,"
    "min_api_level";

// Parses method-profile files as redex-all does.
MethodProfiles parse_profiles(const std::vector<std::string>& main,
                              const std::vector<std::string>& baseline = {}) {
  MethodProfiles profiles;
  profiles.initialize(main, baseline, {});
  return profiles;
}

// A row of `method` that ran in `appear_count` traces, called `avg_call` times
// on average in each of them.
std::string make_profile_row(const std::string& method,
                             const std::string& appear100,
                             const std::string& appear_count,
                             const std::string& avg_call = "7.0000") {
  return "0," + method + "," + appear100 + "," + appear_count + "," + avg_call +
         ",0.0,0.0,-1";
}

std::string make_profile_row(const DexMethodRef* method,
                             const std::string& appear100,
                             const std::string& appear_count,
                             const std::string& avg_call = "7.0000") {
  return make_profile_row(show(method), appear100, appear_count, avg_call);
}

std::optional<double> get_appear_percent(const MethodProfiles& profiles,
                                         const DexMethodRef* m) {
  auto stats = profiles.get_method_stat(COLD_START, m);
  return stats ? std::optional<double>(stats->appear_percent) : std::nullopt;
}

std::optional<double> get_baseline_appear_percent(
    const MethodProfiles& profiles,
    const DexMethodRef* m,
    const std::string& interaction_id = COLD_START) {
  const auto& stats = profiles.method_stats_for_baseline_config(
      interaction_id,
      std::string(baseline_profiles::DEFAULT_BASELINE_PROFILE_CONFIG_NAME));
  auto it = stats.find(m);
  return it == stats.end() ? std::nullopt
                           : std::optional<double>(it->second.appear_percent);
}

// Expects loading the files to fail the "No valid data found" check.
void expect_no_valid_data(const std::vector<std::string>& main,
                          const std::vector<std::string>& baseline = {}) {
  try {
    parse_profiles(main, baseline);
  } catch (const RedexException& e) {
    EXPECT_NE(std::string_view(e.what()).find("No valid data found"),
              std::string_view::npos)
        << e.what();
    return;
  }
  ADD_FAILURE() << "the profiles loaded";
}

} // namespace

// Each file's own metadata line gives the trace count of its rows: two
// ColdStart profiles of 4,000,000 and 8,000,000 traces recover 0.000025% and
// 0.0000125% for one appearance each, in either order.
TEST_F(MethodProfilesTest, appearance_uses_its_own_files_trace_count) {
  auto tmp_dir = redex::make_tmp_dir("redex_own_trace_count_%%%%%%%%");
  auto* a = DexMethod::make_method("LOwnTraceCount;.a:()V");
  auto* b = DexMethod::make_method("LOwnTraceCount;.b:()V");
  auto four =
      redex::write_lines(tmp_dir.path, "four.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader,
                          make_profile_row(a, "0.0000", "1")});
  auto eight =
      redex::write_lines(tmp_dir.path, "eight.csv",
                         {kMetadataHeader, "ColdStart,8000000", kMainHeader,
                          make_profile_row(b, "0.0000", "1")});
  for (const auto& files : {std::vector<std::string>{four, eight},
                            std::vector<std::string>{eight, four}}) {
    SCOPED_TRACE(files.front());
    auto profiles = parse_profiles(files);
    EXPECT_EQ(get_appear_percent(profiles, a), 0.000025);
    EXPECT_EQ(get_appear_percent(profiles, b), 0.0000125);
  }
}

// A baseline-profile file's rows use its own trace count too, not that of a
// main file of the same interaction. The main file's only row reports 0
// appearances but an `avg_call` of 7, so its share is unknown and it is
// dropped. No main profile then has a ColdStart row, so the lookup for the
// baseline profile reaches the baseline-profile rows.
TEST_F(MethodProfilesTest, baseline_appearance_uses_its_own_files_trace_count) {
  auto tmp_dir = redex::make_tmp_dir("redex_baseline_trace_count_%%%%%%%%");
  auto* dropped = DexMethod::make_method("LBaselineTraceCount;.dropped:()V");
  auto* b = DexMethod::make_method("LBaselineTraceCount;.b:()V");
  auto main =
      redex::write_lines(tmp_dir.path, "main.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader,
                          make_profile_row(dropped, "0.0000", "0")});
  auto baseline =
      redex::write_lines(tmp_dir.path, "baseline.csv",
                         {kMetadataHeader, "ColdStart,8000000", kMainHeader,
                          make_profile_row(b, "0.0000", "1")});
  auto profiles = parse_profiles({main}, {baseline});
  EXPECT_FALSE(get_appear_percent(profiles, dropped));
  EXPECT_EQ(get_baseline_appear_percent(profiles, b), 0.0000125);
}

// A file without a metadata line has no trace count, even after a file that
// has one: its printed 0 of a called method stays unknown, and the row is
// dropped. A main file still loads when its only row names a resolved method
// and is dropped.
TEST_F(MethodProfilesTest, file_without_trace_count_borrows_none) {
  auto tmp_dir = redex::make_tmp_dir("redex_no_trace_count_%%%%%%%%");
  auto* a = DexMethod::make_method("LNoTraceCount;.a:()V");
  auto* b = DexMethod::make_method("LNoTraceCount;.b:()V");
  auto counted =
      redex::write_lines(tmp_dir.path, "counted.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader,
                          make_profile_row(a, "0.0000", "1")});
  auto uncounted =
      redex::write_lines(tmp_dir.path, "uncounted.csv",
                         {kMainHeader, make_profile_row(b, "0.0000", "1")});
  auto profiles = parse_profiles({counted, uncounted});
  EXPECT_EQ(get_appear_percent(profiles, a), 0.000025);
  EXPECT_FALSE(get_appear_percent(profiles, b));
  EXPECT_FALSE(profiles.get_method_stat("", b));
  auto alone = parse_profiles({uncounted});
  EXPECT_FALSE(get_appear_percent(alone, b));
  EXPECT_FALSE(alone.get_method_stat("", b));
}

// The same holds for a baseline-profile file without a metadata line after a
// main file with one. Its rows belong to no named interaction, and no main
// profile has rows of that interaction, so the lookup for the baseline profile
// reaches the baseline-profile rows.
TEST_F(MethodProfilesTest, baseline_file_without_trace_count_borrows_none) {
  auto tmp_dir = redex::make_tmp_dir("redex_baseline_no_count_%%%%%%%%");
  auto* a = DexMethod::make_method("LBaselineNoCount;.a:()V");
  auto* b = DexMethod::make_method("LBaselineNoCount;.b:()V");
  auto main =
      redex::write_lines(tmp_dir.path, "main.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader,
                          make_profile_row(a, "0.0000", "1")});
  auto baseline =
      redex::write_lines(tmp_dir.path, "baseline.csv",
                         {kMainHeader, make_profile_row(b, "0.0000", "1")});
  auto profiles = parse_profiles({main}, {baseline});
  EXPECT_EQ(get_appear_percent(profiles, a), 0.000025);
  EXPECT_FALSE(get_baseline_appear_percent(profiles, b, ""));
}

// The legacy writer counts traces exactly but prints `appear100` with four
// decimals, so a method called 7 times in 1 of 4,000,000 traces prints 0.0000.
// Its appearance count and the trace count give the share, 0.000025%. A printed
// 0 of a called method whose interaction has no trace count is unknown, and its
// row is dropped.
TEST_F(MethodProfilesTest,
       appearance_rounded_to_zero_is_recovered_from_counts) {
  auto tmp_dir = redex::make_tmp_dir("redex_rounded_appear_%%%%%%%%");
  auto* rare = DexMethod::make_method("LRoundedAppear;.rare:()V");
  auto* uncounted = DexMethod::make_method("LRoundedAppear;.uncounted:()V");
  auto file = redex::write_lines(
      tmp_dir.path, "rounded.csv",
      {kMetadataHeader, "ColdStart,4000000", kMainHeader + ",interaction",
       make_profile_row(rare, "0.0000", "1") + ",ColdStart",
       make_profile_row(uncounted, "0.0000", "1") + ",Other"});
  auto profiles = parse_profiles({file});
  EXPECT_EQ(get_appear_percent(profiles, rare), 0.000025);
  EXPECT_FALSE(profiles.get_method_stat("Other", uncounted));
}

// The counts give the share only where `appear100` matches the legacy writer's
// text or reads back as the current writer's float for them. Of 395,691
// traces, 79,138 are 19.99994946%: the legacy writer computes that in float and
// prints 20.0000, the current writer prints the float as 19.99995, and either
// is recovered. A printed 19.9999, 20 or 20.0001 matches neither and is kept. A
// printed 0 of a called method that matches neither writer for its counts, or
// whose count is 0, stays 0, and the row is dropped.
TEST_F(MethodProfilesTest,
       appearance_counts_must_match_legacy_text_or_current_float) {
  auto tmp_dir = redex::make_tmp_dir("redex_writer_print_%%%%%%%%");
  auto* legacy = DexMethod::make_method("LWriterPrint;.legacy:()V");
  auto* current = DexMethod::make_method("LWriterPrint;.current:()V");
  auto* below = DexMethod::make_method("LWriterPrint;.below:()V");
  auto* integer = DexMethod::make_method("LWriterPrint;.integer:()V");
  auto* above = DexMethod::make_method("LWriterPrint;.above:()V");
  auto* zero_disagrees = DexMethod::make_method("LWriterPrint;.zero:()V");
  auto* no_appearance = DexMethod::make_method("LWriterPrint;.none:()V");
  auto file =
      redex::write_lines(tmp_dir.path, "writers.csv",
                         {kMetadataHeader, "ColdStart,395691", kMainHeader,
                          make_profile_row(legacy, "20.0000", "79138"),
                          make_profile_row(current, "19.99995", "79138"),
                          make_profile_row(below, "19.9999", "79138"),
                          make_profile_row(integer, "20", "79138"),
                          make_profile_row(above, "20.0001", "79138"),
                          make_profile_row(zero_disagrees, "0.0000", "5000"),
                          make_profile_row(no_appearance, "0.0000", "0")});
  auto profiles = parse_profiles({file});
  const double exact = 100.0 * 79138 / 395691;
  EXPECT_EQ(get_appear_percent(profiles, legacy), exact);
  EXPECT_EQ(get_appear_percent(profiles, current), exact);
  EXPECT_EQ(get_appear_percent(profiles, below), 19.9999);
  EXPECT_EQ(get_appear_percent(profiles, integer), 20.0);
  EXPECT_EQ(get_appear_percent(profiles, above), 20.0001);
  EXPECT_FALSE(get_appear_percent(profiles, zero_disagrees));
  EXPECT_FALSE(get_appear_percent(profiles, no_appearance));
}

// The current writer computes the share in double and only then rounds it to
// float. For 1,345,346 of 6,726,747 traces, the legacy writer prints 19.9999
// and the current writer prints 19.99995, and either is recovered. Computing
// the share in float would print 19.999949, which is no writer's and is kept.
TEST_F(MethodProfilesTest, current_writer_share_is_computed_in_double) {
  auto tmp_dir = redex::make_tmp_dir("redex_double_share_%%%%%%%%");
  auto* legacy = DexMethod::make_method("LDoubleShare;.legacy:()V");
  auto* current = DexMethod::make_method("LDoubleShare;.current:()V");
  auto* float_math = DexMethod::make_method("LDoubleShare;.float_math:()V");
  auto file = redex::write_lines(
      tmp_dir.path, "double.csv",
      {kMetadataHeader, "ColdStart,6726747", kMainHeader,
       make_profile_row(legacy, "19.9999", "1345346"),
       make_profile_row(current, "19.99995", "1345346"),
       make_profile_row(float_math, "19.999949", "1345346")});
  auto profiles = parse_profiles({file});
  const double exact = 100.0 * 1345346 / 6726747;
  EXPECT_EQ(get_appear_percent(profiles, legacy), exact);
  EXPECT_EQ(get_appear_percent(profiles, current), exact);
  EXPECT_EQ(get_appear_percent(profiles, float_math), 19.999949);
}

// A printed 0 of a method that was never called is no contradiction: the row
// is kept.
TEST_F(MethodProfilesTest, zero_appearance_of_uncalled_method_is_kept) {
  auto tmp_dir = redex::make_tmp_dir("redex_uncalled_%%%%%%%%");
  auto* uncalled = DexMethod::make_method("LUncalled;.m:()V");
  auto file =
      redex::write_lines(tmp_dir.path, "uncalled.csv",
                         {kMetadataHeader, "ColdStart,4", kMainHeader,
                          make_profile_row(uncalled, "0.0000", "0", "0.0000")});
  auto profiles = parse_profiles({file});
  EXPECT_EQ(get_appear_percent(profiles, uncalled), 0.0);
}

// Counts that cannot be a share of the file's traces give none: an `appear#`
// above the trace count, or a trace count of 0. Such a row keeps its printed
// `appear100`, and its printed 0 of a called method stays unknown.
TEST_F(MethodProfilesTest, impossible_counts_give_no_share) {
  auto tmp_dir = redex::make_tmp_dir("redex_impossible_counts_%%%%%%%%");
  auto* above = DexMethod::make_method("LImpossibleCounts;.above:()V");
  auto* no_traces = DexMethod::make_method("LImpossibleCounts;.none:()V");
  auto* zero = DexMethod::make_method("LImpossibleCounts;.zero:()V");
  // The legacy writer would print 133.3333 for 4 of 3 traces.
  auto too_many =
      redex::write_lines(tmp_dir.path, "too_many.csv",
                         {kMetadataHeader, "ColdStart,3", kMainHeader,
                          make_profile_row(above, "133.3333", "4")});
  auto empty = redex::write_lines(tmp_dir.path, "empty.csv",
                                  {kMetadataHeader, "ColdStart,0", kMainHeader,
                                   make_profile_row(no_traces, "50.0000", "0"),
                                   make_profile_row(zero, "0.0000", "0")});
  auto profiles = parse_profiles({too_many, empty});
  EXPECT_EQ(get_appear_percent(profiles, above), 133.3333);
  EXPECT_EQ(get_appear_percent(profiles, no_traces), 50.0);
  EXPECT_FALSE(get_appear_percent(profiles, zero));
}

// An `appear#` that is not a count is no parse failure: it is unknown.
TEST_F(MethodProfilesTest, unparsable_appearance_count_is_unknown) {
  auto tmp_dir = redex::make_tmp_dir("redex_unparsable_count_%%%%%%%%");
  auto* zero = DexMethod::make_method("LUnparsableCount;.zero:()V");
  auto* half = DexMethod::make_method("LUnparsableCount;.half:()V");
  auto* suffix = DexMethod::make_method("LUnparsableCount;.suffix:()V");
  auto file =
      redex::write_lines(tmp_dir.path, "unparsable.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader,
                          make_profile_row(zero, "0.0000", "-"),
                          make_profile_row(half, "50.0000", "-"),
                          make_profile_row(suffix, "0.0000", "1x")});
  auto profiles = parse_profiles({file});
  EXPECT_FALSE(get_appear_percent(profiles, zero));
  EXPECT_EQ(get_appear_percent(profiles, half), 50.0);
  EXPECT_FALSE(get_appear_percent(profiles, suffix));
}

// Rows of methods that only exist later keep what parsing decided: a recovered
// share once the method exists, and no row for an unknown share.
TEST_F(MethodProfilesTest, rows_of_later_methods_keep_parsed_share) {
  auto tmp_dir = redex::make_tmp_dir("redex_later_methods_%%%%%%%%");
  auto* existing = DexMethod::make_method("LLaterMethods;.existing:()V");
  auto file = redex::write_lines(
      tmp_dir.path, "later.csv",
      {kMetadataHeader, "ColdStart,4000000", kMainHeader,
       make_profile_row(existing, "50.0000", "2000000"),
       make_profile_row("LLaterMethods;.rare:()V", "0.0000", "1"),
       make_profile_row("LLaterMethods;.unknown:()V", "0.0000", "-")});
  auto profiles = parse_profiles({file});
  auto* rare = DexMethod::make_method("LLaterMethods;.rare:()V");
  auto* unknown = DexMethod::make_method("LLaterMethods;.unknown:()V");
  profiles.process_unresolved_lines();
  EXPECT_EQ(get_appear_percent(profiles, existing), 50.0);
  EXPECT_EQ(get_appear_percent(profiles, rare), 0.000025);
  EXPECT_FALSE(get_appear_percent(profiles, unknown));
}

// Loading fails with "No valid data found" unless some main-profile row read
// so far names a resolved method. A dropped row counts like a kept one; an
// unresolved row or a baseline-profile row does not.
TEST_F(MethodProfilesTest, profile_with_no_valid_rows_throws) {
  auto tmp_dir = redex::make_tmp_dir("redex_no_valid_rows_%%%%%%%%");
  auto* resolved = DexMethod::make_method("LNoValidRows;.resolved:()V");
  auto header_only =
      redex::write_lines(tmp_dir.path, "header_only.csv",
                         {kMetadataHeader, "ColdStart,4000000", kMainHeader});
  auto unresolved = redex::write_lines(
      tmp_dir.path, "unresolved.csv",
      {kMainHeader,
       make_profile_row("LNoValidRows;.unresolved:()V", "0.0000", "1")});
  auto resolved_dropped = redex::write_lines(
      tmp_dir.path, "resolved_dropped.csv",
      {kMainHeader, make_profile_row(resolved, "0.0000", "1")});
  expect_no_valid_data({header_only});
  expect_no_valid_data({unresolved});
  expect_no_valid_data({}, {resolved_dropped});
}

// The current writer prints a share's float in the fewest digits that read
// back as it (`std::to_chars(..., std::chars_format::fixed)`), so any decimal
// that reads back as that float passes, trailing zeros included. Next to
// 2^-96, the nearest decimal at that many digits reads back as the float below
// it, and `to_chars` prints the decimal on the other side.
TEST_F(MethodProfilesTest, reads_back_as_accepts_only_prints_of_the_float) {
  const auto share = static_cast<float>(100.0 * 79138 / 395691);
  EXPECT_TRUE(detail::reads_back_as("19.99995", share));
  EXPECT_TRUE(detail::reads_back_as("19.999950", share));
  EXPECT_FALSE(detail::reads_back_as("19.999949", share));
  EXPECT_FALSE(detail::reads_back_as("19.999952", share));
  EXPECT_FALSE(detail::reads_back_as("20.0000", share));
  EXPECT_FALSE(detail::reads_back_as("19.99995x", share));
  EXPECT_TRUE(
      detail::reads_back_as("33.333332", static_cast<float>(100.0 / 3)));
  EXPECT_TRUE(
      detail::reads_back_as("0.000025", static_cast<float>(100.0 / 4000000)));
  EXPECT_TRUE(detail::reads_back_as("0.000000000000000000000000000012621775",
                                    0x1p-96f));
  EXPECT_FALSE(detail::reads_back_as("0.000000000000000000000000000012621774",
                                     0x1p-96f));
}
