/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <cstdlib>
#include <fstream>
#include <future>
#include <gtest/gtest.h>
#include <json/reader.h>
#include <json/value.h>
#include <sstream>
#include <unistd.h>

#include "BaselineProfile.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexOutput.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "MethodProfiles.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "SourceBlocksViolations.h"
#include "StableClassKey.h"
#include "TypeUtil.h"

class ConfigFilesTest : public RedexTest {
 public:
  void validate_frequencies(
      const UnorderedMap<const DexString*, std::vector<uint8_t>>&
          class_freq_map,
      const std::string& class_name,
      const std::vector<uint8_t>& expected_frequencies) {
    std::vector<uint8_t> frequencies =
        class_freq_map.at(DexString::make_string(class_name));
    EXPECT_EQ(frequencies, expected_frequencies);
  }
};

TEST_F(ConfigFilesTest, read_class_frequencies) {
  auto* class_frequency_path = std::getenv("class_frequencies_path");

  Json::Value json_cfg;
  std::istringstream temp_json(
      "{\"redex\":{\"passes\":[]}, \"class_frequencies\": \"\"}");

  temp_json >> json_cfg;
  json_cfg["class_frequencies"] = class_frequency_path;
  ConfigFiles conf(json_cfg);

  const UnorderedMap<const DexString*, std::vector<uint8_t>>& class_freq_map =
      conf.get_class_frequencies();
  const std::vector<std::string> interactions = conf.get_interactions();
  validate_frequencies(class_freq_map,
                       "Lcom/facebook/redextest/ColdStart;",
                       {100, 2, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1});
  validate_frequencies(
      class_freq_map, "Lcom/facebook/redextest/C1;", {99, 0, 94});
  validate_frequencies(class_freq_map,
                       "Lcom/facebook/redextest/C2;",
                       {71, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
                        0,  0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                        0,  0, 0,  0, 0, 0, 0, 0, 0, 0, 0, 0, 3});
  validate_frequencies(class_freq_map,
                       "Lcom/facebook/redextest/C3;",
                       {91, 0, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3});
  validate_frequencies(class_freq_map,
                       "Lcom/facebook/redextest/C4;",
                       {66, 0, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                        0,  0, 0,  0, 0, 0, 0, 0, 0, 0, 0, 14});

  EXPECT_EQ(interactions.at(0), "ColdStart");
  EXPECT_EQ(interactions.at(11), "000009");

  EXPECT_EQ(
      class_freq_map
          .at(DexString::make_string("Lcom/facebook/redextest/ColdStart;"))
          .at(0),
      100);
  EXPECT_EQ(
      class_freq_map.at(DexString::make_string("Lcom/facebook/redextest/C2;"))
          .at(11),
      1);
}

// Helper: write content to a temp file and return its path.
static std::string write_temp_dead_class_file(const std::string& content) {
  char tmpl[] = "/tmp/dead_class_test_XXXXXX";
  int fd = mkstemp(tmpl);
  EXPECT_NE(fd, -1);
  close(fd);
  std::ofstream out(tmpl);
  out << content;
  out.close();
  return tmpl;
}

static void expect_parallel_coldstart_methods(
    ConfigFiles& conf, const std::vector<std::string>& expected) {
  std::promise<void> start;
  auto ready = start.get_future().share();
  std::vector<std::future<void>> readers;
  readers.reserve(8);
  for (size_t i = 0; i < 8; ++i) {
    readers.emplace_back(std::async(std::launch::async, [&, ready]() {
      ready.wait();
      for (size_t j = 0; j < 64; ++j) {
        EXPECT_EQ(conf.get_coldstart_methods(), expected);
      }
    }));
  }
  start.set_value();
  for (auto& reader : readers) {
    reader.get();
  }
}

TEST_F(ConfigFilesTest, coldstart_methods_missing_config_parallel_readers) {
  ConfigFiles conf{Json::Value(Json::objectValue)};
  expect_parallel_coldstart_methods(conf, {});
}

TEST_F(ConfigFilesTest, coldstart_methods_empty_file_is_cached) {
  auto path = write_temp_dead_class_file("");
  Json::Value json_cfg;
  json_cfg["coldstart_methods_file"] = path;
  ConfigFiles conf(json_cfg);
  expect_parallel_coldstart_methods(conf, {});
  std::ofstream(path) << "LExample;.added:()V\n";
  EXPECT_TRUE(conf.get_coldstart_methods().empty());
  std::remove(path.c_str());
}

TEST_F(ConfigFilesTest, coldstart_methods_populated_file_parallel_readers) {
  const std::vector<std::string> expected{"LExample;.a:()V", "LExample;.b:()V"};
  auto path = write_temp_dead_class_file("LExample;.a:()V\nLExample;.b:()V\n");
  Json::Value json_cfg;
  json_cfg["coldstart_methods_file"] = path;
  ConfigFiles conf(json_cfg);
  expect_parallel_coldstart_methods(conf, expected);
  std::remove(path.c_str());
  EXPECT_EQ(conf.get_coldstart_methods(), expected);
}

TEST_F(ConfigFilesTest, coldstart_methods_failed_load_remains_retryable) {
  auto temp = redex::make_tmp_dir("coldstart-retry-%%%%-%%%%");
  const auto path = temp.path + "/methods.txt";
  Json::Value json_cfg;
  json_cfg["coldstart_methods_file"] = path;
  ConfigFiles config(json_cfg);
  EXPECT_THROW(config.get_coldstart_methods(), RedexException);
  {
    std::ofstream output(path);
    output << "LExample;.a:()V\n";
  }
  expect_parallel_coldstart_methods(config, {"LExample;.a:()V"});
}

TEST_F(ConfigFilesTest,
       disable_violation_fixes_clears_preserve_count_integrity) {
  for (bool preserve : {false, true}) {
    for (bool disable : {false, true}) {
      SCOPED_TRACE(preserve);
      SCOPED_TRACE(disable);
      Json::Value json_cfg;
      json_cfg["preserve_count_integrity"] = preserve;
      json_cfg["disable_violation_fixes"] = disable;
      ConfigFiles config(json_cfg);
      EXPECT_EQ(config.disable_violation_fixes(), disable);
      EXPECT_EQ(config.preserve_count_integrity(), preserve && !disable);
    }
  }
  Json::Value json_cfg;
  json_cfg["preserve_count_integrity"] = true;
  EXPECT_TRUE(ConfigFiles(json_cfg).preserve_count_integrity());
}

TEST_F(ConfigFilesTest, parallel_dex_writing_is_opt_in) {
  Json::Value json_cfg;
  ConfigFiles defaults(json_cfg);
  defaults.parse_global_config();
  EXPECT_FALSE(defaults.get_global_config()
                   .get_config_by_name<DexOutputConfig>("dex_output")
                   ->parallel_dex_writing);
  json_cfg["dex_output"]["parallel_dex_writing"] = true;
  ConfigFiles enabled(json_cfg);
  enabled.parse_global_config();
  EXPECT_TRUE(enabled.get_global_config()
                  .get_config_by_name<DexOutputConfig>("dex_output")
                  ->parallel_dex_writing);
}

// With `preserve_input_dexes` the option is off: the key file describes output
// classes, which such a run does not write.
TEST_F(ConfigFilesTest, stable_class_keys_follow_the_output_dexes) {
  Json::Value json_cfg;
  EXPECT_FALSE(ConfigFiles(json_cfg).emit_stable_class_keys());
  json_cfg["emit_stable_class_keys"] = true;
  EXPECT_TRUE(ConfigFiles(json_cfg).emit_stable_class_keys());
  json_cfg["preserve_input_dexes"] = true;
  EXPECT_FALSE(ConfigFiles(json_cfg).emit_stable_class_keys());
}

TEST_F(ConfigFilesTest, stable_name_emission_without_list_rows) {
  ClassCreator cc(DexType::make_type("LCfg$1;"));
  cc.set_super(type::java_lang_Object());
  // An input class without an ordinal has no stable name, but the key file
  // still needs to know it came from the input.
  ClassCreator plain(DexType::make_type("LCfgPlain;"));
  plain.set_super(type::java_lang_Object());
  Scope scope{cc.create(), plain.create()};
  Json::Value json_cfg;
  ConfigFiles off(json_cfg);
  off.compute_stable_names(scope);
  EXPECT_FALSE(off.stable_names_computed());
  EXPECT_TRUE(off.get_stable_names().empty());
  EXPECT_TRUE(off.get_stable_name_input_classes().empty());
  json_cfg["emit_stable_class_keys"] = true;
  ConfigFiles on(json_cfg);
  on.compute_stable_names(scope);
  EXPECT_TRUE(on.stable_names_computed());
  ASSERT_EQ(on.get_stable_names().size(), 1u);
  EXPECT_EQ(on.get_stable_names().at(scope[0]).prefix, "Cfg");
  EXPECT_EQ(on.get_stable_name_input_classes().size(), 2u);
  EXPECT_TRUE(on.get_stable_name_input_classes().contains(scope[1]));
  // With `preserve_input_dexes`, no names are computed when no list needs them
  // (`stable_names_for_list_rows_without_emission`).
  json_cfg["preserve_input_dexes"] = true;
  ConfigFiles preserved(json_cfg);
  preserved.compute_stable_names(scope);
  EXPECT_FALSE(preserved.stable_names_computed());
  EXPECT_TRUE(preserved.get_stable_names().empty());
  EXPECT_TRUE(preserved.get_stable_name_input_classes().empty());
}

TEST_F(ConfigFilesTest, parallel_dex_writing_rejects_nonpositive_batch_size) {
  for (bool enabled : {false, true}) {
    for (int size : {0, -1}) {
      Json::Value json_cfg;
      json_cfg["dex_output"]["parallel_dex_writing"] = enabled;
      json_cfg["dex_output"]["parallel_dex_writing_max_batch_size"] = size;
      ConfigFiles config(json_cfg);
      EXPECT_THROW(config.parse_global_config(), RedexException);
    }
  }
}

TEST_F(ConfigFilesTest, parallel_dex_writing_allows_both_similarity_orderers) {
  for (bool parallel : {false, true}) {
    for (bool compression_conscious : {false, true}) {
      for (bool use_array : {false, true}) {
        Json::Value json_cfg;
        json_cfg["dex_output"]["parallel_dex_writing"] = parallel;
        json_cfg["method_similarity_order"]["disable"] = false;
        json_cfg["method_similarity_order"]["use_compression_conscious_order"] =
            compression_conscious;
        if (use_array) {
          json_cfg["bytecode_sort_mode"] = Json::Value(Json::arrayValue);
          json_cfg["bytecode_sort_mode"].append("method_similarity_order");
        } else {
          json_cfg["bytecode_sort_mode"] = "method_similarity_order";
        }
        ConfigFiles config(json_cfg);
        config.parse_global_config();
        EXPECT_EQ(get_code_sort_mode(config, "classes"),
                  (std::vector<SortMode>{SortMode::METHOD_SIMILARITY}));
      }
    }
  }
}

TEST_F(ConfigFilesTest, parallel_dex_writing_allows_inactive_greedy_ordering) {
  for (bool disabled : {false, true}) {
    for (bool use_similarity_mode : {false, true}) {
      Json::Value json_cfg;
      json_cfg["dex_output"]["parallel_dex_writing"] = true;
      json_cfg["method_similarity_order"]["disable"] = disabled;
      json_cfg["method_similarity_order"]["use_compression_conscious_order"] =
          false;
      json_cfg["method_similarity_order"]["store_name_to_disable"] = "longtail";
      json_cfg["bytecode_sort_mode"] =
          use_similarity_mode ? "method_similarity_order" : "class_order";
      ConfigFiles config(json_cfg);
      config.parse_global_config();
      if (disabled || !use_similarity_mode) {
        EXPECT_NO_THROW(get_code_sort_mode(config, "classes"));
      }
      EXPECT_NO_THROW(get_code_sort_mode(config, "longtail"));
    }
  }
}

// Helper: create a ConfigFiles with a dead_class_list pointing to the given
// file.
static ConfigFiles make_config_with_dead_class_list(const std::string& path) {
  Json::Value json_cfg;
  std::istringstream temp_json("{\"redex\":{\"passes\":[]}}");
  temp_json >> json_cfg;
  json_cfg["dead_class_list"] = path;
  return ConfigFiles(json_cfg);
}

// Standard 6-column format (old pipeline output).
TEST_F(ConfigFilesTest, dead_class_list_standard_format) {
  auto path = write_temp_dead_class_file(
      "com.facebook.Foo\t100\t50\t10\t3\t86400\n"
      "com.facebook.Bar\t200\t0\t0\t8\t172800\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 2);
  EXPECT_NE(dead.find("Lcom/facebook/Foo;"), dead.end());
  EXPECT_NE(dead.find("Lcom/facebook/Bar;"), dead.end());

  const auto& foo = dead.at("Lcom/facebook/Foo;");
  EXPECT_EQ(foo.sampled, 100);
  EXPECT_EQ(foo.unsampled, 50);
  EXPECT_EQ(foo.beta_unsampled, 10);
  EXPECT_EQ(foo.last_modified_count, 3);
  EXPECT_EQ(foo.seconds_since_last_modified, 86400);

  const auto& bar = dead.at("Lcom/facebook/Bar;");
  EXPECT_EQ(bar.sampled, 200);
  EXPECT_EQ(bar.seconds_since_last_modified, 172800);

  std::remove(path.c_str());
}

// "null" string in numeric column — should use struct default, not crash.
TEST_F(ConfigFilesTest, dead_class_list_null_string_value) {
  auto path = write_temp_dead_class_file(
      "com.facebook.NullTest\t100\t50\t10\t0\tnull\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 1);
  EXPECT_NE(dead.find("Lcom/facebook/NullTest;"), dead.end());
  const auto& entry = dead.at("Lcom/facebook/NullTest;");
  EXPECT_EQ(entry.sampled, 100);
  EXPECT_EQ(entry.last_modified_count, 0);
  // "null" is not parseable — should keep default value (0).
  EXPECT_EQ(entry.seconds_since_last_modified, 0);
}

// Quoted class names (new to_csv_file format) — quotes should be stripped.
TEST_F(ConfigFilesTest, dead_class_list_quoted_classname) {
  auto path = write_temp_dead_class_file(
      "\"com.facebook.Quoted\"\t100\t50\t10\t3\t86400\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 1);
  // Class name should have quotes stripped.
  EXPECT_NE(dead.find("Lcom/facebook/Quoted;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/facebook/Quoted;").sampled, 100);

  std::remove(path.c_str());
}

// Extra trailing columns (date + app name from new pipeline) — should be
// ignored.
TEST_F(ConfigFilesTest, dead_class_list_extra_columns) {
  auto path = write_temp_dead_class_file(
      "com.facebook.Extra\t100\t50\t10\t3\t86400\t\"2026-04-"
      "04\"\t\"katana\"\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 1);
  EXPECT_NE(dead.find("Lcom/facebook/Extra;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/facebook/Extra;").seconds_since_last_modified, 86400);

  std::remove(path.c_str());
}

// Fewer columns than expected — missing columns should keep struct defaults.
TEST_F(ConfigFilesTest, dead_class_list_fewer_columns) {
  // Only classname + sampled (2 columns instead of 6).
  auto path = write_temp_dead_class_file("com.facebook.Minimal\t100\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 1);
  EXPECT_NE(dead.find("Lcom/facebook/Minimal;"), dead.end());
  const auto& entry = dead.at("Lcom/facebook/Minimal;");
  EXPECT_EQ(entry.sampled, 100);
  // Rest should be struct defaults.
  EXPECT_EQ(entry.unsampled, 0);
  EXPECT_EQ(entry.beta_unsampled, 0);
  EXPECT_EQ(entry.last_modified_count, 1);
  EXPECT_EQ(entry.seconds_since_last_modified, 0);

  std::remove(path.c_str());
}

// Combined: new pipeline format with quotes, nulls, and extra columns.
TEST_F(ConfigFilesTest, dead_class_list_new_pipeline_format) {
  auto path = write_temp_dead_class_file(
      "\"com.facebook.Normal\"\t100\t50\t10\t3\t86400\t\"2026-04-"
      "04\"\t\"katana\"\n"
      "\"com.facebook.NullCol\"\t200\t30\t0\t0\tnull\t\"2026-04-"
      "04\"\t\"katana\"\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 2);
  // Quotes stripped, values parsed correctly.
  EXPECT_NE(dead.find("Lcom/facebook/Normal;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/facebook/Normal;").seconds_since_last_modified,
            86400);
  // "null" → default 0.
  EXPECT_NE(dead.find("Lcom/facebook/NullCol;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/facebook/NullCol;").seconds_since_last_modified, 0);

  std::remove(path.c_str());
}

// Empty file — should produce an empty dead class list.
TEST_F(ConfigFilesTest, dead_class_list_empty_file) {
  auto path = write_temp_dead_class_file("");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 0);

  std::remove(path.c_str());
}

// A "$relocated" row is filtered out of the dead-class list rather than being
// treated as a dead class in its own right.
TEST_F(ConfigFilesTest, dead_class_list_relocated_class) {
  auto path = write_temp_dead_class_file(
      "com.facebook.Alive$relocated\t100\t50\t10\t3\t86400\n"
      "com.facebook.Dead\t200\t0\t0\t8\t172800\n");
  auto conf = make_config_with_dead_class_list(path);
  const auto& dead = conf.get_dead_class_list();

  EXPECT_EQ(dead.size(), 1);
  EXPECT_NE(dead.find("Lcom/facebook/Dead;"), dead.end());
  EXPECT_EQ(dead.find("Lcom/facebook/Alive;"), dead.end());
  EXPECT_EQ(dead.find("Lcom/facebook/Alive$relocated;"), dead.end());

  std::remove(path.c_str());
}

// The defaults have to keep matching the values that were hardcoded in
// PassManager before they became configurable, or every enabled run silently
// starts measuring something else.
TEST_F(ConfigFilesTest, violations_tracking_config_defaults) {
  Json::Value json_cfg;
  std::istringstream temp_json("{\"redex\":{\"passes\":[]}}");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();

  const auto* config =
      conf.get_global_config().get_config_by_name<ViolationsTrackingConfig>(
          "violations_tracking");
  ASSERT_NE(config, nullptr);
  EXPECT_FALSE(config->enabled);
  EXPECT_EQ(config->violation_kinds, std::vector<std::string>{"ChainAndDom"});
  EXPECT_EQ(config->top_n, 10u);
  EXPECT_TRUE(config->methods_to_vis.empty());
  EXPECT_TRUE(config->source_blocks_to_track.empty());
  EXPECT_FALSE(config->track_intermethod_violations);
  EXPECT_FALSE(config->print_all_violations);
  EXPECT_FALSE(config->ignore_undefined);
}

TEST_F(ConfigFilesTest, violations_tracking_config_from_json) {
  Json::Value json_cfg;
  std::istringstream temp_json(R"({
    "redex": {"passes": []},
    "violations_tracking": {
      "enabled": true,
      "violation_kinds": ["HotImmediateDomNotHot"],
      "top_n": 5,
      "methods_to_vis": ["LFoo;.bar:()V", "LFoo;.baz:()V"],
      "source_blocks_to_track": ["LFoo;.bar:()V@3"],
      "track_intermethod_violations": true,
      "print_all_violations": true,
      "ignore_undefined": true
    }
  })");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();

  const auto* config =
      conf.get_global_config().get_config_by_name<ViolationsTrackingConfig>(
          "violations_tracking");
  ASSERT_NE(config, nullptr);
  EXPECT_TRUE(config->enabled);
  EXPECT_EQ(config->violation_kinds,
            std::vector<std::string>{"HotImmediateDomNotHot"});
  EXPECT_EQ(config->top_n, 5u);
  EXPECT_EQ(config->methods_to_vis,
            (std::vector<std::string>{"LFoo;.bar:()V", "LFoo;.baz:()V"}));
  EXPECT_EQ(config->source_blocks_to_track,
            std::vector<std::string>{"LFoo;.bar:()V@3"});
  EXPECT_TRUE(config->track_intermethod_violations);
  EXPECT_TRUE(config->print_all_violations);
  EXPECT_TRUE(config->ignore_undefined);
}

// Every configured name has to resolve to a violation kind; PassManager aborts
// on one that does not.
TEST_F(ConfigFilesTest, violations_tracking_config_kinds_are_parseable) {
  Json::Value json_cfg;
  std::istringstream temp_json("{\"redex\":{\"passes\":[]}}");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();

  const auto* config =
      conf.get_global_config().get_config_by_name<ViolationsTrackingConfig>(
          "violations_tracking");
  ASSERT_NE(config, nullptr);
  for (const auto& name : config->violation_kinds) {
    EXPECT_TRUE(source_blocks::violation_name_to_enum(name).has_value())
        << "unparseable default violation kind: " << name;
  }
}

// The setting moved out of `pass_manager`. Configurable drops unbound keys
// silently, so without an explicit check an old config would keep parsing and
// quietly stop tracking; make sure it says so instead.
TEST_F(ConfigFilesTest, violations_tracking_old_pass_manager_key_is_rejected) {
  Json::Value json_cfg;
  std::istringstream temp_json(
      R"({"redex": {"passes": []},
          "pass_manager": {"violations_tracking": true}})");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);

  EXPECT_THROW(conf.parse_global_config(), RedexException);
}

// ...and the key is only rejected when it is actually set, so a config that
// merely mentions `pass_manager` is unaffected.
TEST_F(ConfigFilesTest, violations_tracking_unset_old_key_is_fine) {
  Json::Value json_cfg;
  std::istringstream temp_json(
      R"({"redex": {"passes": []},
          "pass_manager": {"violations_tracking": false, "dump_mrefs": true}})");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();

  const auto* pm_config =
      conf.get_global_config().get_config_by_name<PassManagerConfig>(
          "pass_manager");
  ASSERT_NE(pm_config, nullptr);
  EXPECT_TRUE(pm_config->dump_mrefs);
}

namespace {

using redex::write_lines;

// The betamap complement only considers methods whose class is in scope, so the
// profile entries below need a real class backing them.
void define_class_with_method(const std::string& descriptor) {
  ClassCreator cc(DexType::make_type(descriptor));
  cc.set_super(type::java_lang_Object());
  cc.add_method(DexMethod::make_method(descriptor + ".m:()V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC, false));
  cc.create();
}

} // namespace

TEST_F(ConfigFilesTest, missing_betamap_throws) {
  auto tmp_dir = redex::make_tmp_dir("redex_missing_betamap_%%%%%%%%");
  Json::Value cfg;
  cfg["coldstart_classes"] = tmp_dir.path + "/missing.txt";
  ConfigFiles conf(cfg);

  try {
    conf.get_coldstart_classes();
    FAIL() << "Expected INVALID_BETAMAP";
  } catch (const RedexException& e) {
    EXPECT_EQ(e.type, RedexError::INVALID_BETAMAP);
  }
}

TEST_F(ConfigFilesTest, malformed_betamap_throws) {
  auto tmp_dir = redex::make_tmp_dir("redex_malformed_betamap_%%%%%%%%");
  Json::Value cfg;
  cfg["coldstart_classes"] =
      write_lines(tmp_dir.path, "betamap.txt", {"not-a-class-entry"});
  ConfigFiles conf(cfg);

  try {
    conf.get_coldstart_classes();
    FAIL() << "Expected INVALID_BETAMAP";
  } catch (const RedexException& e) {
    EXPECT_EQ(e.type, RedexError::INVALID_BETAMAP);
  }
}

// `complement_betamap_with_method_profiles_symbols` splits method-profile
// classes at appear_percent 20 and splices each bucket in immediately before
// its own marker. "all-20pct" keeps the 20pct bucket and drops the other.
TEST_F(ConfigFilesTest, complement_betamap_bucket_selection) {
  auto tmp_dir = redex::make_tmp_dir("redex_complement_betamap_%%%%%%%%");

  define_class_with_method("LHot;"); // 50 pct -> 20pct bucket
  define_class_with_method("LWarm;"); // 5 pct -> 1pct bucket

  // Neither class is listed in the betamap, so neither is deduped away.
  auto betamap =
      write_lines(tmp_dir.path,
                  "betamap.txt",
                  {"some/Existing.class", "ColdStart20PctEnd.class",
                   "another/Existing.class", "ColdStart1PctEnd.class"});
  auto profiles = write_lines(
      tmp_dir.path,
      "profiles.csv",
      {"interaction,appear#", "ColdStart,2",
       std::string("index,name,appear100,appear#,avg_call,avg_order,") +
           "avg_rank100,min_api_level",
       "1,LHot;.m:()V,50.0000,1,2.0000,0.0000,0.000000,29",
       "2,LWarm;.m:()V,5.0000,2,3.0000,0.0000,0.000000,29"});

  auto coldstart_classes_for = [&](const std::string& mode) {
    Json::Value cfg;
    std::istringstream ss(R"({"redex": {"passes": []}})");
    ss >> cfg;
    cfg["coldstart_classes"] = betamap;
    Json::Value mp = Json::arrayValue;
    mp.resize(1);
    mp[0] = profiles;
    cfg["agg_method_stats_files"] = mp;
    cfg["complement_betamap_with_method_profiles_symbols"] = mode;
    ConfigFiles conf(cfg);
    return std::vector<std::string>(conf.get_coldstart_classes());
  };

  EXPECT_EQ(coldstart_classes_for("all"),
            (std::vector<std::string>{
                "Lsome/Existing;", "LHot;", "LColdStart20PctEnd;",
                "Lanother/Existing;", "LWarm;", "LColdStart1PctEnd;"}));

  EXPECT_EQ(coldstart_classes_for("all-20pct"),
            (std::vector<std::string>{
                "Lsome/Existing;", "LHot;", "LColdStart20PctEnd;",
                "Lanother/Existing;", "LColdStart1PctEnd;"}));

  // Neither class is anonymous, so "anon" splices nothing.
  EXPECT_EQ(
      coldstart_classes_for("anon"),
      (std::vector<std::string>{"Lsome/Existing;", "LColdStart20PctEnd;",
                                "Lanother/Existing;", "LColdStart1PctEnd;"}));
}

TEST_F(ConfigFilesTest, complement_betamap_rejects_unknown_mode) {
  auto tmp_dir = redex::make_tmp_dir("redex_complement_betamap_%%%%%%%%");
  // A betamap is required: load_coldstart_classes() returns early without one,
  // before it ever parses the mode.
  auto betamap =
      write_lines(tmp_dir.path, "betamap.txt", {"some/Existing.class"});

  Json::Value cfg;
  std::istringstream ss(R"({"redex": {"passes": []}})");
  ss >> cfg;
  cfg["coldstart_classes"] = betamap;
  cfg["complement_betamap_with_method_profiles_symbols"] = "20pct";
  ConfigFiles conf(cfg);
  EXPECT_ANY_THROW(conf.get_coldstart_classes());
}

// `agg_method_stats_ignore_split_methods` keeps method-profile rows for split
// methods from being matched by name to the split methods created later, while
// other generated methods are still matched.
TEST_F(ConfigFilesTest, agg_method_stats_ignore_split_methods) {
  auto tmp_dir = redex::make_tmp_dir("redex_ignore_split_methods_%%%%%%%%");

  // Each case uses its own class, since methods outlive a ConfigFiles. Loading
  // requires at least one row that resolves.
  auto stats_after_creating_methods = [&](const std::string& cls,
                                          bool ignore_split_methods) {
    DexMethod::make_method(cls + ".existing:()V");
    auto profiles = write_lines(
        tmp_dir.path,
        cls.substr(1, cls.size() - 2) + ".csv",
        {"interaction,appear#", "ColdStart,2",
         std::string("index,name,appear100,appear#,avg_call,avg_order,") +
             "avg_rank100,min_api_level",
         "0," + cls + ".existing:()V,90.0000,1,1.0000,0.0000,0.0,-1",
         "1," + cls + ".get$split$hot_cold$0$1:()V,70.0000,1,2.0,0.0,0.0,-1",
         "2," + cls + ".$outlined$0$abcdef:()V,60.0000,1,5.0,0.0,0.0,-1"});
    Json::Value cfg;
    std::istringstream ss(R"({"redex": {"passes": []}})");
    ss >> cfg;
    Json::Value mp = Json::arrayValue;
    mp.resize(1);
    mp[0] = profiles;
    cfg["agg_method_stats_files"] = mp;
    cfg["agg_method_stats_ignore_split_methods"] = ignore_split_methods;
    ConfigFiles conf(cfg);
    auto& method_profiles = conf.get_method_profiles();
    // Both methods are created after the profiles are loaded, as a pass would.
    auto* split = DexMethod::make_method(cls + ".get$split$hot_cold$0$1:()V");
    auto* outlined = DexMethod::make_method(cls + ".$outlined$0$abcdef:()V");
    method_profiles.process_unresolved_lines();
    return std::make_pair(
        method_profiles.get_method_stat(method_profiles::COLD_START, split)
            .has_value(),
        method_profiles.get_method_stat(method_profiles::COLD_START, outlined)
            .has_value());
  };

  EXPECT_EQ(stats_after_creating_methods("LMatched;", false),
            std::make_pair(true, true));
  EXPECT_EQ(stats_after_creating_methods("LIgnored;", true),
            std::make_pair(false, true));
}

namespace {

DexClass* make_named(const std::string& name) {
  auto* type = DexType::make_type(name);
  ClassCreator cc(type);
  cc.set_super(type::java_lang_Object());
  return cc.create();
}

ConfigFiles make_config(const std::string& key, const std::string& path) {
  Json::Value json_cfg;
  std::istringstream temp_json("{\"redex\":{\"passes\":[]}}");
  temp_json >> json_cfg;
  json_cfg[key] = path;
  return ConfigFiles(json_cfg);
}

} // namespace

// An entry blocks the classes whose source name starts with it, matched by
// the deobfuscated name that survives a rename (else the current name), and
// the classes they were merged into.
TEST_F(ConfigFilesTest, halfnosis_block_list_name_entries) {
  auto path = write_temp_dead_class_file("com.x.Named\n");
  auto conf = make_config("halfnosis_block_list", path);
  auto* named = make_named("Lcom/x/Named;");
  auto* inner = make_named("Lcom/x/Named$1;");
  auto* other = make_named("Lcom/y/Other;");
  const auto& blocklist = conf.get_halfnosis_block_list();
  EXPECT_TRUE(blocklist.is_blocked(named));
  EXPECT_TRUE(blocklist.is_blocked(inner));
  EXPECT_FALSE(blocklist.is_blocked(other));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Named$2;"));
  EXPECT_FALSE(blocklist.is_blocked("Lcom/y/Other$1;"));
  // After a rename, by the class and by its new name.
  const auto* renamed = DexString::make_string("LX/2;");
  g_redex->set_type_name(named->get_type(), renamed);
  EXPECT_TRUE(blocklist.is_blocked(named));
  EXPECT_TRUE(blocklist.is_blocked("LX/2;"));
  // A class without a deobfuscated name, by its current name.
  auto* raw = make_named("Lcom/x/NamedRaw;");
  raw->set_deobfuscated_name("");
  ASSERT_TRUE(raw->get_deobfuscated_name_or_empty().empty());
  EXPECT_TRUE(blocklist.is_blocked(raw));
  // `holder` becomes blocked when it absorbs `inner`, even though the
  // blocklist was read before the merge.
  auto* holder = make_named("Lcom/y/Holder;");
  EXPECT_FALSE(blocklist.is_blocked(holder));
  stable_class_key::record_merge(holder->get_type(), inner);
  EXPECT_TRUE(blocklist.is_blocked(holder));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/y/Holder;"));
  // A survivor obfuscated before Redex that absorbed a blocked class is found
  // by its input name and by its later name.
  auto* merger = make_named("LX/m;");
  merger->set_deobfuscated_name("Lcom/y/Merger;");
  stable_class_key::record_merge(merger->get_type(), raw);
  const auto* merger_renamed = DexString::make_string("LX/3;");
  g_redex->set_type_name(merger->get_type(), merger_renamed);
  EXPECT_TRUE(blocklist.is_blocked("LX/m;"));
  EXPECT_TRUE(blocklist.is_blocked("LX/3;"));
  std::remove(path.c_str());
}

namespace {

// `Lcom/x/Outer$N;` classes with a `run()` that returns the constant `value`,
// numbered as javac numbers anonymous classes.
DexClass* make_numbered(const std::string& name, int value) {
  auto* type = DexType::make_type(name);
  ClassCreator cc(type);
  cc.set_super(type::java_lang_Object());
  auto* run = assembler::method_from_string(R"((method (public) ")" + name +
                                            R"(.run:()I"
        ((load-param-object v0) (const v1 )" +
                                            std::to_string(value) +
                                            R"() (return v1))))");
  cc.add_method(run);
  return cc.create();
}

std::string stable_name_of(const Scope& scope, const DexClass* cls) {
  return stable_class_key::compute_all(scope).at(cls).descriptor();
}

// The descriptor without `L` and `;`.
std::string bare(const std::string& descriptor) {
  return descriptor.substr(1, descriptor.size() - 2);
}

// `com/x/Outer$1` is unique; `$2` and `$3` are twins.
struct Program {
  DexClass* unique = make_numbered("Lcom/x/Outer$1;", 1);
  DexClass* twin1 = make_numbered("Lcom/x/Outer$2;", 2);
  DexClass* twin2 = make_numbered("Lcom/x/Outer$3;", 2);
  DexClass* named = make_named("Lcom/x/Named;");
  Scope scope{unique, twin1, twin2, named};
};

} // namespace

TEST_F(ConfigFilesTest, betamap_stable_name_rows) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto twins = stable_name_of(p.scope, p.twin1);
  auto unmatched =
      "Lcom/y/Other#" + bare(unique).substr(bare(unique).find('#') + 1) + ";";
  auto path = write_temp_dead_class_file(
      "com/x/Named.class\n" + bare(twins) + ".class\n" + bare(unique) +
      ".class\nDexEndMarker0.class\n" + bare(unmatched) + ".class\n" +
      bare(unique) + ".class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Named;", "Lcom/x/Outer$2;",
                                      "Lcom/x/Outer$3;", "Lcom/x/Outer$1;",
                                      "LDexEndMarker0;", "Lcom/x/Outer$1;"}));
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].first, "betamap");
  EXPECT_EQ(counts[0].second.rows, 4);
  EXPECT_EQ(counts[0].second.distinct, 3);
  EXPECT_EQ(counts[0].second.exact, 2);
  EXPECT_EQ(counts[0].second.unmatched, 1);
  EXPECT_EQ(counts[0].second.shared, 1);
  std::remove(path.c_str());
}

// A betamap row is a stable-name row exactly when `parse_descriptor` accepts
// the whole row (`is_stable_name_row`). A row that only looks like one, with
// `#` and 86 base32 characters, is a class name: a wrong kind letter, a 65th
// body bit, a prefix ending in `/`, an empty segment. A valid row resolves.
TEST_F(ConfigFilesTest, betamap_near_miss_rows_are_class_names) {
  Program p;
  auto unique = bare(stable_name_of(p.scope, p.unique));
  auto hash = unique.find('#');
  auto suffix = unique.substr(hash);
  auto bad_kind = unique;
  bad_kind[hash + 1 + stable_class_key::BODY_WIDTH] = 'z';
  auto wide_body = unique;
  wide_body[hash + 1] = 'z';
  std::vector<std::string> near_misses{bad_kind, wide_body, "a/Owner/" + suffix,
                                       "com//x/Outer" + suffix};
  std::string betamap;
  std::vector<std::string> expected;
  for (const auto& row : near_misses) {
    ASSERT_TRUE(stable_class_key::text_contains_stable_name(row)) << row;
    ASSERT_FALSE(
        stable_class_key::StableName::parse_descriptor("L" + row + ";"))
        << row;
    betamap += row + ".class\n";
    expected.push_back("L" + row + ";");
  }
  betamap += unique + ".class\n";
  expected.emplace_back("Lcom/x/Outer$1;");
  auto path = write_temp_dead_class_file(betamap);
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_coldstart_classes(), expected);
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].first, "betamap");
  EXPECT_EQ(counts[0].second.rows, 1);
  EXPECT_EQ(counts[0].second.exact, 1);
  EXPECT_EQ(counts[0].second.unmatched, 0);
  std::remove(path.c_str());
}

// Without a stable name in any list, and without `emit_stable_class_keys`,
// `compute_stable_names` computes none.
TEST_F(ConfigFilesTest, no_stable_names_without_stable_name_rows) {
  Program p;
  auto path = write_temp_dead_class_file("com/x/Outer$1.class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_TRUE(conf.get_stable_names().empty());
  EXPECT_EQ(conf.get_coldstart_classes(),
            std::vector<std::string>{"Lcom/x/Outer$1;"});
  EXPECT_TRUE(conf.take_unreported_stable_name_counts().empty());
  std::remove(path.c_str());
}

// A name row and a stable-name row for one class: element-wise maximum.
TEST_F(ConfigFilesTest, class_frequencies_stable_name_rows) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(
      "ColdStart Other\nLcom/x/Outer$1;,5 1\n" + unique + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& freqs = conf.get_class_frequencies();
  const auto* outer = DexString::make_string("Lcom/x/Outer$1;");
  EXPECT_EQ(freqs.at(outer), (std::vector<uint8_t>{5, 7}));
  std::remove(path.c_str());
}

// A class renamed before the frequencies are read: its name row keeps the
// name it lists; its stable-name row counts for its name now.
TEST_F(ConfigFilesTest, class_frequencies_of_a_renamed_class) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(
      "ColdStart Other\nLcom/x/Outer$1;,5 1\n" + unique + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto* renamed = DexString::make_string("LX/3;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  const auto& freqs = conf.get_class_frequencies();
  EXPECT_EQ(freqs.size(), 2);
  const auto* listed = DexString::make_string("Lcom/x/Outer$1;");
  ASSERT_NE(freqs.find(listed), freqs.end());
  EXPECT_EQ(freqs.at(listed), (std::vector<uint8_t>{5, 1}));
  ASSERT_NE(freqs.find(renamed), freqs.end());
  EXPECT_EQ(freqs.at(renamed), (std::vector<uint8_t>{3, 7}));
  std::remove(path.c_str());
}

// A class renamed between two reads: the second read has its stable-name
// row's frequencies under its name now.
TEST_F(ConfigFilesTest, class_frequencies_read_rename_read) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(
      "ColdStart Other\nLcom/x/Outer$1;,5 1\n" + unique + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto* listed = DexString::make_string("Lcom/x/Outer$1;");
  EXPECT_EQ(conf.get_class_frequencies().at(listed),
            (std::vector<uint8_t>{5, 7}));
  const auto* renamed = DexString::make_string("LX/5;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  const auto& freqs = conf.get_class_frequencies();
  EXPECT_EQ(freqs.size(), 2);
  ASSERT_NE(freqs.find(listed), freqs.end());
  EXPECT_EQ(freqs.at(listed), (std::vector<uint8_t>{5, 1}));
  ASSERT_NE(freqs.find(renamed), freqs.end());
  EXPECT_EQ(freqs.at(renamed), (std::vector<uint8_t>{3, 7}));
  std::remove(path.c_str());
}

// A ProGuard map can restore a literal Kotlin name such as `Feed#x`. Its `#x`
// lacks the suffix pattern, so it stays a name row and no stable names are
// computed.
TEST_F(ConfigFilesTest, class_frequencies_name_with_a_hash) {
  Program p;
  auto path =
      write_temp_dead_class_file("ColdStart Other\nLcom/x/Feed#x;,5 1\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  EXPECT_FALSE(conf.stable_names_computed());
  conf.load(p.scope);
  const auto& freqs = conf.get_class_frequencies();
  ASSERT_EQ(freqs.size(), 1);
  EXPECT_EQ(freqs.at(DexString::make_string("Lcom/x/Feed#x;")),
            (std::vector<uint8_t>{5, 1}));
  std::remove(path.c_str());
}

// Name rows for a renamed class's old and new names stay two entries.
TEST_F(ConfigFilesTest, class_frequencies_name_rows_of_a_renamed_class) {
  Program p;
  auto path = write_temp_dead_class_file(
      "ColdStart Other\nLcom/x/Outer$1;,5 1\nLX/4;,3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.load(p.scope);
  const auto* renamed = DexString::make_string("LX/4;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  const auto& freqs = conf.get_class_frequencies();
  EXPECT_EQ(freqs.size(), 2);
  EXPECT_EQ(freqs.at(DexString::make_string("Lcom/x/Outer$1;")),
            (std::vector<uint8_t>{5, 1}));
  EXPECT_EQ(freqs.at(renamed), (std::vector<uint8_t>{3, 7}));
  std::remove(path.c_str());
}

// Two classes with one mapped name and one stable name come in input dex-name
// order, even when a pass renamed the first before the list was read: the index
// is built when the names are computed.
TEST_F(ConfigFilesTest, twins_resolve_in_input_order_after_a_rename) {
  auto* first = make_numbered("Lcom/x/a;", 2);
  first->set_deobfuscated_name("Lcom/x/Outer$2;");
  auto* second = make_numbered("Lcom/x/b;", 2);
  second->set_deobfuscated_name("Lcom/x/Outer$2;");
  Scope scope{first, second};
  auto row = stable_name_of(scope, first);
  ASSERT_EQ(row, stable_name_of(scope, second));
  auto path = write_temp_dead_class_file("ColdStart Other\n" + row + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(scope);
  const auto* renamed = DexString::make_string("Lcom/x/z;");
  g_redex->set_type_name(first->get_type(), renamed);
  auto resolutions = conf.resolve_stable_names(
      "twins", {row}, stable_class_key::ResolveMode::ALL_STEPS);
  EXPECT_EQ(resolutions.at(row).classes,
            (std::vector<const DexClass*>{first, second}));
  std::remove(path.c_str());
}

// An empty list resolves to nothing and records no counts.
TEST_F(ConfigFilesTest, resolve_no_stable_name_rows) {
  Program p;
  auto conf = make_config("class_frequencies", "");
  conf.compute_stable_names(p.scope);
  EXPECT_TRUE(conf.resolve_stable_names(
                      "empty", {}, stable_class_key::ResolveMode::ALL_STEPS)
                  .empty());
  EXPECT_TRUE(conf.take_unreported_stable_name_counts().empty());
}

// The dead-class list creates an entry for a stable-name row only when the
// exact step gives a single class: neither a twin set nor a row whose class's
// body hash changed creates one.
TEST_F(ConfigFilesTest, dead_class_list_stable_name_rows) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto twins = stable_name_of(p.scope, p.twin1);
  auto* edited = make_numbered("Lcom/x/Outer$9;", 9);
  Scope other{edited};
  auto edited_name = stable_name_of(other, edited);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto path = write_temp_dead_class_file(
      bare(unique) + "\t7\t1\t0\t0\t1\n" + bare(twins) + "\t8\n" +
      bare(edited_name) + "\t9\n" + "com.x.Named\t5\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), 2);
  ASSERT_NE(dead.find("Lcom/x/Outer$1;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Outer$1;").sampled, 7);
  EXPECT_EQ(dead.at("Lcom/x/Outer$1;").unsampled, 1);
  EXPECT_EQ(dead.at("Lcom/x/Named;").sampled, 5);
  std::remove(path.c_str());
}

// A stable-name entry blocks exactly the classes of its exact match, twins
// included; a name entry keeps blocking by prefix.
TEST_F(ConfigFilesTest, halfnosis_block_list_stable_name_entries) {
  Program p;
  auto* ten = make_numbered("Lcom/x/Outer$10;", 10);
  auto* twenty = make_numbered("Lcom/x/Outer$20;", 20);
  p.scope.push_back(ten);
  p.scope.push_back(twenty);
  auto twins = stable_name_of(p.scope, p.twin1);
  std::replace(twins.begin(), twins.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(twins) + "\ncom.x.Named\n");
  auto conf = make_config("halfnosis_block_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& blocklist = conf.get_halfnosis_block_list();
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Outer$2;"));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Outer$3;"));
  EXPECT_FALSE(blocklist.is_blocked("Lcom/x/Outer$1;"));
  EXPECT_FALSE(blocklist.is_blocked("Lcom/x/Outer$10;"));
  // `com.x.Outer$2` as a prefix would block it.
  EXPECT_FALSE(blocklist.is_blocked(twenty));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Named;"));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Named$1;"));
  // A blocked class without a deobfuscated name has its own name as its
  // source name, never "".
  p.twin1->set_deobfuscated_name("");
  ASSERT_TRUE(p.twin1->get_deobfuscated_name_or_empty().empty());
  EXPECT_FALSE(blocklist.is_blocked(""));
  std::remove(path.c_str());
}

// An entry with a `#` that is not a whole stable name, such as a comment, stays
// a prefix, which blocks no class here; it is not counted as a stable-name
// entry.
TEST_F(ConfigFilesTest, halfnosis_block_list_comment_is_a_prefix) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  std::replace(twins.begin(), twins.end(), '/', '.');
  auto path =
      write_temp_dead_class_file("# keep in place\n" + bare(twins) + "\n");
  auto conf = make_config("halfnosis_block_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& blocklist = conf.get_halfnosis_block_list();
  EXPECT_EQ(blocklist.prefixes, std::vector<std::string>{"# keep in place"});
  EXPECT_TRUE(blocklist.is_blocked(p.twin1));
  EXPECT_FALSE(blocklist.is_blocked(p.named));
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.rows, 1);
  EXPECT_EQ(counts[0].second.unmatched, 0);
  std::remove(path.c_str());
}

// A resolved row adds its classes at its position, as if the list named them
// there; `Outer$3` appears twice because a name row and the stable-name row
// both name it.
TEST_F(ConfigFilesTest, class_lists_stable_name_rows) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto path = write_temp_dead_class_file("{\"a\": [\"Lcom/x/Outer$3;\", \"" +
                                         twins + "\", \"Lcom/x/Named;\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_list("a"),
            (std::vector<std::string>{"Lcom/x/Outer$3;", "Lcom/x/Outer$2;",
                                      "Lcom/x/Outer$3;", "Lcom/x/Named;"}));
  std::remove(path.c_str());
}

// Class lists resolve apart. List `a` has the exact stable name of `Site$1`;
// list `b` has an edited one whose only candidate is `Site$1`. Both find
// `Site$1`; resolved together, `a`'s exact match would claim it.
TEST_F(ConfigFilesTest, class_lists_resolve_apart) {
  auto* site = make_numbered("Lcom/s/Site$1;", 5);
  Scope scope{site};
  auto exact = stable_name_of(scope, site);
  auto edited = exact;
  auto body = edited.find('#') + 2;
  edited[body] = edited[body] == 'b' ? 'c' : 'b';
  auto path = write_temp_dead_class_file("{\"a\": [\"" + exact +
                                         "\"], \"b\": [\"" + edited + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(scope);
  conf.load(scope);
  EXPECT_EQ(conf.get_class_list("a"),
            std::vector<std::string>{"Lcom/s/Site$1;"});
  EXPECT_EQ(conf.get_class_list("b"),
            std::vector<std::string>{"Lcom/s/Site$1;"});
  std::remove(path.c_str());
}

// The class list `secondary_dex_head.list` is the betamap: a list of that
// name in the file is not read, so its rows are neither resolved nor counted.
TEST_F(ConfigFilesTest, class_lists_betamap_name_is_not_read) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file("{\"secondary_dex_head.list\": [\"" +
                                         unique + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_TRUE(conf.get_class_list("secondary_dex_head.list").empty());
  EXPECT_TRUE(conf.take_unreported_stable_name_counts().empty());
  std::remove(path.c_str());
}

// A preprocessed baseline profile's class lines may name a class by its stable
// name: the profile gets every class still in scope that the line matches, and
// a stable-name line that matches nothing adds no class and is counted.
TEST_F(ConfigFilesTest, baseline_profile_stable_name_rows) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto unique = stable_name_of(p.scope, p.unique);
  auto unmatched =
      "Lcom/y/Other#" + bare(unique).substr(bare(unique).find('#') + 1) + ";";
  auto tmp_dir = redex::make_tmp_dir("baseline_profile_test_%%%%%%%%");
  std::string dir = tmp_dir.path;
  std::string path = dir + "/default-baseline-profile.txt";
  {
    std::ofstream out(path);
    out << "Lcom/x/Named;\n"
        << twins << "\n"
        << unmatched << "\nLcom/x/Gone; # note\n"
        << unique.substr(0, unique.size() - 1) << "\n";
  }
  Json::Value json_cfg;
  std::istringstream temp_json("{\"redex\":{\"passes\":[]}}");
  temp_json >> json_cfg;
  json_cfg["preprocessed_baseline_profile_directory"] = dir;
  json_cfg["baseline_profile"]["default"] = Json::objectValue;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);

  baseline_profiles::BaselineProfile profile;
  profile.load_classes(p.scope, conf, "default");
  UnorderedSet<const DexClass*> expected{p.named, p.twin1, p.twin2};
  EXPECT_EQ(profile.classes, expected);
  // An unresolved stable-name line is dropped; any other line starting with `L`
  // that names no class, such as a name followed by a comment or a stable name
  // without its `;`, stays unmatched text.
  UnorderedSet<std::string> unmatched_lines{
      "Lcom/x/Gone; # note", unique.substr(0, unique.size() - 1)};
  EXPECT_EQ(profile.unmatched_classes, unmatched_lines);
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].first, "baseline_profile.default");
  EXPECT_EQ(counts[0].second.rows, 2);
  EXPECT_EQ(counts[0].second.exact, 1);
  EXPECT_EQ(counts[0].second.unmatched, 1);

  // The first twin, merged into `Shape`, gives `Shape`; the second, removed
  // from the scope, gives nothing.
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.twin1);
  Scope after{p.unique, p.named, shape};
  baseline_profiles::BaselineProfile later;
  later.load_classes(after, conf, "default");
  UnorderedSet<const DexClass*> expected_later{p.named, shape};
  EXPECT_EQ(later.classes, expected_later);
}

// After a merge is recorded, a stable-name row of a betamap read before it
// gives the class it was merged into; a name row keeps its text.
TEST_F(ConfigFilesTest, betamap_stable_name_rows_after_a_merge) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(
      bare(unique) + ".class\ncom/x/Outer$1.class\ncom/x/Named.class\n" +
      bare(unique) + ".class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Outer$1;", "Lcom/x/Outer$1;",
                                      "Lcom/x/Named;", "Lcom/x/Outer$1;"}));
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.unique);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Shape;", "Lcom/x/Outer$1;",
                                      "Lcom/x/Named;", "Lcom/x/Shape;"}));
  std::remove(path.c_str());
}

// A pass that writes back the betamap with an extra class before a merge keeps
// its stable-name rows: after the merge, the merged class's row gives the class
// it was merged into, which takes the row's InterDex group.
TEST_F(ConfigFilesTest, betamap_update_keeps_stable_name_rows) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(
      bare(unique) + ".class\ncom/x/Named.class\nDexEndMarker0.class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  auto updated = conf.get_coldstart_classes();
  ASSERT_EQ(updated,
            (std::vector<std::string>{"Lcom/x/Outer$1;", "Lcom/x/Named;",
                                      "LDexEndMarker0;"}));
  auto* holder = make_named("Lcom/x/Holder;");
  updated.emplace_back("Lcom/x/Holder;");
  conf.update_coldstart_classes(std::move(updated));
  // Group 0 ends at the marker; the last class starts a group of its own.
  EXPECT_EQ(conf.get_cls_interdex_groups().at(p.unique->get_type()), 0);
  EXPECT_EQ(conf.get_cls_interdex_groups().at(holder->get_type()), 2);
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.unique);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Shape;", "Lcom/x/Named;",
                                      "LDexEndMarker0;", "Lcom/x/Holder;"}));
  EXPECT_EQ(conf.get_cls_interdex_groups().at(shape->get_type()), 0);
  EXPECT_EQ(conf.get_cls_interdex_groups().at(holder->get_type()), 2);
  std::remove(path.c_str());
}

// A stable-name row is a whole stable name, in any of the three forms; a
// pattern that merely contains `#` or a stable name is not one.
TEST_F(ConfigFilesTest, class_list_stable_name_rows_are_whole_names) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto dotted = bare(twins);
  std::replace(dotted.begin(), dotted.end(), '/', '.');
  EXPECT_TRUE(ConfigFiles::is_stable_name_row(twins));
  EXPECT_TRUE(ConfigFiles::is_stable_name_row(bare(twins)));
  EXPECT_TRUE(ConfigFiles::is_stable_name_row(dotted));
  EXPECT_FALSE(ConfigFiles::is_stable_name_row("Lcom/x/[^#]+;"));
  EXPECT_FALSE(ConfigFiles::is_stable_name_row("Lcom/x/(Named|" +
                                               bare(twins).substr(6) + ");"));
  EXPECT_FALSE(ConfigFiles::is_stable_name_row("Lcom/x/Named;|Lcom/x/" +
                                               bare(twins).substr(6) + ";"));
  EXPECT_FALSE(ConfigFiles::is_stable_name_row("Lcom/x/Named;"));
  auto path = write_temp_dead_class_file("{\"a\": [\"Lcom/x/[^#]+;\", \"" +
                                         twins + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_list_stable_row_types("a").size(), 2);
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.rows, 1);
  std::remove(path.c_str());
}

// The stable-name rows of a pattern list give their classes' types at the time
// of the call: after the first twin merges into `Shape`, `Shape` and the second
// twin.
TEST_F(ConfigFilesTest, class_list_stable_row_types_after_a_merge) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto path = write_temp_dead_class_file("{\"a\": [\"Lcom/x/Named;\", \"" +
                                         twins + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  UnorderedSet<const DexType*> before{p.twin1->get_type(), p.twin2->get_type()};
  EXPECT_EQ(conf.get_class_list_stable_row_types("a"), before);
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.twin1);
  UnorderedSet<const DexType*> after{shape->get_type(), p.twin2->get_type()};
  EXPECT_EQ(conf.get_class_list_stable_row_types("a"), after);
  std::remove(path.c_str());
}

// After a matched class is merged, the next read gives its frequencies to the
// merger.
TEST_F(ConfigFilesTest, class_frequencies_after_a_merge) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path =
      write_temp_dead_class_file("ColdStart Other\n" + unique + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_frequencies().size(), 1);
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.unique);
  const auto& freqs = conf.get_class_frequencies();
  const auto* shape_name = DexString::make_string("Lcom/x/Shape;");
  EXPECT_EQ(freqs.at(shape_name), (std::vector<uint8_t>{3, 7}));
  EXPECT_EQ(conf.get_class_frequency_row_count(), 1);
  std::remove(path.c_str());
}

// A class that several rows name is listed at each of them, for stable-name
// rows as for name rows, so a reader of one range of the betamap, such as the
// classes between two markers, finds it there too.
TEST_F(ConfigFilesTest, betamap_rows_of_one_class_each_list_it) {
  Program p;
  auto s = bare(stable_name_of(p.scope, p.unique)) + ".class\n";
  auto x = std::string("com/x/Outer$1.class\n");
  auto read = [&](const std::string& betamap) {
    auto path = write_temp_dead_class_file(betamap);
    auto conf = make_config("coldstart_classes", path);
    conf.parse_global_config();
    conf.compute_stable_names(p.scope);
    conf.load(p.scope);
    auto names = conf.get_coldstart_classes();
    std::remove(path.c_str());
    return names;
  };
  std::vector<std::string> x3(3, "Lcom/x/Outer$1;");
  EXPECT_EQ(read(x + s + x), x3);
  EXPECT_EQ(read(x + x + s), x3);
  EXPECT_EQ(read(x + x + x), x3);
  EXPECT_EQ(read(s + "Start.class\n" + s + "End.class\n"),
            (std::vector<std::string>{"Lcom/x/Outer$1;", "LStart;",
                                      "Lcom/x/Outer$1;", "LEnd;"}));
}

// An empty list from a pass is the betamap's new value, not a reason to read
// the file again.
TEST_F(ConfigFilesTest, betamap_update_to_empty_stays_empty) {
  Program p;
  auto path = write_temp_dead_class_file("com/x/Named.class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.load(p.scope);
  EXPECT_EQ(conf.get_coldstart_classes(),
            std::vector<std::string>{"Lcom/x/Named;"});
  conf.update_coldstart_classes({});
  EXPECT_TRUE(conf.get_coldstart_classes().empty());
  std::remove(path.c_str());
}

// A betamap marker: an empty marker matches nothing; a marker whose class
// absorbed a stable-name row's class, and that no row names, is found at its
// current name.
TEST_F(ConfigFilesTest, betamap_markers) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file(bare(unique) + ".class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.find_coldstart_marker(""), std::nullopt);
  EXPECT_EQ(conf.find_coldstart_marker("Lcom/x/Outer$1;"), 0u);
  stable_class_key::record_merge(p.named->get_type(), p.unique);
  EXPECT_EQ(conf.get_coldstart_classes(),
            std::vector<std::string>{"Lcom/x/Named;"});
  EXPECT_EQ(conf.find_coldstart_marker("Lcom/x/Named;"), 0u);
  EXPECT_EQ(conf.find_coldstart_marker("Lcom/x/Outer$1;"), 0u);
  std::remove(path.c_str());
}

// An input class whose source name ends in `relocated`, such as javac's
// `Outer$1$relocated` for `new Object() { class relocated {} }`: its name row
// ends in `$relocated` and is skipped; its stable-name row ends in its 86
// characters and is used.
TEST_F(ConfigFilesTest, dead_class_list_input_class_named_relocated) {
  Program p;
  auto* inner = make_numbered("Lcom/x/Outer$5$relocated;", 5);
  p.scope.push_back(inner);
  auto key = stable_name_of(p.scope, inner);
  std::replace(key.begin(), key.end(), '/', '.');
  auto path = write_temp_dead_class_file("com.x.Outer$5$relocated\t1\n" +
                                         bare(key) + "\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), 1);
  ASSERT_NE(dead.find("Lcom/x/Outer$5$relocated;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Outer$5$relocated;").sampled, 0);
  std::remove(path.c_str());
}

// Dead-class rows: a relocated stable-name row is not used, like a relocated
// name row; a stable-name row creates no entry for a class that absorbed
// another; when a name row and a stable-name row name one class, the evidence
// that it runs wins.
TEST_F(ConfigFilesTest, dead_class_list_stable_name_safety) {
  Program p;
  auto* absorber = make_numbered("Lcom/x/Outer$4;", 4);
  auto* absorbed = make_named("Lcom/x/Absorbed;");
  p.scope.push_back(absorber);
  p.scope.push_back(absorbed);
  auto unique = stable_name_of(p.scope, p.unique);
  auto absorber_name = stable_name_of(p.scope, absorber);
  std::replace(unique.begin(), unique.end(), '/', '.');
  std::replace(absorber_name.begin(), absorber_name.end(), '/', '.');
  auto path = write_temp_dead_class_file(
      "com.x.Outer$1\t0\n" + bare(unique) + "\t40\n" + bare(absorber_name) +
      "\t0\n" + bare(absorber_name) + "$relocated\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  stable_class_key::record_merge(absorber->get_type(), absorbed);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), 1);
  ASSERT_NE(dead.find("Lcom/x/Outer$1;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Outer$1;").sampled, 40);
  // The relocated row is not even resolved.
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.rows, 2);
  std::remove(path.c_str());
}

// A single class that a pass merged into another before the list is read
// gets no entry by stable name, and neither does its merger.
TEST_F(ConfigFilesTest, dead_class_list_stable_name_of_a_merged_class) {
  Program p;
  auto* merged = make_numbered("Lcom/x/Outer$5;", 5);
  p.scope.push_back(merged);
  auto name = stable_name_of(p.scope, merged);
  std::replace(name.begin(), name.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(name) + "\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  auto* merger = make_named("Lcom/x/Merger;");
  stable_class_key::record_merge(merger->get_type(), merged);
  conf.load(p.scope);
  EXPECT_TRUE(conf.get_dead_class_list().empty());
  std::remove(path.c_str());
}

// A name row with a known modification time and a stable-name row with an
// unknown time and no counted modifications name one class: the combined entry
// keeps the stable-name row's protection (count 0, time unknown).
TEST_F(ConfigFilesTest, dead_class_list_combined_rows_keep_protection) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto path =
      write_temp_dead_class_file("com.x.Outer$1\t0\t0\t0\t1\t99999999\n" +
                                 bare(unique) + "\t0\t0\t0\t0\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& row = conf.get_dead_class_list().at("Lcom/x/Outer$1;");
  EXPECT_EQ(row.last_modified_count, 0);
  EXPECT_EQ(row.seconds_since_last_modified, 0);
  std::remove(path.c_str());
}

// A stable-name row follows its class: after a rename its counts are under the
// new name; after a merge that entry is gone and the counts are on the merger's
// existing entry.
TEST_F(ConfigFilesTest, dead_class_list_follows_renames_and_merges) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto* merger = make_named("Lcom/x/DeadMerger;");
  auto path =
      write_temp_dead_class_file(bare(unique) + "\t40\ncom.x.DeadMerger\t1\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_dead_class_list().at("Lcom/x/Outer$1;").sampled, 40);
  g_redex->set_type_name(p.unique->get_type(), DexString::make_string("LX/8;"));
  {
    const auto& dead = conf.get_dead_class_list();
    EXPECT_EQ(dead.count("Lcom/x/Outer$1;"), 0);
    ASSERT_NE(dead.find("LX/8;"), dead.end());
    EXPECT_EQ(dead.at("LX/8;").sampled, 40);
  }
  stable_class_key::record_merge(merger->get_type(), p.unique);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.count("LX/8;"), 0);
  EXPECT_EQ(dead.at("Lcom/x/DeadMerger;").sampled, 40);
  std::remove(path.c_str());
}

// A class with a hot name row and a cold stable-name row has one entry with
// the hot counts, whether it is renamed before the first read or between two.
void check_rename_keeps_one_entry(bool read_before_rename) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto path = write_temp_dead_class_file("com.x.Outer$1\t40\n" + bare(unique) +
                                         "\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  if (read_before_rename) {
    EXPECT_EQ(conf.get_dead_class_list().at("Lcom/x/Outer$1;").sampled, 40);
  }
  g_redex->set_type_name(p.unique->get_type(), DexString::make_string("LX/9;"));
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.count("Lcom/x/Outer$1;"), 0);
  ASSERT_NE(dead.find("LX/9;"), dead.end());
  EXPECT_EQ(dead.at("LX/9;").sampled, 40);
  std::remove(path.c_str());
}

TEST_F(ConfigFilesTest, dead_class_list_rename_before_reading) {
  check_rename_keeps_one_entry(false);
}

TEST_F(ConfigFilesTest, dead_class_list_rename_between_reads) {
  check_rename_keeps_one_entry(true);
}

// After a rename, even one after the betamap was read, a name row keeps its
// text and a stable-name row gives the class's new name. Once a pass writes the
// betamap back, both names keep tracking the class.
TEST_F(ConfigFilesTest, betamap_rows_of_a_renamed_class_follow_it) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file("com/x/Outer$1.class\n" +
                                         bare(unique) + ".class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Outer$1;", "Lcom/x/Outer$1;"}));
  const auto* renamed = DexString::make_string("LX/0;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  auto after_rename = conf.get_coldstart_classes();
  EXPECT_EQ(after_rename,
            (std::vector<std::string>{"Lcom/x/Outer$1;", "LX/0;"}));
  // The pass writes the list back: the earlier name still finds the class, so
  // it tracks the class like the current name, and a later merge of the renamed
  // class gives the class it was merged into.
  conf.update_coldstart_classes(std::move(after_rename));
  auto* holder = make_named("Lcom/x/Holder;");
  stable_class_key::record_merge(holder->get_type(), p.unique);
  EXPECT_EQ(conf.get_coldstart_classes(),
            (std::vector<std::string>{"Lcom/x/Holder;", "Lcom/x/Holder;"}));
  std::remove(path.c_str());
}

// Two stable-name rows with the same text: the later one wins, as for two
// name rows. Every row counts in `rows`, each distinct row once in the steps.
TEST_F(ConfigFilesTest, class_frequencies_repeated_stable_name_row) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file("ColdStart Other\n" + unique +
                                         ",9 1\n" + unique + ",2 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& freqs = conf.get_class_frequencies();
  const auto* outer = DexString::make_string("Lcom/x/Outer$1;");
  EXPECT_EQ(freqs.at(outer), (std::vector<uint8_t>{2, 7}));
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].first, "class_frequencies");
  EXPECT_EQ(counts[0].second.rows, 2);
  EXPECT_EQ(counts[0].second.distinct, 1);
  EXPECT_EQ(counts[0].second.exact, 1);
  std::remove(path.c_str());
}

// Rows that all resolve to nothing leave the map empty, but the file still
// has rows.
TEST_F(ConfigFilesTest, class_frequencies_all_unmatched) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto unmatched = "Lcom/y/Other" + unique.substr(unique.find('#'));
  auto path =
      write_temp_dead_class_file("ColdStart Other\n" + unmatched + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_TRUE(conf.get_class_frequencies().empty());
  EXPECT_EQ(conf.get_class_frequency_row_count(), 1);
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.unmatched, 1);
  std::remove(path.c_str());
}

// A class-frequency row is a stable-name row exactly when its class field is a
// whole stable name (`is_stable_name_row`, also without `L` and `;`). A field
// that only looks like one, with `#` and 86 base32 characters, names a class:
// a wrong kind letter, a 65th body bit, a prefix ending in `/`, an empty
// segment. Valid rows resolve.
TEST_F(ConfigFilesTest, class_frequencies_near_miss_rows_are_class_names) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto hash = unique.find('#');
  auto suffix = unique.substr(hash, unique.size() - hash - 1);
  auto bad_kind = unique;
  bad_kind[hash + 1 + stable_class_key::BODY_WIDTH] = 'z';
  auto wide_body = unique;
  wide_body[hash + 1] = 'z';
  std::vector<std::string> near_misses{bad_kind, wide_body,
                                       "La/Owner/" + suffix + ";",
                                       "Lcom//x/Outer" + suffix + ";"};
  std::string file = "ColdStart Other\n";
  for (const auto& row : near_misses) {
    ASSERT_TRUE(stable_class_key::text_contains_stable_name(row)) << row;
    ASSERT_FALSE(stable_class_key::StableName::parse_descriptor(row)) << row;
    file += row + ",4 4\n";
  }
  file += unique + ",3 7\n" + unique.substr(1, unique.size() - 2) + ",5 1\n";
  auto path = write_temp_dead_class_file(file);
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& freqs = conf.get_class_frequencies();
  EXPECT_EQ(freqs.size(), near_misses.size() + 1);
  for (const auto& row : near_misses) {
    const auto* name = DexString::make_string(row);
    ASSERT_EQ(freqs.count(name), 1u) << row;
    EXPECT_EQ(freqs.at(name), (std::vector<uint8_t>{4, 4})) << row;
  }
  // The bare spelling is the same stable name as the descriptor; the later row
  // wins, as for two rows with the same text.
  EXPECT_EQ(freqs.at(DexString::make_string("Lcom/x/Outer$1;")),
            (std::vector<uint8_t>{5, 1}));
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.rows, 2);
  EXPECT_EQ(counts[0].second.distinct, 1);
  EXPECT_EQ(counts[0].second.exact, 1);
  EXPECT_EQ(counts[0].second.unmatched, 0);
  std::remove(path.c_str());
}

// A list with a stable-name row needs stable names, also in a run that writes
// no output dexes and so no key file.
TEST_F(ConfigFilesTest, stable_names_for_list_rows_without_emission) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path =
      write_temp_dead_class_file("ColdStart Other\n" + unique + ",3 7\n");
  Json::Value json_cfg;
  json_cfg["class_frequencies"] = path;
  json_cfg["emit_stable_class_keys"] = true;
  json_cfg["preserve_input_dexes"] = true;
  ConfigFiles conf(json_cfg);
  conf.parse_global_config();
  EXPECT_FALSE(conf.emit_stable_class_keys());
  conf.compute_stable_names(p.scope);
  EXPECT_TRUE(conf.stable_names_computed());
  std::remove(path.c_str());
}

// Without computed stable names, as in redex-opt, a stable-name row matches
// nothing and is counted.
TEST_F(ConfigFilesTest, class_frequencies_without_computed_names) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path =
      write_temp_dead_class_file("ColdStart Other\n" + unique + ",3 7\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.load(p.scope);
  EXPECT_FALSE(conf.stable_names_computed());
  EXPECT_TRUE(conf.get_class_frequencies().empty());
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.unmatched, 1);
  std::remove(path.c_str());
}

// A class-lists file is read as JSON, so a stable name whose `#` is written
// `\u0023` counts, and makes Redex compute stable names even when it is the
// file's only one.
TEST_F(ConfigFilesTest, class_lists_escaped_stable_name_row) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto escaped = unique;
  escaped.replace(escaped.find('#'), 1, "\\u0023");
  auto path = write_temp_dead_class_file("{\"a\": [\"" + escaped + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  EXPECT_TRUE(conf.stable_names_computed());
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_list("a"),
            std::vector<std::string>{"Lcom/x/Outer$1;"});
  std::remove(path.c_str());
}

// The scan for stable names ignores a class-lists file that is missing or
// not valid JSON; only a pass that reads the lists reports it.
TEST_F(ConfigFilesTest, class_lists_unreadable_when_looking_for_stable_names) {
  Program p;
  auto conf = make_config("class_lists", "/nonexistent/class_lists.json");
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  EXPECT_FALSE(conf.stable_names_computed());
  auto path = write_temp_dead_class_file("{\"a\": [");
  auto malformed = make_config("class_lists", path);
  malformed.parse_global_config();
  malformed.compute_stable_names(p.scope);
  EXPECT_FALSE(malformed.stable_names_computed());
  std::remove(path.c_str());
}

// A list of patterns leaves out its stable-name rows and returns every other
// row as the file has it.
TEST_F(ConfigFilesTest, class_list_patterns_leave_out_stable_name_rows) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto path = write_temp_dead_class_file("{\"a\": [\"Lcom/x/[^#]+;\", \"" +
                                         twins + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_list_patterns("a"),
            std::vector<std::string>{"Lcom/x/[^#]+;"});
  std::remove(path.c_str());
}

// A stable-name row and a name row of one class form one entry, also when a
// pass renamed the class before the list is read. A twins row with a high count
// strengthens a twin's entry and the entry of the class that absorbed the other
// twin.
TEST_F(ConfigFilesTest, dead_class_list_rows_of_one_class) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto twins = stable_name_of(p.scope, p.twin1);
  std::replace(unique.begin(), unique.end(), '/', '.');
  std::replace(twins.begin(), twins.end(), '/', '.');
  auto path = write_temp_dead_class_file(
      "com.x.Outer$1\t0\nX.1\t40\n" + bare(unique) + "\t0\ncom.x.Outer$2\t0\n" +
      bare(twins) + "\t500\ncom.x.Shape\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  const auto* renamed = DexString::make_string("LX/1;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  auto* shape = make_named("Lcom/x/Shape;");
  stable_class_key::record_merge(shape->get_type(), p.twin2);
  conf.load(p.scope);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), 3);
  // One entry, under the name the class has now, with the evidence that it
  // runs from its earlier and its current name.
  ASSERT_NE(dead.find("LX/1;"), dead.end());
  EXPECT_EQ(dead.at("LX/1;").sampled, 40);
  ASSERT_NE(dead.find("Lcom/x/Outer$2;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Outer$2;").sampled, 500);
  // `Shape` already has a literal entry. It inherits the twin row's count of
  // 500.
  ASSERT_NE(dead.find("Lcom/x/Shape;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Shape;").sampled, 500);
  std::remove(path.c_str());
}

// An empty class list counts as absent; a list whose stable-name rows all match
// nothing is present and empty.
TEST_F(ConfigFilesTest, empty_class_list_is_no_list) {
  Program p;
  auto twins = stable_name_of(p.scope, p.twin1);
  auto missing = "Lcom/y/Other" + twins.substr(twins.find('#'));
  auto path = write_temp_dead_class_file("{\"empty\": [], \"missing\": [\"" +
                                         missing + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_FALSE(conf.has_class_list("empty"));
  EXPECT_TRUE(conf.has_class_list("missing"));
  EXPECT_TRUE(conf.get_class_list("missing").empty());
  EXPECT_EQ(conf.get_class_list_row_count("missing"), 1u);
  std::remove(path.c_str());
}

// A class list's stable-name row follows its class into a merge and through
// a rename after the lists were first read.
TEST_F(ConfigFilesTest, class_list_follows_merges_and_renames) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto path = write_temp_dead_class_file("{\"a\": [\"" + unique + "\"]}");
  auto conf = make_config("class_lists", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  EXPECT_EQ(conf.get_class_list("a"),
            std::vector<std::string>{"Lcom/x/Outer$1;"});
  g_redex->set_type_name(p.unique->get_type(), DexString::make_string("LX/7;"));
  EXPECT_EQ(conf.get_class_list("a"), std::vector<std::string>{"LX/7;"});
  auto* merger = make_named("Lcom/x/ListMerger;");
  stable_class_key::record_merge(merger->get_type(), p.unique);
  EXPECT_EQ(conf.get_class_list("a"),
            std::vector<std::string>{"Lcom/x/ListMerger;"});
  std::remove(path.c_str());
}

// A blocklist read before a merge blocks the merger of a blocked class.
TEST_F(ConfigFilesTest, halfnosis_block_list_after_a_merge) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(unique) + "\n");
  auto conf = make_config("halfnosis_block_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& blocklist = conf.get_halfnosis_block_list();
  auto* shape = make_named("Lcom/x/Shape;");
  EXPECT_FALSE(blocklist.is_blocked(shape));
  stable_class_key::record_merge(shape->get_type(), p.unique);
  EXPECT_TRUE(blocklist.is_blocked(shape));
  EXPECT_TRUE(blocklist.is_blocked(p.unique));
  EXPECT_FALSE(blocklist.is_blocked(p.twin1));
  std::remove(path.c_str());
}

// The scan finds no stable name in `# generated`, so no names are computed.
TEST_F(ConfigFilesTest, comment_is_no_stable_name) {
  Program p;
  EXPECT_FALSE(stable_class_key::text_contains_stable_name("# generated"));
  auto unique = stable_name_of(p.scope, p.unique);
  auto bare = unique.substr(1, unique.size() - 2);
  EXPECT_TRUE(stable_class_key::text_contains_stable_name(bare));
  EXPECT_TRUE(stable_class_key::text_contains_stable_name(bare + ".class"));
  EXPECT_FALSE(stable_class_key::text_contains_stable_name(bare + "a.class"));
  // A `#` after a space counts too, though `parse_descriptor` rejects that
  // prefix: these assertions test the scan, not how the frequency reader treats
  // the field.
  auto spaced = "Lcom/x/Outer$old #" + unique.substr(unique.find('#') + 1);
  EXPECT_FALSE(
      stable_class_key::StableName::parse_descriptor(spaced).has_value());
  EXPECT_TRUE(stable_class_key::text_contains_stable_name(spaced + ",3 7"));
  auto path = write_temp_dead_class_file(
      "ColdStart Other\n# generated\nLcom/x/Outer$1;,5 1\n");
  auto conf = make_config("class_frequencies", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  EXPECT_FALSE(conf.stable_names_computed());
  std::remove(path.c_str());
}

// A stable name in a list a pass reads from an annotation (a preload method's
// literal list) is enough for names to be computed.
TEST_F(ConfigFilesTest, annotation_stable_name_computes_names) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  // A method's annotation with an array of strings, the shape of an annotation
  // that lists classes.
  auto* preload = assembler::method_from_string(
      R"((method (public static) "Lcom/x/Host;.preload:()V" ((return-void))))");
  preload->set_access(preload->get_access() | ACC_SYNTHETIC);
  auto values = std::make_unique<DexEncodedValueArray::Storage>();
  values->push_back(std::make_unique<DexEncodedValueString>(
      DexString::make_string("Lcom/x/Named;")));
  values->push_back(
      std::make_unique<DexEncodedValueString>(DexString::make_string(unique)));
  auto anno = std::make_unique<DexAnnotation>(
      DexType::make_type("Lcom/x/Preload;"), DAV_BUILD);
  anno->add_element("value",
                    std::make_unique<DexEncodedValueArray>(values.release()));
  auto set = std::make_unique<DexAnnotationSet>();
  set->add_annotation(std::move(anno));
  ASSERT_TRUE(preload->attach_annotation_set(std::move(set)));
  ClassCreator cc(DexType::make_type("Lcom/x/Host;"));
  cc.set_super(type::java_lang_Object());
  cc.add_method(preload);
  p.scope.push_back(cc.create());
  auto path = write_temp_dead_class_file("com/x/Outer$1.class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  EXPECT_TRUE(conf.stable_names_computed());
  std::remove(path.c_str());
}

// Resolve both parts together, then return their expansions separately.
// Both parts contain `Outer$1`: the first matches it by stable name and
// the second lists it literally.
TEST_F(ConfigFilesTest, list_in_parts_resolves_as_one_list) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  auto twins = stable_name_of(p.scope, p.twin1);
  auto path = write_temp_dead_class_file(bare(unique) + ".class\n");
  auto conf = make_config("coldstart_classes", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  conf.take_unreported_stable_name_counts();
  auto parts = conf.expand_stable_names_in_parts(
      "parts", {{unique, "Lcom/x/Named;"}, {"Lcom/x/Outer$1;", twins}});
  EXPECT_EQ(parts,
            (std::vector<std::vector<std::string>>{
                {"Lcom/x/Outer$1;", "Lcom/x/Named;"},
                {"Lcom/x/Outer$1;", "Lcom/x/Outer$2;", "Lcom/x/Outer$3;"}}));
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].second.rows, 2);
  std::remove(path.c_str());
}

// Two dead-class rows of one class, by the same name or by an earlier and the
// current name, combine into one entry that keeps the stronger protection
// (`more_alive`). A row with an unknown change time and a last-modified count
// of 0 protects the class, and the combined entry keeps that protection. A
// relocated class's row is not used.
TEST_F(ConfigFilesTest, dead_class_list_rows_of_one_class_combine) {
  Program p;
  auto path = write_temp_dead_class_file(
      "com.x.Named\t5\t0\t0\t2\t100\ncom.x.Named\t3\t9\t0\t0\t0\n"
      "com.x.Outer$1\t0\t0\t0\t1\t99999999\nX.1\t40\n"
      "com.x.Outer$2$relocated\t0\n"
      "com.x.Outer$3\t1\t2\t7\t1\t200\ncom.x.Outer$3\t1\t2\t3\t2\t100\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  const auto* renamed = DexString::make_string("LX/1;");
  g_redex->set_type_name(p.unique->get_type(), renamed);
  conf.load(p.scope);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), 3);
  const auto& named = dead.at("Lcom/x/Named;");
  EXPECT_EQ(named.sampled, 5);
  EXPECT_EQ(named.unsampled, 9);
  EXPECT_EQ(named.last_modified_count, 0);
  EXPECT_EQ(named.seconds_since_last_modified, 0);
  // `LX/1;` is `Outer$1` renamed: its entry combines the rows for `Outer$1` and
  // `X.1`.
  const auto& outer = dead.at("LX/1;");
  EXPECT_EQ(outer.sampled, 40);
  EXPECT_EQ(outer.last_modified_count, 1);
  EXPECT_EQ(outer.seconds_since_last_modified, 99999999);
  // Two known change times: the more recent one, 100 seconds ago rather than
  // 200.
  const auto& twin = dead.at("Lcom/x/Outer$3;");
  EXPECT_EQ(twin.beta_unsampled, 7);
  EXPECT_EQ(twin.last_modified_count, 1);
  EXPECT_EQ(twin.seconds_since_last_modified, 100);
  std::remove(path.c_str());
}

// A dead-class row is a stable-name row exactly when `parse_descriptor` accepts
// its whole class field (`is_stable_name_row`). A field that only looks like
// one, with `#` and 86 base32 characters, names a class: a wrong kind letter, a
// 65th body bit, a prefix ending in `/`, an empty segment. A valid row
// resolves.
TEST_F(ConfigFilesTest, dead_class_list_near_miss_rows_are_class_names) {
  Program p;
  auto unique = bare(stable_name_of(p.scope, p.unique));
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto hash = unique.find('#');
  auto suffix = unique.substr(hash);
  auto bad_kind = unique;
  bad_kind[hash + 1 + stable_class_key::BODY_WIDTH] = 'z';
  auto wide_body = unique;
  wide_body[hash + 1] = 'z';
  std::vector<std::string> near_misses{bad_kind, wide_body, "a.Owner." + suffix,
                                       "com..x.Outer" + suffix};
  std::string file;
  for (const auto& row : near_misses) {
    auto descriptor = "L" + row + ";";
    std::replace(descriptor.begin(), descriptor.end(), '.', '/');
    ASSERT_TRUE(stable_class_key::text_contains_stable_name(descriptor)) << row;
    ASSERT_FALSE(stable_class_key::StableName::parse_descriptor(descriptor))
        << row;
    file += row + "\t7\n";
  }
  file += unique + "\t40\n";
  auto path = write_temp_dead_class_file(file);
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& dead = conf.get_dead_class_list();
  EXPECT_EQ(dead.size(), near_misses.size() + 1);
  for (const auto& row : near_misses) {
    auto descriptor = "L" + row + ";";
    std::replace(descriptor.begin(), descriptor.end(), '.', '/');
    ASSERT_NE(dead.find(descriptor), dead.end()) << row;
    EXPECT_EQ(dead.at(descriptor).sampled, 7) << row;
  }
  ASSERT_NE(dead.find("Lcom/x/Outer$1;"), dead.end());
  EXPECT_EQ(dead.at("Lcom/x/Outer$1;").sampled, 40);
  auto counts = conf.take_unreported_stable_name_counts();
  ASSERT_EQ(counts.size(), 1);
  EXPECT_EQ(counts[0].first, "dead_class_list");
  EXPECT_EQ(counts[0].second.rows, 1);
  EXPECT_EQ(counts[0].second.exact, 1);
  EXPECT_EQ(counts[0].second.unmatched, 0);
  std::remove(path.c_str());
}

// An edited class's row, with one class at its site and nothing else naming
// that class: the dead-class list matches only by the exact step, so the row
// adds no entry, though the other resolver steps would match that class.
TEST_F(ConfigFilesTest, dead_class_list_edited_row_takes_no_candidate) {
  Program p;
  Scope scope{p.unique, p.named};
  auto* edited = make_numbered("Lcom/x/Outer$9;", 9);
  Scope other{edited};
  auto edited_name = stable_name_of(other, edited);
  std::replace(edited_name.begin(), edited_name.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(edited_name) + "\t0\n");
  auto conf = make_config("dead_class_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(scope);
  conf.load(scope);
  EXPECT_TRUE(conf.get_dead_class_list().empty());
  std::remove(path.c_str());
}

// A blocked class merged into a class Redex knows by an obfuscated name
// (`LA0;`): looking the merger up by its source name finds it blocked, although
// no type has that name.
TEST_F(ConfigFilesTest, halfnosis_block_list_obfuscated_merger) {
  Program p;
  auto unique = stable_name_of(p.scope, p.unique);
  std::replace(unique.begin(), unique.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(unique) + "\n");
  auto conf = make_config("halfnosis_block_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(p.scope);
  conf.load(p.scope);
  const auto& blocklist = conf.get_halfnosis_block_list();
  auto* survivor = make_named("LA0;");
  survivor->set_deobfuscated_name("Lcom/x/Survivor;");
  ASSERT_EQ(DexType::get_type("Lcom/x/Survivor;"), nullptr);
  EXPECT_FALSE(blocklist.is_blocked("Lcom/x/Survivor;"));
  stable_class_key::record_merge(survivor->get_type(), p.unique);
  EXPECT_TRUE(blocklist.is_blocked(survivor));
  EXPECT_TRUE(blocklist.is_blocked("Lcom/x/Survivor;"));
  std::remove(path.c_str());
}

// An edited class's entry, with one class at its site: the blocklist matches
// only by the exact step, so the entry blocks nothing, though the other
// resolver steps would match that class.
TEST_F(ConfigFilesTest, halfnosis_block_list_edited_entry_blocks_nothing) {
  Program p;
  Scope scope{p.unique, p.named};
  auto* edited = make_numbered("Lcom/x/Outer$9;", 9);
  Scope other{edited};
  auto edited_name = stable_name_of(other, edited);
  std::replace(edited_name.begin(), edited_name.end(), '/', '.');
  auto path = write_temp_dead_class_file(bare(edited_name) + "\n");
  auto conf = make_config("halfnosis_block_list", path);
  conf.parse_global_config();
  conf.compute_stable_names(scope);
  conf.load(scope);
  EXPECT_FALSE(conf.get_halfnosis_block_list().is_blocked(p.unique));
  std::remove(path.c_str());
}
