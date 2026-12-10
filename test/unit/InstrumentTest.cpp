/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <boost/algorithm/string/replace.hpp>
#include <gtest/gtest.h>
#include <json/value.h>

#include <array>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "Instrument.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Show.h"

namespace {

constexpr const char* kPrefix = "Lcom/analysis/";
constexpr const char* kDefined = "Lcom/analysis/Defined;";
constexpr const char* kMissing = "Lcom/analysis/Missing;";

// Code that names `CLS` only inside a method handle, a method type or a call's
// prototype. Each `invoke-static` becomes an `invoke-custom` of a call site
// with the prototype `(CLS)V` when `invoke_custom` is set.
struct Case {
  const char* name;
  const char* code;
  bool invoke_custom;
};

const auto kCases = std::to_array<Case>({
    {"ConstMethodHandle", R"(
      (
        (const-method-handle invoke-static "CLS.m:()V")
        (move-result-pseudo-object v0)
        (return-void)
      )
    )",
     false},
    {"ConstMethodType", R"(
      (
        (const-method-type "(CLS)V")
        (move-result-pseudo-object v0)
        (return-void)
      )
    )",
     false},
    {"InvokePolymorphic", R"(
      (
        (const v0 0)
        (const v1 0)
        (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(CLS)V")
        (return-void)
      )
    )",
     false},
    {"InvokeCustom", R"(
      (
        (const v0 0)
        (invoke-static (v0) "LUser;.make:(CLS)V")
        (return-void)
      )
    )",
     true},
});

void PrintTo(const Case& test_case, std::ostream* os) { *os << test_case.name; }

class InstrumentTest : public RedexTest,
                       public ::testing::WithParamInterface<Case> {
 protected:
  // Adds `LUser;.run:()V` with the code of the test case, naming `cls`, and
  // `kDefined`, a class under the analysis package prefix.
  void add_classes(const std::string& cls) {
    const auto& test_case = GetParam();

    ClassCreator defined_creator(DexType::make_type(kDefined));
    defined_creator.set_super(type::java_lang_Object());

    ClassCreator user_creator(DexType::make_type("LUser;"));
    user_creator.set_super(type::java_lang_Object());
    auto* method = DexMethod::make_method("LUser;.run:()V")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string(
        boost::replace_all_copy(std::string(test_case.code), "CLS", cls)));
    if (test_case.invoke_custom) {
      redex::make_invoke_custom(method->get_code(), "make", "(" + cls + ")V");
    }
    user_creator.add_method(method);

    DexStore store("classes");
    store.add_classes({defined_creator.create(), user_creator.create()});
    m_stores.emplace_back(std::move(store));
  }

  // Runs the check that InstrumentPass makes before any pass runs when it has
  // an analysis package prefix: every type under the prefix that code names
  // must be defined.
  void eval_instrument_pass() {
    Json::Value global_config(Json::objectValue);
    global_config["instrument_pass_enabled"] = true;
    global_config["InstrumentPass"]["analysis_package_prefix"] = kPrefix;
    ConfigFiles conf(global_config);

    instrument::InstrumentPass pass;
    std::vector<Pass*> passes{&pass};
    PassManager manager(passes, conf);
    pass.eval_pass(m_stores, conf, manager);
  }

  DexStoresVector m_stores;
};

TEST_P(InstrumentTest, missingTypeFailsTheIntegrityCheck) {
  add_classes(kMissing);
  EXPECT_THROW(eval_instrument_pass(), RedexException);
}

TEST_P(InstrumentTest, definedTypePassesTheIntegrityCheck) {
  add_classes(kDefined);
  EXPECT_NO_THROW(eval_instrument_pass());
}

INSTANTIATE_TEST_SUITE_P(MethodHandlesAndPrototypes,
                         InstrumentTest,
                         ::testing::ValuesIn(kCases),
                         [](const ::testing::TestParamInfo<Case>& info) {
                           return info.param.name;
                         });

// The members an analysis class for block instrumentation provides, each with
// the name InstrumentPass looks it up by.
struct AnalysisMember {
  std::string name;
  std::string definition;
  // What the class initializer does for this member, if anything.
  std::string clinit;
};

std::vector<AnalysisMember> analysis_members() {
  const std::string cls = "LAnalysis;";
  auto new_stats_array = [&](const std::string& field) {
    return "(const v0 0) (new-array v0 \"[S\") (move-result-pseudo-object v1) "
           "(sput-object v1 \"" +
           cls + "." + field + ":[S\")";
  };
  return {
      {"sMethodStats",
       "(field (private static) \"LAnalysis;.sMethodStats:[S\")",
       new_stats_array("sMethodStats")},
      {"sMethodStatsArray",
       "(field (private static) \"LAnalysis;.sMethodStatsArray:[[S\")",
       "(const v0 0) (new-array v0 \"[[S\") (move-result-pseudo-object v1) "
       "(sput-object v1 \"LAnalysis;.sMethodStatsArray:[[S\")"},
      {"sHitStats", "(field (private static) \"LAnalysis;.sHitStats:[S\")",
       new_stats_array("sHitStats")},
      {"sNumStaticallyInstrumented",
       "(field (private static) \"LAnalysis;.sNumStaticallyInstrumented:I\")",
       ""},
      {"sNumStaticallyHitsInstrumented",
       "(field (private static) "
       "\"LAnalysis;.sNumStaticallyHitsInstrumented:I\")",
       ""},
      {"sProfileType", "(field (private static) \"LAnalysis;.sProfileType:I\")",
       ""},
      {"sIsEnabled", "(field (private static) \"LAnalysis;.sIsEnabled:Z\")",
       ""},
      {"onMethodBegin",
       "(method (public static) \"LAnalysis;.onMethodBegin:(I)V\" "
       "((load-param v0) (return-void)))",
       ""},
      {"onMethodExit",
       "(method (public static) \"LAnalysis;.onMethodExit:(IS)Z\" "
       "((load-param v0) (load-param v1) (const v2 1) (return v2)))",
       ""},
      {"onMethodExitUnchecked",
       "(method (public static) \"LAnalysis;.onMethodExitUnchecked:(IS)V\" "
       "((load-param v0) (load-param v1) (return-void)))",
       ""},
      {"onBlockHit",
       "(method (public static) \"LAnalysis;.onBlockHit:(I)V\" "
       "((load-param v0) (return-void)))",
       ""},
      {"onNonLoopBlockHit",
       "(method (public static) \"LAnalysis;.onNonLoopBlockHit:(IS)V\" "
       "((load-param v0) (load-param v1) (return-void)))",
       ""},
      {"binaryIncrementer",
       "(method (private static) \"LAnalysis;.binaryIncrementer:(IS)V\" "
       "((load-param v0) (load-param v1) (return-void)))",
       ""},
  };
}

// The analysis class, without the member named `missing` (if any). The name
// `<clinit>` stands for its static initializer.
DexClass* make_analysis_class(const std::string& missing) {
  std::string members;
  std::string clinit;
  for (const auto& member : analysis_members()) {
    if (member.name == missing) {
      continue;
    }
    members += member.definition + "\n";
    clinit += member.clinit + "\n";
  }
  if (missing != "<clinit>") {
    members += "(method (static constructor) \"LAnalysis;.<clinit>:()V\" (" +
               clinit + "(return-void)))\n";
  }
  return assembler::class_from_string("(class (public) \"LAnalysis;\"\n" +
                                      members + ")");
}

DexClass* make_target_class() {
  return assembler::class_from_string(R"(
    (class (public) "LTarget;"
      (method (public static) "LTarget;.f:(I)I"
        (
          (load-param v0)
          (if-eqz v0 :zero)
          (return v0)
          (:zero)
          (const v1 1)
          (return v1)
        )
      )
    )
  )");
}

Json::Value instrument_config(const std::string& strategy,
                              const std::vector<std::string>& method_names) {
  Json::Value config;
  config["instrument_pass_enabled"] = true;
  auto& pass_config = config["InstrumentPass"];
  pass_config["instrumentation_strategy"] = strategy;
  pass_config["analysis_class_name"] = "LAnalysis;";
  for (const auto& name : method_names) {
    pass_config["analysis_method_names"].append(name);
  }
  pass_config["num_stats_per_method"] = 0;
  pass_config["max_num_blocks"] = 224;
  return config;
}

const std::vector<std::string> ALL_METHOD_NAMES = {
    "onMethodBegin", "onMethodExit", "onMethodExitUnchecked", "onBlockHit",
    "onNonLoopBlockHit"};

// The message of the `RedexException` that `fn` throws, or the empty string
// if it throws none.
template <typename Fn>
std::string redex_exception_message(const Fn& fn) {
  try {
    fn();
  } catch (const RedexException& e) {
    return e.what();
  }
  return "";
}

// Gives every method the deobfuscated name that loading a dex gives it.
DexClass* with_deobfuscated_names(DexClass* cls) {
  for (auto* m : cls->get_all_methods()) {
    m->set_deobfuscated_name(show(m));
  }
  return cls;
}

class InstrumentPassTest : public RedexTest {
 public:
  // Runs InstrumentPass through a real PassManager on the analysis class
  // (without `missing`) and a class to instrument.
  void run_instrument_pass(const Json::Value& config,
                           const std::string& missing) {
    DexStore store("classes");
    store.add_classes({with_deobfuscated_names(make_analysis_class(missing)),
                       with_deobfuscated_names(make_target_class())});
    DexStoresVector stores;
    stores.emplace_back(std::move(store));
    auto tmp = redex::make_tmp_dir("instrument_pass_test%%%%%%%%");
    ConfigFiles conf(config);
    conf.set_outdir(tmp.path);
    conf.parse_global_config();
    instrument::InstrumentPass pass;
    PassManager manager({&pass}, conf);
    manager.run_passes(stores, conf);
  }
};

class InstrumentPassBlockStrategyTest
    : public InstrumentPassTest,
      public ::testing::WithParamInterface<const char*> {};

TEST_P(InstrumentPassBlockStrategyTest, instrumentsWithCompleteAnalysisClass) {
  auto config = instrument_config(GetParam(), ALL_METHOD_NAMES);
  config["InstrumentPass"]["apply_CSE_CopyProp"] = true;
  run_instrument_pass(config, /* missing */ "");
}

TEST_P(InstrumentPassBlockStrategyTest, rejectsMissingCallbackNamesAtBinding) {
  // Three names used to pass the check, and the pass then read the names of
  // `onBlockHit` and `onNonLoopBlockHit` past the end of the list.
  auto config = instrument_config(
      GetParam(), {"onMethodBegin", "onMethodExit", "onMethodExitUnchecked"});
  ConfigFiles conf(config);
  conf.parse_global_config();
  instrument::InstrumentPass pass;
  auto message =
      redex_exception_message([&]() { PassManager manager({&pass}, conf); });
  EXPECT_NE(message.find("analysis_method_names"), std::string::npos)
      << message;
}

TEST_P(InstrumentPassBlockStrategyTest, rejectsMissingBinaryIncrementer) {
  auto message = redex_exception_message([&]() {
    run_instrument_pass(instrument_config(GetParam(), ALL_METHOD_NAMES),
                        "binaryIncrementer");
  });
  EXPECT_NE(message.find("binaryIncrementer"), std::string::npos) << message;
}

TEST_P(InstrumentPassBlockStrategyTest, rejectsMissingStaticInitializer) {
  auto message = redex_exception_message([&]() {
    run_instrument_pass(instrument_config(GetParam(), ALL_METHOD_NAMES),
                        "<clinit>");
  });
  EXPECT_NE(message.find("static initializer"), std::string::npos) << message;
}

INSTANTIATE_TEST_SUITE_P(Strategies,
                         InstrumentPassBlockStrategyTest,
                         ::testing::Values("basic_block_tracing",
                                           "basic_block_hit_count"));

TEST_F(InstrumentPassTest, rejectsMissingHitStatsForHitCount) {
  auto message = redex_exception_message([&]() {
    run_instrument_pass(
        instrument_config("basic_block_hit_count", ALL_METHOD_NAMES),
        "sHitStats");
  });
  EXPECT_NE(message.find("sHitStats"), std::string::npos) << message;
}

class InstrumentPassCseFieldTest
    : public InstrumentPassTest,
      public ::testing::WithParamInterface<const char*> {};

TEST_P(InstrumentPassCseFieldTest, rejectsMissingField) {
  auto config = instrument_config("basic_block_tracing", ALL_METHOD_NAMES);
  config["InstrumentPass"]["apply_CSE_CopyProp"] = true;
  auto message = redex_exception_message(
      [&]() { run_instrument_pass(config, GetParam()); });
  EXPECT_NE(message.find(GetParam()), std::string::npos) << message;
}

INSTANTIATE_TEST_SUITE_P(Fields,
                         InstrumentPassCseFieldTest,
                         ::testing::Values("sHitStats",
                                           "sIsEnabled",
                                           "sNumStaticallyHitsInstrumented",
                                           "sNumStaticallyInstrumented"));

} // namespace
