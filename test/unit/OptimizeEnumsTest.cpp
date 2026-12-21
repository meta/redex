/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "OptionalIO.h"
#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <boost/algorithm/string/replace.hpp>
#include <fstream>
#include <functional>
#include <mutex>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

#include "BaselineProfile.h"
#include "ControlFlow.h"
#include "CppUtil.h"
#include "Creators.h"
#include "DexCallSite.h"
#include "DexStore.h"
#include "EnumAnalyzeGeneratedMethods.h"
#include "EnumClinitAnalysis.h"
#include "EnumConfig.h"
#include "EnumTransformer.h"
#include "EnumUpcastAnalysis.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "IRTypeChecker.h"
#include "InlineEnumValues.h"
#include "MethodOverrideGraph.h"
#include "MethodProfiles.h"
#include "OptimizeEnums.h"
#include "OptimizeEnumsAnalysis.h"
#include "OptimizeEnumsUnsafeType.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RemoveNullcheckStringArg.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "TypeUtil.h"
#include "Walkers.h"

using namespace testing;

class OptimizeEnumsTest : public RedexTest {};

// The parameter summaries of the methods of class `LFoo;`, given as s-exprs,
// computed together by `calculate_param_summaries` as the pass computes them,
// so that calls between them follow their callees. Each call creates the class
// `LFoo<suffix>;`, so calls with different suffixes do not collide.
optimize_enums::SummaryMap foo_summaries(
    std::vector<std::string> methods,
    const std::function<void(DexMethod*)>& prepare = {},
    const std::string& suffix = "") {
  const std::string name = "LFoo" + suffix + ";";
  for (auto& s_expr : methods) {
    boost::replace_all(s_expr, "LFoo;", name);
  }
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(type::java_lang_Object());
  creator.set_access(ACC_PUBLIC);
  for (const auto& s_expr : methods) {
    auto* method = assembler::method_from_string(s_expr);
    if (prepare) {
      prepare(method);
    }
    if (method->get_code() != nullptr) {
      method->get_code()->build_cfg();
    }
    creator.add_method(method);
  }
  Scope scope{creator.create()};
  auto override_graph = method_override_graph::build_graph(scope);
  optimize_enums::SummaryMap summaries;
  optimize_enums::calculate_param_summaries(scope, *override_graph, &summaries);
  return summaries;
}

// The summary of the one method `s_expr` of `LFoo;`, or an empty summary.
optimize_enums::ParamSummary get_summary(
    const std::string& s_expr,
    const std::function<void(DexMethod*)>& prepare = {}) {
  // Each method gets a class of its own, so a test may summarize another body
  // under the same name.
  static size_t count = 0;
  const DexMethod* summarized = nullptr;
  auto summaries = foo_summaries(
      {s_expr},
      [&](DexMethod* method) {
        summarized = method;
        if (prepare) {
          prepare(method);
        }
      },
      "Single" + std::to_string(count++));
  const auto* summary = summaries.get(summarized);
  return summary == nullptr ? optimize_enums::ParamSummary() : *summary;
}

TEST_F(OptimizeEnumsTest, test_param_summary_generating) {
  auto summary = get_summary(R"(
    (method (static) "LFoo;.upcast_when_return:(Ljava/lang/Enum;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )");
  EXPECT_EQ(summary.returned_param, std::nullopt);
  EXPECT_TRUE(summary.safe_params.empty());

  auto summary2 = get_summary(R"(
    (method (public) "LFoo;.param_0_is_not_safecast:(Ljava/lang/Enum;Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param-object v2)
        (return-void)
      )
    )
  )");
  EXPECT_EQ(summary2.returned_param, std::nullopt);
  EXPECT_THAT(unordered_unsafe_unwrap(summary2.safe_params),
              UnorderedElementsAre(2));

  auto summary2_static = get_summary(R"(
    (method (static public) "LFoo;.param_0_is_not_safecast:(Ljava/lang/Enum;Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (return-void)
      )
    )
  )");
  EXPECT_EQ(summary2_static.returned_param, std::nullopt);
  EXPECT_THAT(unordered_unsafe_unwrap(summary2_static.safe_params),
              UnorderedElementsAre(1));

  auto summary3 = get_summary(R"(
    (method () "LFoo;.check_cast:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v1)
        (load-param-object v0)
        (check-cast v0 "Ljava/lang/Enum;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  EXPECT_EQ(summary3.returned_param, std::nullopt);
  EXPECT_TRUE(summary3.safe_params.empty());

  auto summary4 = get_summary(R"(
    (method () "LFoo;.has_invocation:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v1)
        (load-param-object v0)
        (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
        (return-object v0)
      )
    )
  )");
  EXPECT_EQ(summary4.returned_param, std::nullopt);
  EXPECT_TRUE(summary4.safe_params.empty());
}

// A caller can follow an enum through `pick` only if `pick` returns nothing
// but its parameter, or null.
TEST_F(OptimizeEnumsTest, paramSummaryTracksParamReturnedAloneOrWithNull) {
  auto alone = get_summary(R"(
    (method (static) "LFoo;.identity:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )");
  EXPECT_EQ(alone.returned_param, 0);
  EXPECT_THAT(unordered_unsafe_unwrap(alone.safe_params),
              UnorderedElementsAre(0));

  auto or_null = get_summary(R"(
    (method (static) "LFoo;.pick:(Ljava/lang/Object;Z)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param v1)
        (if-eqz v1 :null)
        (return-object v0)
        (:null)
        (const v2 0)
        (return-object v2)
      )
    )
  )");
  EXPECT_EQ(or_null.returned_param, 0);
  EXPECT_THAT(unordered_unsafe_unwrap(or_null.safe_params),
              UnorderedElementsAre(0));
}

// When `pick` may return its parameter or some other object, a caller cannot
// tell which one it gets, so the parameter escapes.
TEST_F(OptimizeEnumsTest, paramSummaryEscapesParamReturnedWithOtherObject) {
  auto or_escaped = get_summary(R"(
    (method (static) "LFoo;.pick:(Ljava/lang/Object;Z)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param v1)
        (if-eqz v1 :cache)
        (return-object v0)
        (:cache)
        (sget-object "LFoo;.CACHE:Ljava/lang/Object;")
        (move-result-pseudo-object v2)
        (return-object v2)
      )
    )
  )");
  EXPECT_EQ(or_escaped.returned_param, std::nullopt);
  EXPECT_TRUE(or_escaped.safe_params.empty());

  auto or_fresh = get_summary(R"(
    (method (static) "LFoo;.pick:(Ljava/lang/Object;Z)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param v1)
        (if-eqz v1 :fresh)
        (return-object v0)
        (:fresh)
        (new-instance "Ljava/lang/Object;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2) "Ljava/lang/Object;.<init>:()V")
        (return-object v2)
      )
    )
  )");
  EXPECT_EQ(or_fresh.returned_param, std::nullopt);
  EXPECT_TRUE(or_fresh.safe_params.empty());

  auto or_other_param = get_summary(R"(
    (method (static) "LFoo;.pick:(Ljava/lang/Object;Ljava/lang/Object;Z)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (if-eqz v2 :other)
        (return-object v0)
        (:other)
        (return-object v1)
      )
    )
  )");
  EXPECT_EQ(or_other_param.returned_param, std::nullopt);
  EXPECT_TRUE(or_other_param.safe_params.empty());
}

/* Create a Bar enum class and a shell implementations of Enum, Integer, Object
class enum Bar {
  Y(2132351567),
  Z(2132351568);

  @IdRes int x;
  Bar(int x) { this.x = x; }

  int fromInt(int i) {
    if (i == 0) {
      return Y.x;
    } else {
      return Z.x;
    }
  }
}
*/
DexStore create_enum_store(const std::string& values_name = "$VALUES") {
  // Make a fake Enum class that Bar can call
  ClassCreator ec(type::java_lang_Enum());
  ec.add_method(assembler::method_from_string(R"(
    (method (public constructor) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (return-void)
      )
    )
  )"));
  ec.add_method(assembler::method_from_string(R"(
    (method (public constructor) "Ljava/lang/Enum;.ordinal:()I"
      (
        (load-param-object v0)
        (const v1 0)
        (return v1)
      )
    )
  )"));
  ec.add_method(assembler::method_from_string(R"(
    (method (public) "Ljava/lang/Enum;.getDeclaringClass:()Ljava/lang/Class;"
      (
        (load-param-object v0)
        (const v1 0)
        (return-object v1)
      )
    )
  )"));
  ec.add_method(assembler::method_from_string(R"(
    (method (public static) "Ljava/lang/Enum;.valueOf:(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;"
      (
        (load-param-object v0)
        (load-param-object v1)
        (const v2 0)
        (return-object v2)
      )
    )
  )"));
  // The JDK hierarchy that decides which type checks boxing can change.
  auto* comparable = DexType::make_type("Ljava/lang/Comparable;");
  auto* serializable = DexType::make_type("Ljava/io/Serializable;");
  auto* number = DexType::make_type("Ljava/lang/Number;");
  ec.set_super(type::java_lang_Object());
  ec.add_interface(comparable);
  ec.add_interface(serializable);
  ec.set_access(ACC_PUBLIC);
  auto* enums = ec.create();
  std::vector<DexClass*> jdk_classes;
  for (auto* intf : {comparable, serializable}) {
    ClassCreator creator(intf);
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    jdk_classes.push_back(creator.create());
  }
  ClassCreator nc(number);
  nc.set_super(type::java_lang_Object());
  nc.add_interface(serializable);
  nc.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  jdk_classes.push_back(nc.create());

  ClassCreator ic(type::java_lang_Integer());
  ic.add_method(assembler::method_from_string(R"(
    (method (public) "Ljava/lang/Integer;.intValue:()I"
      (
        (load-param-object v0)
        (const v1 0)
        (return v1)
      )
    )
  )"));
  ic.set_super(number);
  ic.add_interface(comparable);
  ic.set_access(ACC_PUBLIC);
  auto* ints = ic.create();

  ClassCreator oc(type::java_lang_Object());
  oc.add_method(assembler::method_from_string(R"(
    (method (public) "Ljava/lang/Object;.getClass:()Ljava/lang/Class;"
      (
        (load-param-object v0)
        (const v1 0)
        (return-object v1)
      )
    )
  )"));
  oc.set_access(ACC_PUBLIC);
  auto* objs = oc.create();

  ClassCreator cc(DexType::make_type("LBar;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);

  // Add instance field
  auto* x = dynamic_cast<DexField*>(DexField::make_field("LBar;.x:I"));
  x->make_concrete(ACC_PUBLIC);
  cc.add_field(x);

  // Add init
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LBar;.<init>:(Ljava/lang/String;II)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (load-param v3)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (iput v3 v0 "LBar;.x:I")
        (return-void)
      )
    )
  )"));

  // Add static enum fields
  auto* VALUES = dynamic_cast<DexField*>(
      DexField::make_field("LBar;." + values_name + ":[LBar;"));
  VALUES->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC);
  cc.add_field(VALUES);
  auto* Y = dynamic_cast<DexField*>(DexField::make_field("LBar;.Y:LBar;"));
  Y->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM);
  cc.add_field(Y);
  auto* Z = dynamic_cast<DexField*>(DexField::make_field("LBar;.Z:LBar;"));
  Z->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM);
  cc.add_field(Z);

  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.fromInt:(I)I"
     (
      (load-param v0)
      (if-eqz v0 :L1)
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v1)
      (iget v1 "LBar;.x:I")
      (move-result-pseudo v1)
      (return v1)
      (:L1)
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v1)
      (iget v1 "LBar;.x:I")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )"));

  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.$values:()[LBar;"
     (
      (const v0 2)
      (new-array v0 "[LBar;")
      (move-result-pseudo-object v0)
      (const v1 0)
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v2)
      (aput-object v2 v0 v1)
      (const v1 1)
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v2)
      (aput-object v2 v0 v1)
      (return-object v0)
     )
    )
  )"));

  // Add clinit. This part contains the unique pattern to test, which is when an
  // instance field is a resource ID specified using the R_CONST instruction.
  cc.add_method(assembler::method_from_string(
      boost::replace_all_copy(std::string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (r-const v0 2132351567)
      (const-string "Y")
      (move-result-pseudo-object v1)
      (const v2 0)
      (new-instance "LBar;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2 v0) "LBar;.<init>:(Ljava/lang/String;II)V")
      (sput-object v3 "LBar;.Y:LBar;")
      (r-const v0 2132351568)
      (const-string "Z")
      (move-result-pseudo-object v1)
      (const v2 1)
      (new-instance "LBar;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2 v0) "LBar;.<init>:(Ljava/lang/String;II)V")
      (sput-object v3 "LBar;.Z:LBar;")
      (invoke-static () "LBar;.$values:()[LBar;")
      (move-result-object v0)
      (sput-object v0 "LBar;.$VALUES:[LBar;")
      (return-void)
     )
    )
  )"),
                              "$VALUES", values_name)));
  auto* bar = cc.create();

  for (auto* m : bar->get_all_methods()) {
    m->get_code()->build_cfg();
  }

  auto store = DexStore("classes");
  store.add_classes({bar, ints, enums, objs});
  store.add_classes(jdk_classes);
  return store;
}

// Read summaries over every class the test created, for the analyses that
// take them. `TestReadSummaries().get()` may be passed straight to a call: the
// temporary outlives the call.
class TestReadSummaries {
 public:
  TestReadSummaries()
      : m_override_graph(method_override_graph::build_graph(all_classes())),
        m_reads(*m_override_graph) {}

  optimize_enums::ConstantReadSummaries* get() { return &m_reads; }

 private:
  static Scope all_classes() {
    Scope scope;
    g_redex->walk_type_class([&](const DexType*, const DexClass* cls) {
      scope.push_back(const_cast<DexClass*>(cls));
    });
    return scope;
  }

  std::unique_ptr<const method_override_graph::Graph> m_override_graph;
  optimize_enums::ConstantReadSummaries m_reads;
};

// Analyzes `cls`'s <clinit> with summaries built over every class the test
// created.
optimize_enums::EnumAttributes analyze_clinit(const DexClass* cls,
                                              bool support_kt_19_enum_entries) {
  Scope scope;
  g_redex->walk_type_class([&](const DexType*, const DexClass* type_cls) {
    scope.push_back(const_cast<DexClass*>(type_cls));
  });
  auto override_graph = method_override_graph::build_graph(scope);
  optimize_enums::ConstantReadSummaries reads(*override_graph);
  return optimize_enums::analyze_enum_clinit(cls, support_kt_19_enum_entries,
                                             /* box_computed_fields */ true,
                                             &reads);
}

// Run the usage analysis on `scope` and return every reason it records for
// rejecting `type`. The analysis reports reasons from several threads.
std::set<optimize_enums::UnsafeType> rejection_reasons(
    const Scope& scope, optimize_enums::Config* config, const DexType* type) {
  std::mutex reasons_mutex;
  std::set<optimize_enums::UnsafeType> reasons;
  optimize_enums::reject_unsafe_enums(
      scope, config,
      [&](const DexType* rejected, optimize_enums::UnsafeType reason) {
        if (rejected == type) {
          std::lock_guard<std::mutex> lock(reasons_mutex);
          reasons.insert(reason);
        }
      });
  return reasons;
}

// Options for OptimizeEnumsPass that set `name` to `value`.
Json::Value pass_option(const std::string& name, bool value) {
  Json::Value options;
  options[name] = value;
  return options;
}

// Boxing replaces a `Bar` constant with an `Integer`, and a `Bar[]` with an
// `Integer[]`. `boxing_may_change_instance_of` says whether that may change
// the result of a type test: false means the old and the new value both pass
// it or both fail it.
TEST_F(OptimizeEnumsTest, boxingMayChangeInstanceOfWhereEnumAndIntegerDiffer) {
  auto store = create_enum_store();
  const auto* bar = DexType::get_type("LBar;");
  const auto* bars = type::make_array_type(bar);
  const auto changes = [](const DexType* type, const char* test) {
    return optimize_enums::boxing_may_change_instance_of(
        type, DexType::make_type(test));
  };
  // A `Bar` constant and its `Integer` replacement both pass these tests.
  EXPECT_FALSE(changes(bar, "Ljava/lang/Object;"));
  EXPECT_FALSE(changes(bar, "Ljava/lang/Comparable;"));
  EXPECT_FALSE(changes(bar, "Ljava/io/Serializable;"));
  // Exactly one of the two passes each of these tests.
  EXPECT_TRUE(changes(bar, "Ljava/lang/Number;"));
  EXPECT_TRUE(changes(bar, "Ljava/lang/Integer;"));
  EXPECT_TRUE(changes(bar, "Ljava/lang/Enum;"));
  EXPECT_TRUE(changes(bar, "LBar;"));
  // Arrays: every array is an `Object` and `Serializable`, and arrays of the
  // same rank compare by their element types.
  EXPECT_FALSE(changes(bars, "Ljava/lang/Object;"));
  EXPECT_FALSE(changes(bars, "Ljava/io/Serializable;"));
  EXPECT_FALSE(changes(bars, "[Ljava/lang/Object;"));
  EXPECT_TRUE(changes(bars, "[Ljava/lang/Number;"));
  EXPECT_FALSE(changes(bars, "[I"));
}

TEST_F(OptimizeEnumsTest, analyzeRConstMembers) {
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar->get_type());

  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();

  manager.run_passes(stores, dummy_config);

  auto* get_x =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$get_x");
  EXPECT_NE(get_x, nullptr);
  get_x->get_code()->build_cfg();

  auto& cfg = get_x->get_code()->cfg();
  int const_count = 0;
  int rconst_count = 0;
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (it->insn->opcode() == OPCODE_CONST) {
      const_count++;
    } else if (it->insn->opcode() == IOPCODE_R_CONST) {
      rconst_count++;
    }
  }
  EXPECT_EQ(const_count, 0);
  EXPECT_EQ(rconst_count, 2);
}

// With counts, the substitute for `Enum.name()` gets the calls' total at its
// entry, and its switch's cases share it instead of each claiming every call.
TEST_F(OptimizeEnumsTest, nameSubstituteSharesCountsAmongCases) {
  g_redex->set_sb_interaction_index({{"Fake", 0}});
  g_redex->preserve_count_integrity = true;
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* name_z = assembler::method_from_string(R"(
    (method (public static) "LBar;.nameZ:()Ljava/lang/String;"
     (
      (.src_block "LBar;.nameZ:()Ljava/lang/String;" 0 (12.0 1.0))
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  name_z->get_code()->build_cfg();
  bar->add_method(name_z);

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);
  g_redex->preserve_count_integrity = false;

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  cfg::ScopedCFG cfg(name->get_code());
  std::vector<float> cases;
  for (auto* b : cfg->blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    ASSERT_NE(sb, nullptr);
    if (b == cfg->entry_block()) {
      EXPECT_FLOAT_EQ(sb->get_val(0).value_or(-1), 12.0f);
    } else {
      cases.push_back(sb->get_val(0).value_or(-1));
    }
  }
  EXPECT_THAT(cases, ::testing::ElementsAre(6.0f, 6.0f));
}

// The substitute for `Enum.name()` appears only in the runs of its calls that
// ran: `nameZ`'s call never runs, though `nameZ` appears in most runs.
TEST_F(OptimizeEnumsTest, nameSubstituteAppearsOnlyWhereACallRan) {
  g_redex->set_sb_interaction_index({{"A", 0}, {"B", 1}});
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  for (const auto* code : {R"(
    (method (public static) "LBar;.nameZ:()Ljava/lang/String;"
     (
      (.src_block "LBar;.nameZ:()Ljava/lang/String;" 0 (0.0 80.0) (0.0 50.0))
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )",
                           R"(
    (method (public static) "LBar;.nameY:()Ljava/lang/String;"
     (
      (.src_block "LBar;.nameY:()Ljava/lang/String;" 0 (1.0 40.0) (0.0 20.0))
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )"}) {
    auto* method = assembler::method_from_string(code);
    method->get_code()->build_cfg();
    bar->add_method(method);
  }

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  cfg::ScopedCFG cfg(name->get_code());
  auto* sb = source_blocks::get_first_source_block(cfg->entry_block());
  ASSERT_NE(sb, nullptr);
  EXPECT_FLOAT_EQ(sb->get_val(0).value_or(-1), 1.0f);
  EXPECT_FLOAT_EQ(sb->get_appear100(0).value_or(-1), 40.0f);
  EXPECT_FLOAT_EQ(sb->get_val(1).value_or(-1), 0.0f);
  EXPECT_FLOAT_EQ(sb->get_appear100(1).value_or(-1), 0.0f);
}

namespace {

// Gives each block of `Bar.fromInt` a source block with the count of the read
// of `Bar.x` it holds (`Y.x` runs 3 times, `Z.x` 5 times; the other blocks run
// 3 + 5 times), runs OptimizeEnums and returns the getter `redex$OE$get_x`
// that replaces those reads, with its CFG built.
DexMethod* run_on_counted_field_reads() {
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* from_int = bar->find_method_from_simple_deobfuscated_name("fromInt");
  if (from_int == nullptr) {
    ADD_FAILURE() << "no fromInt";
    return nullptr;
  }
  auto& from_int_cfg = from_int->get_code()->cfg();
  const auto* src = DexString::make_string(show(from_int));
  uint32_t id = 0;
  for (auto* block : from_int_cfg.blocks()) {
    float val = 3 + 5;
    for (const auto& mie : InstructionIterable(block)) {
      if (mie.insn->opcode() == OPCODE_SGET_OBJECT) {
        val = mie.insn->get_field()->get_name()->str() == "Y" ? 3 : 5;
      }
    }
    block->insert_before(
        block == from_int_cfg.entry_block()
            ? block->get_first_non_param_loading_insn()
            : block->get_first_insn(),
        std::make_unique<SourceBlock>(
            src, id++,
            std::vector<SourceBlock::Val>{SourceBlock::Val(val, 1)}));
  }

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  auto* get_x =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$get_x");
  if (get_x == nullptr) {
    ADD_FAILURE() << "no redex$OE$get_x";
    return nullptr;
  }
  get_x->get_code()->build_cfg();
  return get_x;
}

} // namespace

// `redex$OE$get_x` replaces every read of `Bar.x`, so it runs once for each
// time one of those reads runs: each of its blocks gets the summed counts of
// the reads' source blocks.
TEST_F(OptimizeEnumsTest, getInstanceFieldMethodSumsTheReplacedReads) {
  auto* get_x = run_on_counted_field_reads();
  ASSERT_NE(get_x, nullptr);
  auto& cfg = get_x->get_code()->cfg();
  for (auto* block : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << " has no source block:\n"
                           << show(cfg);
    EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
    ASSERT_EQ(sb->vals_size, 1u);
    EXPECT_EQ(sb->get_at(0), SourceBlock::Val(3 + 5, 1)) << show(cfg);
  }
}

// With counts, the getter's entry gets the reads' total, and its switch's
// cases share it instead of each claiming every read.
TEST_F(OptimizeEnumsTest, getInstanceFieldMethodSharesCountsAmongCases) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto* get_x = run_on_counted_field_reads();
  ASSERT_NE(get_x, nullptr);
  auto& cfg = get_x->get_code()->cfg();
  float cases_total = 0;
  for (auto* block : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << show(cfg);
    const float val = sb->get_val(0).value_or(-1);
    if (block == cfg.entry_block()) {
      EXPECT_FLOAT_EQ(val, 3 + 5) << show(cfg);
    } else {
      EXPECT_LT(val, 3 + 5) << show(cfg);
      cases_total += val;
    }
  }
  EXPECT_FLOAT_EQ(cases_total, 3 + 5) << show(cfg);
}

// With `disable_violation_fixes`, the getter gets no source blocks, as before.
TEST_F(OptimizeEnumsTest, getInstanceFieldMethodHasNoSourceBlocksWithoutFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto* get_x = run_on_counted_field_reads();
  ASSERT_NE(get_x, nullptr);
  auto& cfg = get_x->get_code()->cfg();
  for (auto* block : cfg.blocks()) {
    EXPECT_EQ(source_blocks::get_first_source_block(block), nullptr)
        << show(cfg);
  }
}

// The substitute for `Enum.hashCode()` multiplies the ordinal by an odd
// constant, adds a seed derived from the enum's name ("LBar;" gives 8261) and
// xors the result with its upper half.
// It does not look up the constant's name, so Bar, whose name is otherwise
// unused, gets no `redex$OE$name`.
TEST_F(OptimizeEnumsTest, hashCodeSubstituteDoesNotLookUpName) {
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* hash_z = assembler::method_from_string(R"(
    (method (public static) "LBar;.hashZ:()I"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.hashCode:()I")
      (move-result v0)
      (return v0)
     )
    )
  )");
  hash_z->get_code()->build_cfg();
  bar->add_method(hash_z);

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  EXPECT_EQ(bar->find_method_from_simple_deobfuscated_name("redex$OE$name"),
            nullptr);
  auto* hashcode =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$hashCode");
  ASSERT_NE(hashcode, nullptr);
  hashcode->get_code()->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (.pos:dbg_0 "LBar;.redex$OE$hashCode:(Ljava/lang/Integer;)I" RedexGenerated 0)
      (invoke-virtual (v0) "Ljava/lang/Integer;.intValue:()I")
      (move-result v1)
      (mul-int/lit v1 v1 -25033)
      (add-int/lit v1 v1 8261)
      (ushr-int/lit v2 v1 16)
      (xor-int v1 v1 v2)
      (return v1)
    )
  )");
  EXPECT_CODE_EQ(hashcode->get_code(), expected.get());
}

// The contents of the metafile in which the pass lists the candidate enums it
// rejected and why.
std::string read_unsafe_enums(const ConfigFiles& conf) {
  std::ifstream in(conf.metafile("redex-unsafe-enums.txt"));
  std::stringstream contents;
  contents << in.rdbuf();
  return contents.str();
}

DexMethod* add_profile_test_method(DexClass* cls, const std::string& code) {
  auto* method = assembler::method_from_string(code);
  method->get_code()->build_cfg();
  cls->add_method(method);
  return method;
}

// A helper that takes over enum calls runs where those calls ran: it is as hot
// as the methods that made them, and stays cold if only cold methods did.
TEST_F(OptimizeEnumsTest, helpersInheritCallersProfile) {
  auto store = create_enum_store();
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* name_z = add_profile_test_method(bar, R"(
    (method (public static) "LBar;.nameZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  add_profile_test_method(bar, R"(
    (method (public static) "LBar;.strZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");

  auto* get_z = add_profile_test_method(bar, R"(
    (method (public static) "LBar;.getZ:()I"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (iget v0 "LBar;.x:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  const method_profiles::Stats hot_stats{100.0, 10.0, 0.0, 21};
  auto& profiles = conf.get_method_profiles();
  profiles = method_profiles::MethodProfiles::initialize(
      method_profiles::COLD_START, {{name_z, hot_stats}, {get_z, hot_stats}});
  manager.run_passes(stores, conf);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  auto* string_valueof =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$String_valueOf");
  ASSERT_NE(string_valueof, nullptr);
  auto* get_x =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$get_x");
  ASSERT_NE(get_x, nullptr);
  const auto name_stats = conf.get_method_profiles().get_method_stat(
      method_profiles::COLD_START, name);
  ASSERT_TRUE(name_stats.has_value());
  EXPECT_EQ(name_stats->appear_percent, hot_stats.appear_percent);
  EXPECT_EQ(name_stats->call_count, hot_stats.call_count);
  baseline_profiles::BaselineProfileConfig profile_config;
  profile_config.interaction_configs[method_profiles::COLD_START] = {};
  auto baseline = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), {{"default", profile_config}},
      conf.get_method_profiles(),
      /* coldstart_classes */ {}, baseline_profiles::Dex2oatModel{});
  for (auto* helper : {name, get_x}) {
    auto it = baseline.methods.find(helper);
    ASSERT_NE(it, baseline.methods.end()) << show(helper);
    EXPECT_TRUE(it->second.hot) << show(helper);
  }
  EXPECT_EQ(baseline.methods.count(string_valueof), 0u);
}

// A profile can name a caller by the name and signature it has after this
// pass, with the enum replaced by Integer. That row resolves only once the pass
// rewrote the signature, and the helper the caller now calls still inherits
// from it.
TEST_F(OptimizeEnumsTest, helpersInheritFromCallersUnderRewrittenSignatures) {
  auto store = create_enum_store();
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* user_type = DexType::make_type("LProfileCaller;");
  ClassCreator caller_class(user_type);
  caller_class.set_super(type::java_lang_Object());
  // A constructor's name does not change when its parameter is rewritten.
  auto* caller = assembler::method_from_string(R"(
    (method (public constructor) "LProfileCaller;.<init>:(LBar;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (invoke-virtual (v1) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v1)
      (return-void)
     )
    )
  )");
  caller->get_code()->build_cfg();
  caller_class.add_method(caller);
  auto* user_class = caller_class.create();
  stores.front().add_classes({user_class});

  auto tmp_dir = redex::make_tmp_dir("enum_profiles_test_%%%%%%%%");
  const auto csv = tmp_dir.path + "/profile.csv";
  {
    std::ofstream out(csv);
    out << "interaction,appear#\nmanual_hot,1\n"
        << "index,name,appear100,appear#,avg_call,avg_order,avg_rank100,"
           "min_api_level\n"
        << "0,LProfileCaller;.<init>:(Ljava/lang/Integer;)V,100,1,10,0,0,21\n"
        // Loading needs a row that resolves before the pass.
        << "1,Ljava/lang/Enum;.ordinal:()I,100,1,10,0,0,21\n";
  }
  Json::Value conf_obj(Json::objectValue);
  conf_obj["agg_method_stats_files"].append(csv);
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  manager.run_passes(stores, conf);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  auto baseline = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), {{"default", {}}}, conf.get_method_profiles(),
      /* coldstart_classes */ {}, baseline_profiles::Dex2oatModel{});
  auto it = baseline.methods.find(name);
  ASSERT_NE(it, baseline.methods.end());
  EXPECT_TRUE(it->second.hot);
}

// A helper that only another helper calls inherits through it: the
// `String.valueOf(Object)` substitute calls the `name()` substitute, so both
// are as hot as the method that called `String.valueOf`.
TEST_F(OptimizeEnumsTest, helpersInheritThroughOtherHelpers) {
  auto store = create_enum_store();
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* str_z = add_profile_test_method(bar, R"(
    (method (public static) "LBar;.strZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  const method_profiles::Stats hot_stats{100.0, 10.0, 0.0, 21};
  auto& profiles = conf.get_method_profiles();
  profiles = method_profiles::MethodProfiles::initialize("manual_hot",
                                                         {{str_z, hot_stats}});
  manager.run_passes(stores, conf);

  auto* string_valueof =
      bar->find_method_from_simple_deobfuscated_name("redex$OE$String_valueOf");
  ASSERT_NE(string_valueof, nullptr);
  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  auto baseline = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), {{"default", {}}}, conf.get_method_profiles(),
      /* coldstart_classes */ {}, baseline_profiles::Dex2oatModel{});
  for (const auto* helper : {string_valueof, name}) {
    auto it = baseline.methods.find(helper);
    ASSERT_NE(it, baseline.methods.end()) << show(helper);
    EXPECT_TRUE(it->second.hot) << show(helper);
  }
}

// A helper the profile names, because the profiled build had it, keeps its
// measured stats rather than taking its callers'.
TEST_F(OptimizeEnumsTest, helpersKeepTheirMeasuredStats) {
  auto store = create_enum_store();
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  add_profile_test_method(bar, R"(
    (method (public static) "LBar;.nameZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");

  auto tmp_dir = redex::make_tmp_dir("enum_profiles_test_%%%%%%%%");
  const auto csv = tmp_dir.path + "/profile.csv";
  {
    std::ofstream out(csv);
    out << "interaction,appear#\nmanual_hot,1\n"
        << "index,name,appear100,appear#,avg_call,avg_order,avg_rank100,"
           "min_api_level\n"
        << "0,LBar;.nameZ:()Ljava/lang/String;,100,1,10,0,0,21\n"
        << "1,LBar;.redex$OE$name:(Ljava/lang/Integer;)Ljava/lang/String;,50,1,"
           "3,0,0,21\n";
  }
  Json::Value conf_obj(Json::objectValue);
  conf_obj["agg_method_stats_files"].append(csv);
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  manager.run_passes(stores, conf);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  const auto stats =
      conf.get_method_profiles().get_method_stat("manual_hot", name);
  ASSERT_TRUE(stats.has_value());
  EXPECT_EQ(stats->appear_percent, 50);
  EXPECT_EQ(stats->call_count, 3);
}

// A helper called by another helper and by an existing method sums the call
// counts of both: the `name()` helper takes those of the `String.valueOf`
// helper, which come from `strZ`, and those of `nameZ`.
TEST_F(OptimizeEnumsTest, helpersSumCreatedAndExistingCallers) {
  auto store = create_enum_store();
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* str_z = add_profile_test_method(bar, R"(
    (method (public static) "LBar;.strZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  auto* name_z = add_profile_test_method(bar, R"(
    (method (public static) "LBar;.nameZ:()Ljava/lang/String;"
     (
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  auto& profiles = conf.get_method_profiles();
  profiles = method_profiles::MethodProfiles::initialize(
      "manual_hot", {{str_z, method_profiles::Stats{100.0, 10.0, 0.0, 21}},
                     {name_z, method_profiles::Stats{40.0, 7.0, 0.0, 21}}});
  manager.run_passes(stores, conf);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  const auto stats =
      conf.get_method_profiles().get_method_stat("manual_hot", name);
  ASSERT_TRUE(stats.has_value());
  EXPECT_EQ(stats->appear_percent, 100);
  EXPECT_EQ(stats->call_count, 17);
}

// With the `chain` style, the two consecutive source blocks before the
// `name()` call form one chain, and its last one (count 3) governs the call,
// as `source_blocks::get_last_source_block_before` reads it. The substitute
// `redex$OE$name` takes that count, not the head's (11).
TEST_F(OptimizeEnumsTest, substituteTakesLastSourceBlockOfChain) {
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* name_y = assembler::method_from_string(R"(
    (method (public static) "LBar;.nameY:()Ljava/lang/String;"
     (
      (.src_block "LBar;.nameY:()Ljava/lang/String;" 0 (11 1))
      (.src_block "LBar;.nameY:()Ljava/lang/String;" 1 (3 1))
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  name_y->get_code()->build_cfg();
  auto* head = source_blocks::get_first_source_block(
      name_y->get_code()->cfg().entry_block());
  ASSERT_NE(head, nullptr);
  ASSERT_NE(head->next, nullptr);
  bar->add_method(name_y);

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  auto* name = bar->find_method_from_simple_deobfuscated_name("redex$OE$name");
  ASSERT_NE(name, nullptr);
  auto* sb = source_blocks::get_first_source_block(name->get_code());
  ASSERT_NE(sb, nullptr);
  ASSERT_EQ(sb->vals_size, 1u);
  ASSERT_TRUE(sb->get_val(0).has_value());
  EXPECT_EQ(*sb->get_val(0), 3.0f);
}

// `Enum.compareTo` takes an `Enum`, which an Integer is not. A receiver that
// holds only null, as constant propagation or inlining can leave it, gets
// `Integer.compareTo` when the argument is a boxed constant, and the call still
// throws NullPointerException.
TEST_F(OptimizeEnumsTest, compareToOnNullTakesBoxedArgument) {
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];
  auto* compare_null = assembler::method_from_string(R"(
    (method (public static) "LBar;.compareNull:()I"
     (
      (const v0 0)
      (sget-object "LBar;.Z:LBar;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "Ljava/lang/Enum;.compareTo:(Ljava/lang/Enum;)I")
      (move-result v0)
      (return v0)
     )
    )
  )");
  compare_null->get_code()->build_cfg();
  bar->add_method(compare_null);

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (sget-object "Lredex/$EnumUtils;.f1:Ljava/lang/Integer;")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "Ljava/lang/Integer;.compareTo:(Ljava/lang/Integer;)I")
      (move-result v0)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(compare_null->get_code(), expected.get());
}

namespace {

// Adds a class `LNameUser;` with one method per entry of
// `source_block_per_caller`, each calling `LBar;.Y.name()` after that source
// block (an empty string leaves the caller without one).
void add_name_callers(DexStore* store,
                      const std::vector<std::string>& source_block_per_caller) {
  ClassCreator uc(DexType::make_type("LNameUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  for (size_t i = 0; i < source_block_per_caller.size(); i++) {
    const auto name =
        "LNameUser;.caller" + std::to_string(i) + ":()Ljava/lang/String;";
    auto* m = assembler::method_from_string(R"(
      (method (public static) ")" + name + R"("
        (
)" + source_block_per_caller[i] +
                                            R"(
          (sget-object "LBar;.Y:LBar;")
          (move-result-pseudo-object v0)
          (invoke-virtual (v0) "LBar;.name:()Ljava/lang/String;")
          (move-result-object v0)
          (return-object v0)
        )
      )
    )");
    m->get_code()->build_cfg();
    uc.add_method(m);
  }
  store->add_classes({uc.create()});
}

void run_optimize_enums(DexStoresVector& stores) {
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);
}

// The first source block of the generated method `name` of `LBar;`.
const SourceBlock* generated_method_source_block(const char* name) {
  auto* bar = type_class(DexType::get_type("LBar;"));
  auto* method = bar->find_method_from_simple_deobfuscated_name(name);
  if (method == nullptr) {
    ADD_FAILURE() << "no " << name;
    return nullptr;
  }
  method->get_code()->build_cfg();
  return source_blocks::get_first_source_block(
      method->get_code()->cfg().entry_block());
}

} // namespace

// A substitute runs whenever one of its call sites does, so it gets the sum of
// their counts; appearances are probabilities, so they max.
TEST_F(OptimizeEnumsTest, substituteSumsCallSiteSourceBlocks) {
  auto store = create_enum_store();
  add_name_callers(
      &store,
      {R"((.src_block "LNameUser;.caller0:()Ljava/lang/String;" 0 (2 30)))",
       R"((.src_block "LNameUser;.caller1:()Ljava/lang/String;" 0 (5 80)))"});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);
  const auto* sb = generated_method_source_block("redex$OE$name");
  ASSERT_NE(sb, nullptr);
  ASSERT_EQ(sb->vals_size, 1u);
  EXPECT_EQ(sb->get_val(0), 7.0f);
  EXPECT_EQ(sb->get_appear100(0), 80.0f);
}

// With `disable_violation_fixes`, the substitute takes the max of its call
// sites' counts, as before they were summed.
TEST_F(OptimizeEnumsTest, substituteMaxesCallSiteSourceBlocksWithoutFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto store = create_enum_store();
  add_name_callers(
      &store,
      {R"((.src_block "LNameUser;.caller0:()Ljava/lang/String;" 0 (2 30)))",
       R"((.src_block "LNameUser;.caller1:()Ljava/lang/String;" 0 (5 80)))"});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);
  const auto* sb = generated_method_source_block("redex$OE$name");
  ASSERT_NE(sb, nullptr);
  ASSERT_EQ(sb->vals_size, 1u);
  EXPECT_EQ(sb->get_val(0), 5.0f);
  EXPECT_EQ(sb->get_appear100(0), 80.0f);
}

// A call site without a source block adds nothing to the substitute's counts.
TEST_F(OptimizeEnumsTest, substituteSkipsCallSitesWithoutSourceBlocks) {
  auto store = create_enum_store();
  add_name_callers(
      &store,
      {R"((.src_block "LNameUser;.caller0:()Ljava/lang/String;" 0 (2 30)))",
       ""});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);
  const auto* sb = generated_method_source_block("redex$OE$name");
  ASSERT_NE(sb, nullptr);
  ASSERT_EQ(sb->vals_size, 1u);
  EXPECT_EQ(sb->get_val(0), 2.0f);
  EXPECT_EQ(sb->get_appear100(0), 30.0f);
}

// A substitute none of whose call sites has a source block has no profile data,
// so it gets no source blocks rather than made-up hot ones.
TEST_F(OptimizeEnumsTest, substituteOfUnprofiledCallSitesHasNoSourceBlocks) {
  g_redex->set_sb_interaction_index({{"ColdStart", 0}});
  auto store = create_enum_store();
  add_name_callers(&store, {""});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);
  EXPECT_EQ(generated_method_source_block("redex$OE$name"), nullptr);
}

// With `disable_violation_fixes`, such a substitute gets a count of 1 in every
// interaction, as before.
TEST_F(OptimizeEnumsTest, substituteOfUnprofiledCallSitesIsHotWithoutFixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  g_redex->set_sb_interaction_index({{"ColdStart", 0}});
  auto store = create_enum_store();
  add_name_callers(&store, {""});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);
  const auto* sb = generated_method_source_block("redex$OE$name");
  ASSERT_NE(sb, nullptr);
  ASSERT_EQ(sb->vals_size, 1u);
  EXPECT_EQ(sb->get_val(0), 1.0f);
  EXPECT_EQ(sb->get_appear100(0), 1.0f);
}

// An enum with an instance kept only in its values array is not boxed, and the
// pass records why.
TEST_F(OptimizeEnumsTest, unstoredConstantKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  ClassCreator cc(DexType::make_type("LBaz;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  auto* values =
      dynamic_cast<DexField*>(DexField::make_field("LBaz;.$VALUES:[LBaz;"));
  values->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC);
  cc.add_field(values);
  auto* one = dynamic_cast<DexField*>(DexField::make_field("LBaz;.ONE:LBaz;"));
  one->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(one);
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LBaz;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LBaz;.<clinit>:()V"
     (
      (const-string "ONE")
      (move-result-pseudo-object v1)
      (const v2 0)
      (new-instance "LBaz;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2) "LBaz;.<init>:(Ljava/lang/String;I)V")
      (sput-object v3 "LBaz;.ONE:LBaz;")
      (const-string "TWO")
      (move-result-pseudo-object v1)
      (const v2 1)
      (new-instance "LBaz;")
      (move-result-pseudo-object v4)
      (invoke-direct (v4 v1 v2) "LBaz;.<init>:(Ljava/lang/String;I)V")
      (const v2 2)
      (new-array v2 "[LBaz;")
      (move-result-pseudo-object v0)
      (const v2 0)
      (aput-object v3 v0 v2)
      (const v2 1)
      (aput-object v4 v0 v2)
      (sput-object v0 "LBaz;.$VALUES:[LBaz;")
      (return-void)
     )
    )
  )"));
  auto* baz = cc.create();
  for (auto* m : baz->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  stores[0].add_classes({baz});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  auto dir = redex::make_tmp_dir("OptimizeEnumsTest%%%%%%%%");
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  conf.set_outdir(dir.path);
  manager.run_passes(stores, conf);

  EXPECT_EQ(baz->get_super_class(), type::java_lang_Enum());
  EXPECT_THAT(read_unsafe_enums(conf), HasSubstr("LBaz;: UnknownConstants\n"));
}

namespace {

void build_cfgs(const DexClass* cls) {
  for (auto* m : cls->get_all_methods()) {
    if (m->get_code() != nullptr && !m->get_code()->cfg_built()) {
      m->get_code()->build_cfg();
    }
  }
}

} // namespace

// An enum with more constants than `max_enum_size` allows is kept, for that
// reason.
TEST_F(OptimizeEnumsTest, enumWithTooManyConstantsIsKeptWithReason) {
  auto store = create_enum_store();
  const auto* bar = type_class(DexType::get_type("LBar;"));
  build_cfgs(bar);
  optimize_enums::Config roomy(100);
  auto attributes = std::get<optimize_enums::EnumAttributes>(
      optimize_enums::check_transformable(bar, roomy,
                                          TestReadSummaries().get()));
  optimize_enums::Config tight(
      static_cast<uint32_t>(attributes.m_constants_map.size() - 1));
  EXPECT_EQ(
      std::get<optimize_enums::UnsafeType>(optimize_enums::check_transformable(
          bar, tight, TestReadSummaries().get())),
      optimize_enums::UnsafeType::kTooManyConstants);
}

// An enum without <clinit>, as an enum without constants is left once passes
// delete its empty values array and then the empty <clinit>, is kept, and the
// pass records why.
TEST_F(OptimizeEnumsTest, enumWithoutClinitIsKept) {
  DexStoresVector stores({create_enum_store()});
  ClassCreator cc(DexType::make_type("LNoInit;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LNoInit;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  auto* no_init = cc.create();
  no_init->get_ctors().front()->get_code()->build_cfg();
  stores[0].add_classes({no_init});

  optimize_enums::OptimizeEnumsPass pass;
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"] =
      pass_option("box_enums_without_values_array", true);
  auto dir = redex::make_tmp_dir("OptimizeEnumsTest%%%%%%%%");
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  conf.set_outdir(dir.path);
  PassManager manager({&pass}, conf, RedexOptions{});
  manager.run_passes(stores, conf);

  EXPECT_EQ(no_init->get_super_class(), type::java_lang_Enum());
  EXPECT_THAT(read_unsafe_enums(conf),
              HasSubstr("LNoInit;: UnknownConstants\n"));
}

// One allocation instruction inside a loop can create both a named constant
// and an extra instance kept only in the values array.
TEST_F(OptimizeEnumsTest, repeatedAllocationSiteKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  ClassCreator cc(DexType::make_type("LLoopEnum;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LLoopEnum;.$VALUES:[LLoopEnum;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_field(
      DexField::make_field("LLoopEnum;.ONLY:LLoopEnum;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LLoopEnum;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoopEnum;.values:()[LLoopEnum;"
      (
        (sget-object "LLoopEnum;.$VALUES:[LLoopEnum;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LLoopEnum;.<clinit>:()V"
      (
        (const v4 0)
        (const v5 2)
        (new-array v5 "[LLoopEnum;")
        (move-result-pseudo-object v0)
        (:loop)
        (const-string "ONLY")
        (move-result-pseudo-object v1)
        (const v2 0)
        (new-instance "LLoopEnum;")
        (move-result-pseudo-object v3)
        (invoke-direct (v3 v1 v2) "LLoopEnum;.<init>:(Ljava/lang/String;I)V")
        (aput-object v3 v0 v4)
        (if-nez v4 :done)
        (const v4 1)
        (goto :loop)
        (:done)
        (sput-object v3 "LLoopEnum;.ONLY:LLoopEnum;")
        (sput-object v0 "LLoopEnum;.$VALUES:[LLoopEnum;")
        (return-void)
      )
    )
  )"));
  auto* loop_enum = cc.create();
  for (auto* method : loop_enum->get_all_methods()) {
    method->get_code()->build_cfg();
  }

  ClassCreator uc(DexType::make_type("LLoopUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  auto* count = assembler::method_from_string(R"(
    (method (public static) "LLoopUser;.count:()I"
      (
        (invoke-static () "LLoopEnum;.values:()[LLoopEnum;")
        (move-result-object v0)
        (array-length v0)
        (move-result-pseudo v1)
        (return v1)
      )
    )
  )");
  uc.add_method(count);
  auto* user = uc.create();
  count->get_code()->build_cfg();
  stores[0].add_classes({loop_enum, user});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  count->get_code()->build_cfg();

  EXPECT_EQ(loop_enum->get_super_class(), type::java_lang_Enum())
      << show(count->get_code()->cfg());
}

// A shrinker that ran on a library before Redex may have renamed `$VALUES`,
// for example to `zza`. The values array is still recognized by its type, so
// the enum is boxed.
TEST_F(OptimizeEnumsTest, renamedValuesFieldIsRecognized) {
  DexType::make_type(optimize_enums::KT_ENUM_ENTRIES_TYPE);
  DexStoresVector stores({create_enum_store("zza")});
  auto* bar = type_class(DexType::get_type("LBar;"));

  optimize_enums::OptimizeEnumsPass pass;
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"]["support_kt_19_enum_entries"] = true;
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  PassManager manager({&pass}, conf, RedexOptions{});
  manager.run_passes(stores, conf);

  EXPECT_EQ(bar->get_super_class(), type::java_lang_Object());
}

// Likewise Kotlin's `$ENTRIES`, renamed here to `zzb`, is recognized by its
// type and its synthetic access, so a field the code declares with the same
// type, like `@JvmField val all = entries` in the enum's companion, is not
// taken for it.
TEST_F(OptimizeEnumsTest, enumEntriesFieldIsRecognizedByTypeAndAccess) {
  ClassCreator cc(DexType::make_type("LKtEnum;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  auto* renamed =
      DexField::make_field("LKtEnum;.zzb:Lkotlin/enums/EnumEntries;")
          ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC);
  auto* declared =
      DexField::make_field("LKtEnum;.all:Lkotlin/enums/EnumEntries;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  cc.add_field(renamed);
  cc.add_field(declared);
  cc.create();

  EXPECT_TRUE(optimize_enums::is_enum_entries(renamed));
  EXPECT_FALSE(optimize_enums::is_enum_entries(declared));
}

namespace {

// Creates a Kotlin enum `type` with constants A and B and the synthetic
// `$VALUES` and `$ENTRIES` fields. Its `<clinit>` creates A in v3 and B in v4,
// stores the values array in v0 to `$VALUES`, and then runs `clinit_tail`.
DexClass* make_kotlin_enum(const std::string& type,
                           const std::string& clinit_tail) {
  DexType::make_type(optimize_enums::KT_ENUM_ENTRIES_TYPE);
  DexType::make_type("Lkotlin/enums/EnumEntriesList;");
  ClassCreator cc(DexType::make_type(type));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  for (const auto& name :
       {".$VALUES:[" + type,
        std::string(".$ENTRIES:Lkotlin/enums/EnumEntries;")}) {
    auto* synth = dynamic_cast<DexField*>(DexField::make_field(type + name));
    synth->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC);
    cc.add_field(synth);
  }
  for (const auto* name : {".A:", ".B:"}) {
    auto* constant =
        dynamic_cast<DexField*>(DexField::make_field(type + name + type));
    constant->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM);
    cc.add_field(constant);
  }
  const auto ctor = "\"" + type + ".<init>:(Ljava/lang/String;I)V\"";
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) )" + ctor + R"(
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) ")" + type + R"(.<clinit>:()V"
     (
      (const-string "A")
      (move-result-pseudo-object v1)
      (const v2 0)
      (new-instance ")" + type + R"(")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2) )" + ctor + R"()
      (sput-object v3 ")" + type + ".A:" + type +
                                              R"(")
      (const-string "B")
      (move-result-pseudo-object v1)
      (const v2 1)
      (new-instance ")" + type + R"(")
      (move-result-pseudo-object v4)
      (invoke-direct (v4 v1 v2) )" + ctor + R"()
      (sput-object v4 ")" + type + ".B:" + type +
                                              R"(")
      (const v2 2)
      (new-array v2 "[)" + type + R"(")
      (move-result-pseudo-object v0)
      (const v2 0)
      (aput-object v3 v0 v2)
      (const v2 1)
      (aput-object v4 v0 v2)
      (sput-object v0 ")" + type + ".$VALUES:[" +
                                              type + R"(")
      )" + clinit_tail + R"(
     )
    )
  )"));
  auto* cls = cc.create();
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return cls;
}

// The rest of kotlinc's `<clinit>` for `LMode;`: it builds `$ENTRIES` from
// `$VALUES`.
constexpr const char* KOTLINC_MODE_ENTRIES_CLINIT_TAIL = R"(
      (sget-object "LMode;.$VALUES:[LMode;")
      (move-result-pseudo-object v5)
      (check-cast v5 "[Ljava/lang/Enum;")
      (move-result-pseudo-object v5)
      (invoke-static (v5) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;")
      (move-result-object v5)
      (sput-object v5 "LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (return-void)
  )";

void run_optimize_enums_with_entries(DexStoresVector& stores,
                                     Json::Value options = Json::objectValue) {
  optimize_enums::OptimizeEnumsPass pass;
  if (!options.isMember("support_kt_19_enum_entries")) {
    options["support_kt_19_enum_entries"] = true;
  }
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"] = options;
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  PassManager manager({&pass}, conf, RedexOptions{});
  manager.run_passes(stores, conf);
}

} // namespace

// A keep rule on the values array, renamed here to `zza`, keeps the enum:
// boxing would delete the field.
TEST_F(OptimizeEnumsTest, keptRenamedValuesFieldKeepsEnum) {
  DexType::make_type(optimize_enums::KT_ENUM_ENTRIES_TYPE);
  DexStoresVector stores({create_enum_store("zza")});
  auto* bar = type_class(DexType::get_type("LBar;"));
  auto* values = DexField::get_field("LBar;.zza:[LBar;")->as_def();
  values->rstate.set_root();
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(bar->get_super_class(), type::java_lang_Enum());
  const auto& sfields = bar->get_sfields();
  EXPECT_NE(std::find(sfields.begin(), sfields.end(), values), sfields.end());
}

// A keep rule on Kotlin's `$ENTRIES`, renamed here to `zzb`, keeps the enum
// too.
TEST_F(OptimizeEnumsTest, keptRenamedEntriesFieldKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", R"(
      (sget-object "LMode;.$VALUES:[LMode;")
      (move-result-pseudo-object v5)
      (check-cast v5 "[Ljava/lang/Enum;")
      (move-result-pseudo-object v5)
      (invoke-static (v5) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;")
      (move-result-object v5)
      (sput-object v5 "LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (return-void)
  )");
  auto* entries =
      DexField::get_field("LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
          ->as_def();
  DexFieldSpec renamed(nullptr, DexString::make_string("zzb"), nullptr);
  entries->change(renamed);
  entries->rstate.set_root();
  stores[0].add_classes({mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Enum());
  const auto& sfields = mode->get_sfields();
  EXPECT_NE(std::find(sfields.begin(), sfields.end(), entries), sfields.end());
}

// Only Kotlin's factory, whose return type ResolveRefsPass may specialize to
// `EnumEntriesList`, builds `$ENTRIES`. A method with the same name and
// arguments but another return type is other code, which the cleanup of
// `<clinit>` must not take to be free of side effects.
TEST_F(OptimizeEnumsTest, enumEntriesFactoryIsMatchedByItsReturnType) {
  EXPECT_TRUE(optimize_enums::is_kt_enum_entries_factory(DexMethod::make_method(
      "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/"
      "enums/EnumEntries;")));
  EXPECT_TRUE(optimize_enums::is_kt_enum_entries_factory(DexMethod::make_method(
      "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/"
      "enums/EnumEntriesList;")));
  EXPECT_FALSE(
      optimize_enums::is_kt_enum_entries_factory(DexMethod::make_method(
          "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)I")));
}

// A Kotlin enum whose `<clinit>` reads `$VALUES` back, casts it to `Enum[]`
// and passes it to the `enumEntries` factory, as kotlinc emits it, is boxed.
TEST_F(OptimizeEnumsTest, kotlincEnumEntriesFactoryIsRemoved) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", KOTLINC_MODE_ENTRIES_CLINIT_TAIL);
  stores[0].add_classes({mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Object());
}

// A keep rule preserves a field for code Redex does not see, such as JNI or
// reflection. The transformation deletes an enum's constants and its
// synthetic `$VALUES` and `$ENTRIES` fields, so it must leave such an enum
// alone.
TEST_F(OptimizeEnumsTest, keptEnumEntriesFieldKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", KOTLINC_MODE_ENTRIES_CLINIT_TAIL);
  stores[0].add_classes({mode});
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers class Mode {
      static kotlin.enums.EnumEntries *;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Enum());
  EXPECT_NE(mode->find_sfield("$ENTRIES",
                              DexType::get_type("Lkotlin/enums/EnumEntries;")),
            nullptr);
}

TEST_F(OptimizeEnumsTest, keptEnumConstantKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers class Bar {
      public static Bar Y;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  run_optimize_enums_with_entries(stores);

  const auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_EQ(bar->get_super_class(), type::java_lang_Enum());
  EXPECT_NE(bar->find_sfield("Y", bar->get_type()), nullptr);
}

// `allowobfuscation` lets Redex rename the field, not delete it.
TEST_F(OptimizeEnumsTest, keptRenamableValuesFieldKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers,allowobfuscation class Bar {
      static Bar[] *;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  run_optimize_enums_with_entries(stores);

  const auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_EQ(bar->get_super_class(), type::java_lang_Enum());
  EXPECT_NE(bar->find_sfield("$VALUES", type::make_array_type(bar->get_type())),
            nullptr);
}

namespace {

// Adds `class Holder { static Bar held = Bar.Y; }` and returns `held`.
DexField* add_holder_of_bar(DexStoresVector& stores) {
  ClassCreator hc(DexType::make_type("LHolder;"));
  hc.set_super(type::java_lang_Object());
  hc.set_access(ACC_PUBLIC);
  auto* held =
      DexField::make_field("LHolder;.held:LBar;")->make_concrete(ACC_STATIC);
  hc.add_field(held);
  auto* clinit = assembler::method_from_string(R"(
    (method (static constructor) "LHolder;.<clinit>:()V"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (sput-object v0 "LHolder;.held:LBar;")
        (return-void)
      )
    )
  )");
  hc.add_method(clinit);
  clinit->get_code()->build_cfg();
  stores[0].add_classes({hc.create()});
  return held;
}

} // namespace

// Boxing retypes every field of the enum's type to `Integer`. A keep rule on
// such a field in another class keeps its type, even when it lets Redex rename
// the field, so the enum stays.
TEST_F(OptimizeEnumsTest, keptRenamableFieldOfEnumTypeKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* held = add_holder_of_bar(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers,allowobfuscation class Holder {
      static Bar held;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  ASSERT_TRUE(can_rename(held));
  ASSERT_FALSE(can_delete(held));
  run_optimize_enums_with_entries(stores);

  const auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_EQ(bar->get_super_class(), type::java_lang_Enum());
  EXPECT_EQ(held->get_type(), bar->get_type());
}

// A rule with both `allowshrinking` and `allowobfuscation` lets Redex change
// the field, so the enum is still boxed and `held` becomes an `Integer`.
TEST_F(OptimizeEnumsTest, shrinkableRenamableFieldOfEnumTypeAllowsBoxing) {
  DexStoresVector stores({create_enum_store()});
  auto* held = add_holder_of_bar(stores);
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers,allowshrinking,allowobfuscation class Holder {
      static Bar held;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  ASSERT_TRUE(can_rename(held));
  ASSERT_TRUE(can_delete(held));
  run_optimize_enums_with_entries(stores);

  EXPECT_NE(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(held->get_type(), type::java_lang_Integer());
}

// The same for a field of the enum's array type: boxing would retype
// `static Bar[] held;` to `Integer[]`.
TEST_F(OptimizeEnumsTest, keptRenamableFieldOfEnumArrayTypeKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  ClassCreator hc(DexType::make_type("LHolder;"));
  hc.set_super(type::java_lang_Object());
  hc.set_access(ACC_PUBLIC);
  auto* held =
      DexField::make_field("LHolder;.held:[LBar;")->make_concrete(ACC_STATIC);
  hc.add_field(held);
  stores[0].add_classes({hc.create()});
  auto pg_config = process_and_get_proguard_config(stores[0].get_dexen(), R"(
    -keepclassmembers,allowobfuscation class Holder {
      static Bar[] held;
    }
  )");
  ASSERT_TRUE(pg_config->ok);
  ASSERT_TRUE(can_rename(held));
  ASSERT_FALSE(can_delete(held));
  run_optimize_enums_with_entries(stores);

  auto* bar_type = DexType::get_type("LBar;");
  EXPECT_EQ(type_class(bar_type)->get_super_class(), type::java_lang_Enum());
  EXPECT_EQ(held->get_type(), type::make_array_type(bar_type));
}

// The same enum keeps its `$ENTRIES` when the app's copy of the factory is
// marked `no_optimizations`: its code may not be what runs, so it may do more
// than allocate, and deleting the call could drop that.
TEST_F(OptimizeEnumsTest, untrustedEnumEntriesFactoryKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  ClassCreator kc(DexType::make_type("Lkotlin/enums/EnumEntriesKt;"));
  kc.set_super(type::java_lang_Object());
  kc.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* factory = assembler::method_from_string(R"(
    (method (public static) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;"
      (
        (load-param-object v0)
        (sget "Lkotlin/enums/EnumEntriesKt;.calls:I")
        (move-result-pseudo v1)
        (add-int/lit v1 v1 1)
        (sput v1 "Lkotlin/enums/EnumEntriesKt;.calls:I")
        (const v1 0)
        (return-object v1)
      )
    )
  )");
  factory->rstate.set_no_optimizations();
  kc.add_method(factory);
  auto* calls = dynamic_cast<DexField*>(
      DexField::make_field("Lkotlin/enums/EnumEntriesKt;.calls:I"));
  calls->make_concrete(ACC_PUBLIC | ACC_STATIC);
  kc.add_field(calls);
  factory->get_code()->build_cfg();
  auto* mode = make_kotlin_enum("LMode;", KOTLINC_MODE_ENTRIES_CLINIT_TAIL);
  stores[0].add_classes({kc.create(), mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Enum());
}

// A Kotlin enum whose `<clinit>` calls the `enumEntries` factory through a
// reference with a specialized return type, as ResolveRefsPass leaves it, is
// boxed, and the factory call goes away with the `$ENTRIES` field it fed.
TEST_F(OptimizeEnumsTest, specializedEnumEntriesFactoryIsRemoved) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", R"(
      (invoke-static (v0) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntriesList;")
      (move-result-object v5)
      (sput-object v5 "LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (return-void)
  )");
  stores[0].add_classes({mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Object());
  auto* clinit = mode->get_clinit();
  if (clinit != nullptr) {
    for (const auto& mie :
         cfg::InstructionIterable(clinit->get_code()->cfg())) {
      EXPECT_FALSE(mie.insn->has_method() &&
                   mie.insn->get_method()->str() == "enumEntries")
          << show(mie.insn);
    }
  }
}

// A Kotlin enum whose companion object reads `entries`, like
//
//   enum class Tab { HOME, SEARCH; companion object { val COUNT = entries.size
//   } }
//
// reads `$ENTRIES` in `<clinit>` once MethodInlinePass has inlined the
// `getEntries()` accessor. The read would outlive the deleted field, so the
// enum is not boxed.
TEST_F(OptimizeEnumsTest, enumEntriesReadInClinitKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* tab = make_kotlin_enum("LTab;", R"(
      (invoke-static (v0) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;")
      (move-result-object v5)
      (sput-object v5 "LTab;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (sget-object "LTab;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (move-result-pseudo-object v6)
      (invoke-interface (v6) "Lkotlin/enums/EnumEntries;.size:()I")
      (move-result v7)
      (sput v7 "LTabCompanion;.COUNT:I")
      (return-void)
  )");
  stores[0].add_classes({tab});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(tab->get_super_class(), type::java_lang_Enum());
}

// A read of the values array field in `<clinit>` that does not build
// `$ENTRIES` would outlive the deleted field, so the enum is not boxed.
// Defensive: kotlinc and javac read the field there only for `$ENTRIES`.
TEST_F(OptimizeEnumsTest, valuesFieldReadInClinitKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* tab = make_kotlin_enum("LTab;", R"(
      (sget-object "LTab;.$VALUES:[LTab;")
      (move-result-pseudo-object v5)
      (array-length v5)
      (move-result-pseudo v6)
      (sput v6 "LTabCompanion;.COUNT:I")
      (return-void)
  )");
  stores[0].add_classes({tab});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(tab->get_super_class(), type::java_lang_Enum());
}

// The values array passed as `Enum[]` to anything but the `enumEntries`
// factory or the `EnumEntriesList` constructor would receive boxed integers,
// so the enum is not boxed. Defensive: kotlinc passes it only to the factory.
TEST_F(OptimizeEnumsTest, valuesArrayPassedAsEnumArrayKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* reg = make_kotlin_enum("LReg;", R"(
      (invoke-static (v0) "LRegistry;.register:([Ljava/lang/Enum;)V")
      (return-void)
  )");
  stores[0].add_classes({reg});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(reg->get_super_class(), type::java_lang_Enum());
}

// The enum `Flag` that an earlier OptimizeEnums run kept and whose unused
// `values()` it deleted, which leaves a write-only values array that
// RemoveUnusedFieldsPass then deletes:
//
//   enum Flag { A, B }  // `values()` and `$VALUES` are gone
DexClass* make_enum_without_values_array() {
  ClassCreator cc(DexType::make_type("LFlag;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  for (const auto* name : {"LFlag;.A:LFlag;", "LFlag;.B:LFlag;"}) {
    auto* constant = dynamic_cast<DexField*>(DexField::make_field(name));
    constant->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM);
    cc.add_field(constant);
  }
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LFlag;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LFlag;.<clinit>:()V"
     (
      (const-string "A")
      (move-result-pseudo-object v1)
      (const v2 0)
      (new-instance "LFlag;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2) "LFlag;.<init>:(Ljava/lang/String;I)V")
      (sput-object v3 "LFlag;.A:LFlag;")
      (const-string "B")
      (move-result-pseudo-object v1)
      (const v2 1)
      (new-instance "LFlag;")
      (move-result-pseudo-object v4)
      (invoke-direct (v4 v1 v2) "LFlag;.<init>:(Ljava/lang/String;I)V")
      (sput-object v4 "LFlag;.B:LFlag;")
      (return-void)
     )
    )
  )"));
  auto* flag = cc.create();
  for (auto* m : flag->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return flag;
}

// Nothing reads the deleted values array of `Flag`, so a later run may box the
// enum.
TEST_F(OptimizeEnumsTest, secondRunBoxesEnumWithoutValuesArray) {
  DexStoresVector stores({create_enum_store()});
  auto* flag = make_enum_without_values_array();
  stores[0].add_classes({flag});
  run_optimize_enums_with_entries(
      stores, pass_option("box_enums_without_values_array", true));
  EXPECT_EQ(flag->get_super_class(), type::java_lang_Object());
}

// Without `box_enums_without_values_array`, `Flag` stays an enum for that
// reason alone.
TEST_F(OptimizeEnumsTest, enumWithoutValuesArrayStaysEnumWhenOptionIsOff) {
  DexStoresVector stores({create_enum_store()});
  auto* flag = make_enum_without_values_array();
  stores[0].add_classes({flag});
  run_optimize_enums_with_entries(
      stores, pass_option("box_enums_without_values_array", false));
  EXPECT_EQ(flag->get_super_class(), type::java_lang_Enum());
}

namespace {

// Adds the Kotlin enums Done and Reg to `stores`, and a class User with
// `methods` and with `leak()`, which passes Reg.A to a method Redex does not
// know, so OptimizeEnumsPass keeps Reg while `leak()` exists. Returns `leak()`.
DexMethod* add_done_reg_and_user(DexStoresVector& stores,
                                 const std::vector<std::string>& methods) {
  auto* done = make_kotlin_enum("LDone;", "(return-void)");
  auto* reg = make_kotlin_enum("LReg;", "(return-void)");
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  auto* leak = assembler::method_from_string(R"(
    (method (public static) "LUser;.leak:()V"
      (
        (sget-object "LReg;.A:LReg;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LRegistry;.register:(Ljava/lang/Object;)V")
        (return-void)
      )
    )
  )");
  uc.add_method(leak);
  for (const auto& method : methods) {
    uc.add_method(assembler::method_from_string(method));
  }
  auto* user = uc.create();
  for (auto* m : user->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  stores[0].add_classes({done, reg, user});
  return leak;
}

// The class of the first static field `method` reads: after OptimizeEnumsPass
// rewrote `method`, the holder of the constant it boxed.
const DexType* read_holder(DexMethod* method) {
  cfg::ScopedCFG cfg(method->get_code());
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (opcode::is_an_sget(mie.insn->opcode())) {
      return mie.insn->get_field()->get_class();
    }
  }
  return nullptr;
}

// Stands in for the passes that run between two OptimizeEnumsPass runs, and
// can rewrite the code the second run sees.
class InBetweenPass : public Pass {
 public:
  explicit InBetweenPass(std::function<void(ConfigFiles&)> fn)
      : Pass("InBetweenPass"), m_fn(std::move(fn)) {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return {};
  }

  void run_pass(DexStoresVector&, ConfigFiles& conf, PassManager&) override {
    m_fn(conf);
  }

 private:
  std::function<void(ConfigFiles&)> m_fn;
};

// Runs OptimizeEnumsPass the way a pipeline that lists it twice does: one
// PassManager runs the same pass object twice, and `in_between` runs between
// the two runs, when the metafiles hold what the first run wrote. Returns the
// redex-unsafe-enums.txt that the second run leaves.
std::string run_optimize_enums_twice(
    DexStoresVector& stores,
    const std::function<void(ConfigFiles&)>& in_between) {
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"]["support_kt_19_enum_entries"] = true;
  for (const auto* name :
       {"OptimizeEnumsPass", "InBetweenPass", "OptimizeEnumsPass"}) {
    conf_obj["redex"]["passes"].append(name);
  }
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  auto dir = redex::make_tmp_dir("OptimizeEnumsTest%%%%%%%%");
  conf.set_outdir(dir.path);
  optimize_enums::OptimizeEnumsPass pass;
  InBetweenPass in_between_pass(in_between);
  PassManager manager({&pass, &in_between_pass}, conf, RedexOptions{});
  manager.run_passes(stores, conf);
  return read_unsafe_enums(conf);
}

} // namespace

// A second run boxes an enum the first run had to keep, once the passes in
// between removed the code that made it unsafe, as inlining and dead code
// removal do.
TEST_F(OptimizeEnumsTest, secondRunBoxesWhatFirstKept) {
  DexStoresVector stores({create_enum_store()});
  auto* leak = add_done_reg_and_user(stores, {});
  auto* reg = type_class(DexType::get_type("LReg;"));
  run_optimize_enums_twice(stores, [&](ConfigFiles&) {
    EXPECT_EQ(reg->get_super_class(), type::java_lang_Enum());
    type_class(DexType::get_type("LUser;"))->remove_method(leak);
  });
  EXPECT_EQ(reg->get_super_class(), type::java_lang_Object());
}

// Each run gives the constants it boxes its own holder class, and the second
// run keeps the first run's holder and the reads the first run rewrote.
TEST_F(OptimizeEnumsTest, bothRunsBoxWithTheirOwnHolders) {
  DexStoresVector stores({create_enum_store()});
  auto* leak = add_done_reg_and_user(stores, {R"(
    (method (public static) "LUser;.done:()LDone;"
      (
        (sget-object "LDone;.A:LDone;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )",
                                              R"(
    (method (public static) "LUser;.reg:()LReg;"
      (
        (sget-object "LReg;.A:LReg;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"});
  // Boxing rewrites these methods' signatures, so hold on to the methods.
  auto* done_method = DexMethod::get_method("LUser;.done:()LDone;")->as_def();
  auto* reg_method = DexMethod::get_method("LUser;.reg:()LReg;")->as_def();
  const DexType* first_holder = nullptr;
  run_optimize_enums_twice(stores, [&](ConfigFiles&) {
    EXPECT_EQ(type_class(DexType::get_type("LDone;"))->get_super_class(),
              type::java_lang_Object());
    EXPECT_EQ(type_class(DexType::get_type("LReg;"))->get_super_class(),
              type::java_lang_Enum());
    first_holder = read_holder(done_method);
    type_class(DexType::get_type("LUser;"))->remove_method(leak);
  });
  ASSERT_NE(first_holder, nullptr);
  EXPECT_EQ(type_class(DexType::get_type("LReg;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_EQ(read_holder(done_method), first_holder);
  const auto scope = build_class_scope(stores);
  EXPECT_NE(std::find(scope.begin(), scope.end(), type_class(first_holder)),
            scope.end());
  const auto* second_holder = read_holder(reg_method);
  ASSERT_NE(second_holder, nullptr);
  EXPECT_NE(second_holder, first_holder);
  EXPECT_NE(std::find(scope.begin(), scope.end(), type_class(second_holder)),
            scope.end());
}

// static boolean same() { return (Object) Done.A == (Object) Reg.A; }
// A constant an earlier run boxed is an Integer, so == against it keeps the
// enum: equal ordinals would compare equal through the cached Integers. The
// second run applies its rule for a comparison with any Integer; nothing marks
// what the first run boxed.
TEST_F(OptimizeEnumsTest, comparisonWithEarlierBoxedConstantKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* leak = add_done_reg_and_user(stores, {R"(
    (method (public static) "LUser;.same:()Z"
      (
        (sget-object "LDone;.A:LDone;")
        (move-result-pseudo-object v0)
        (sget-object "LReg;.A:LReg;")
        (move-result-pseudo-object v1)
        (const v2 0)
        (if-ne v0 v1 :different)
        (const v2 1)
        (:different)
        (return v2)
      )
    )
  )"});
  const auto report = run_optimize_enums_twice(stores, [&](ConfigFiles&) {
    EXPECT_EQ(type_class(DexType::get_type("LDone;"))->get_super_class(),
              type::java_lang_Object());
    type_class(DexType::get_type("LUser;"))->remove_method(leak);
  });
  EXPECT_EQ(type_class(DexType::get_type("LReg;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_THAT(report, HasSubstr("LReg;: UsageComparedByIdentity\n"));
}

// static void log(Done d) {}
// static void log(Reg r) {}
// static void both() { log(Done.A); log(Reg.A); }
// The first run turns log(Done) into log(Integer). When the second run boxes
// Reg, log(Reg) needs that signature too, so it must get another one, and
// each call must still reach its own method.
TEST_F(OptimizeEnumsTest, secondRunKeepsSignaturesApartFromFirstRun) {
  DexStoresVector stores({create_enum_store()});
  auto* leak = add_done_reg_and_user(stores, {R"(
    (method (public static) "LUser;.log:(LDone;)V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )",
                                              R"(
    (method (public static) "LUser;.log:(LReg;)V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )",
                                              R"(
    (method (public static) "LUser;.both:()V"
      (
        (sget-object "LDone;.A:LDone;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LUser;.log:(LDone;)V")
        (sget-object "LReg;.A:LReg;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LUser;.log:(LReg;)V")
        (return-void)
      )
    )
  )"});
  // Boxing rewrites these methods' signatures, so hold on to the methods.
  auto* log_done = DexMethod::get_method("LUser;.log:(LDone;)V")->as_def();
  auto* log_reg = DexMethod::get_method("LUser;.log:(LReg;)V")->as_def();
  auto* both = DexMethod::get_method("LUser;.both:()V")->as_def();
  run_optimize_enums_twice(stores, [&](ConfigFiles&) {
    EXPECT_EQ(type_class(DexType::get_type("LDone;"))->get_super_class(),
              type::java_lang_Object());
    type_class(DexType::get_type("LUser;"))->remove_method(leak);
  });
  EXPECT_EQ(type_class(DexType::get_type("LReg;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_FALSE(log_done->get_name() == log_reg->get_name() &&
               log_done->get_proto() == log_reg->get_proto());
  std::vector<const DexMethodRef*> callees;
  for (const auto& mie : InstructionIterable(*both->get_code())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
      callees.push_back(mie.insn->get_method());
    }
  }
  EXPECT_EQ(callees, (std::vector<const DexMethodRef*>{log_done, log_reg}));
}

// enum Inlined { A, B } after MethodInlinePass inlined its constructor into
// <clinit>: each `new Inlined` is initialized by a direct call to Enum.<init>.
// A run after inlining, like the second one in the pipeline, meets this shape.
// The call passes the enum as the receiver of a supertype's method, so the
// enum stays an enum (UsageCastThisPointer; reject_enums_for_relaxed_inits
// rejects it too). The enum Control, which keeps its constructor, is boxed by
// the first run.
TEST_F(OptimizeEnumsTest, enumWithInlinedConstructorStaysEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* control = make_kotlin_enum("LControl;", "(return-void)");
  auto* inlined = make_kotlin_enum("LInlined;", "(return-void)");
  auto* enum_init =
      DexMethod::make_method("Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V");
  auto* inlined_init =
      DexMethod::get_method("LInlined;.<init>:(Ljava/lang/String;I)V");
  size_t inlined_calls = 0;
  cfg::ScopedCFG clinit_cfg(inlined->get_clinit()->get_code());
  for (auto& mie : cfg::InstructionIterable(*clinit_cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_DIRECT &&
        mie.insn->get_method() == inlined_init) {
      mie.insn->set_method(enum_init);
      ++inlined_calls;
    }
  }
  ASSERT_EQ(inlined_calls, 2u);
  stores[0].add_classes({control, inlined});
  const auto report = run_optimize_enums_twice(stores, [](ConfigFiles&) {});
  EXPECT_EQ(control->get_super_class(), type::java_lang_Object());
  EXPECT_EQ(inlined->get_super_class(), type::java_lang_Enum());
  EXPECT_THAT(report, HasSubstr("LInlined;: UsageCastThisPointer\n"));
}

// Each run replaces the previous run's list of rejected candidates: a second
// run that rejects Reg again writes the same list, and a second run that
// boxes Reg does not list it.
TEST_F(OptimizeEnumsTest, eachRunReplacesTheUnsafeEnumsReport) {
  DexStoresVector stores({create_enum_store()});
  auto* leak = add_done_reg_and_user(stores, {});
  std::string first;
  auto second = run_optimize_enums_twice(
      stores, [&](ConfigFiles& conf) { first = read_unsafe_enums(conf); });
  EXPECT_THAT(first, HasSubstr("LReg;:"));
  EXPECT_EQ(second, first);

  second = run_optimize_enums_twice(stores, [&](ConfigFiles& conf) {
    first = read_unsafe_enums(conf);
    type_class(DexType::get_type("LUser;"))->remove_method(leak);
  });
  EXPECT_THAT(first, HasSubstr("LReg;:"));
  EXPECT_THAT(second, Not(HasSubstr("LReg;:")));
  EXPECT_EQ(type_class(DexType::get_type("LReg;"))->get_super_class(),
            type::java_lang_Object());
}

// An `EnumEntries` that the factory builds from the values array and that
// `<clinit>` stores anywhere but in `$ENTRIES` stays alive and would wrap
// boxed integers, so the enum is not boxed. Defensive: kotlinc stores it only
// in `$ENTRIES`.
TEST_F(OptimizeEnumsTest, escapingEnumEntriesKeepsEnum) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", R"(
      (invoke-static (v0) "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;")
      (move-result-object v5)
      (sput-object v5 "LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (sput-object v5 "LHolder;.ENTRIES:Lkotlin/enums/EnumEntries;")
      (return-void)
  )");
  stores[0].add_classes({mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Enum());
}

// A Kotlin enum whose `<clinit>` has the `enumEntries` factory inlined, as
// MethodInlinePass leaves it, is boxed, and the `EnumEntriesList` goes away
// with the `$ENTRIES` field it fed.
TEST_F(OptimizeEnumsTest, inlinedEnumEntriesFactoryIsRemoved) {
  DexStoresVector stores({create_enum_store()});
  auto* mode = make_kotlin_enum("LMode;", R"(
      (new-instance "Lkotlin/enums/EnumEntriesList;")
      (move-result-pseudo-object v5)
      (invoke-direct (v5 v0) "Lkotlin/enums/EnumEntriesList;.<init>:([Ljava/lang/Enum;)V")
      (sput-object v5 "LMode;.$ENTRIES:Lkotlin/enums/EnumEntries;")
      (return-void)
  )");
  stores[0].add_classes({mode});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Object());
  auto* clinit = mode->get_clinit();
  if (clinit != nullptr) {
    for (const auto& mie :
         cfg::InstructionIterable(clinit->get_code()->cfg())) {
      EXPECT_FALSE(mie.insn->has_type() && mie.insn->get_type()->str() ==
                                               "Lkotlin/enums/EnumEntriesList;")
          << show(mie.insn);
    }
  }
}

// When a candidate enum is unsafe for several reasons across different methods,
// every reason must be recorded -- not just whichever one a worker thread
// happened to observe first. `reject_unsafe_enums` runs the usage analysis in
// parallel; before it stopped gating analysis on rejection progress, once Bar
// was rejected by one method the other referencing method was skipped and its
// reason was dropped, making the reported reasons depend on thread scheduling.
TEST_F(OptimizeEnumsTest, rejectionReasonsAreComplete) {
  auto store = create_enum_store();

  // `LUser;` uses Bar unsafely in two separate methods, each triggering a
  // distinct rejection reason: const-class -> kUsageUsedAsClassObject and
  // instance-of -> kUsageUsedInInstanceOf.
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use_as_class:()Ljava/lang/Class;"
      (
        (const-class "LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use_instance_of:(Ljava/lang/Object;)Z"
      (
        (load-param-object v0)
        (instance-of v0 "LBar;")
        (move-result-pseudo v1)
        (return v1)
      )
    )
  )"));
  store.add_classes({uc.create()});

  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  // reject_unsafe_enums (via reject_enums_for_relaxed_inits) walks the code of
  // every method, so all must have their CFG built.
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  ASSERT_NE(bar_type, nullptr);

  const std::set<optimize_enums::UnsafeType> kExpectedReasons = {
      optimize_enums::UnsafeType::kUsageUsedAsClassObject,
      optimize_enums::UnsafeType::kUsageUsedInInstanceOf};

  // The reasons are collected by a parallel walk, so repeat the analysis a few
  // times to exercise different thread schedulings: the fix must yield the same
  // complete reason set on every run, not a scheduling-dependent subset. The
  // count is kept small on purpose -- each iteration spins up the parallel
  // walkers, which is expensive under sanitizers/debug builds, and a handful of
  // iterations is enough to shake out scheduling differences.
  for (size_t iteration = 0; iteration < 10; ++iteration) {
    optimize_enums::Config config(100);
    config.candidate_enums.insert(bar_type);

    auto bar_reasons = rejection_reasons(scope, &config, bar_type);

    EXPECT_EQ(bar_reasons, kExpectedReasons) << "iteration " << iteration;
    // The enum is rejected -- outcome is unchanged by the determinism fix.
    EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u)
        << "iteration " << iteration;
  }
}

// `Outer` stays an enum, since code uses its class object, and its
// constructor ignores a parameter of type `Enum`:
//
//   enum Outer {
//     A(Bar.Y);
//     Outer(Enum<?> tag) {}
//   }
//
// `<clinit>` passes `Bar.Y` to that parameter, so `Bar` must stay an enum too:
// boxed, it would pass an `Integer` where an `Enum` is expected.
TEST_F(OptimizeEnumsTest, enumPassedToConstructorAsWiderTypeStaysEnum) {
  auto store = create_enum_store();
  ClassCreator cc(DexType::make_type("LOuter;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LOuter;.$VALUES:[LOuter;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_field(
      DexField::make_field("LOuter;.A:LOuter;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Enum;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((sget-object "LBar;.Y:LBar;")
       (move-result-pseudo-object v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Enum;)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )"));
  auto* outer = cc.create();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use_as_class:()Ljava/lang/Class;"
      ((const-class "LOuter;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )"));
  store.add_classes({outer, uc.create()});
  DexStoresVector stores({std::move(store)});
  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(outer->get_super_class(), type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
}

namespace {
/* Run the pass on Bar and a class `LRows;` whose method `show` takes a
`Bar[][] rows` and formats what `read` reads from it, like

  static String show(Bar[][] rows) { return String.valueOf(rows[0][0]); }

Returns `show` after the pass. */
DexMethod* run_pass_on_two_dimensional_array_user(const std::string& read) {
  auto store = create_enum_store();
  ClassCreator rc(DexType::make_type("LRows;"));
  rc.set_super(type::java_lang_Object());
  rc.set_access(ACC_PUBLIC);
  rc.add_method(assembler::method_from_string(R"(
    (method (public static) "LRows;.show:([[LBar;)Ljava/lang/String;"
      (
        (load-param-object v0)
        (const v1 0)
)" + read + R"(
        (invoke-static (v2) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
        (move-result-object v3)
        (return-object v3)
      )
    )
  )"));
  auto* rows = rc.create();
  store.add_classes({rows});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);
  // Boxing Bar changes the proto of `show`, the only method of `LRows;`.
  auto* show = only(rows->get_dmethods());
  show->get_code()->build_cfg();
  return show;
}
} // namespace

// `String.valueOf(rows[0])` hands a whole row, a `Bar[]`, to code that sees it
// as an Object, so Bar must stay an enum.
TEST_F(OptimizeEnumsTest, rowOfTwoDimensionalArrayFormattedAsObjectKeepsEnum) {
  run_pass_on_two_dimensional_array_user(R"(
        (aget-object v0 v1)
        (move-result-pseudo-object v2)
  )");
  EXPECT_TRUE(is_enum(type_class(DexType::get_type("LBar;"))));
}

// `String.valueOf(rows[0][0])` formats one constant, so once Bar is boxed it
// must still print the constant's name, not its ordinal.
TEST_F(OptimizeEnumsTest, constantOfTwoDimensionalArrayIsFormattedByName) {
  auto* method = run_pass_on_two_dimensional_array_user(R"(
        (aget-object v0 v1)
        (move-result-pseudo-object v2)
        (aget-object v2 v1)
        (move-result-pseudo-object v2)
  )");
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  size_t name_helpers = 0;
  for (const auto& mie : cfg::InstructionIterable(method->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
        mie.insn->get_method()->get_name()->str() ==
            "redex$OE$String_valueOf") {
      ++name_helpers;
    }
  }
  EXPECT_EQ(name_helpers, 1u) << show(method->get_code()->cfg());
}

namespace {
// Runs the pass on Bar and a class `LRows;` with `make`, which returns a
// `Bar[][]`, and returns `make` after the pass.
DexMethod* run_pass_on_rows_maker(const std::string& make) {
  auto store = create_enum_store();
  ClassCreator rc(DexType::make_type("LRows;"));
  rc.set_super(type::java_lang_Object());
  rc.set_access(ACC_PUBLIC);
  rc.add_method(assembler::method_from_string(make));
  auto* rows = rc.create();
  store.add_classes({rows});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  return only(rows->get_dmethods());
}
} // namespace

// `Bar[][] rows = {new Bar[] {Bar.Y}};` stores a row, a `Bar[]`, into the
// `Bar[][]`, so every value stays a Bar, and Bar is boxed in both array types.
TEST_F(OptimizeEnumsTest, rowStoredIntoTwoDimensionalArrayLetsEnumBeBoxed) {
  auto* make = run_pass_on_rows_maker(R"(
    (method (public static) "LRows;.make:()[[LBar;"
      (
        (const v0 1)
        (new-array v0 "[[LBar;")
        (move-result-pseudo-object v1)
        (new-array v0 "[LBar;")
        (move-result-pseudo-object v2)
        (const v3 0)
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v4)
        (aput-object v4 v2 v3)
        (aput-object v2 v1 v3)
        (return-object v1)
      )
    )
  )");
  EXPECT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  EXPECT_EQ(show(make->get_proto()->get_rtype()), "[[Ljava/lang/Integer;");
  make->get_code()->build_cfg();
  for (const auto& mie : cfg::InstructionIterable(make->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_NEW_ARRAY) {
      EXPECT_EQ(type::make_array_element_type(mie.insn->get_type()),
                type::java_lang_Integer());
    }
  }
}

// `Bar[] row = {Bar.Y};` with the array built by filled-new-array: Bar is
// boxed, so the array becomes an `Integer[]`.
TEST_F(OptimizeEnumsTest, arrayBuiltByFilledNewArrayIsBoxed) {
  auto* make = run_pass_on_rows_maker(R"(
    (method (public static) "LRows;.make:()[LBar;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (filled-new-array (v0) "[LBar;")
        (move-result-object v1)
        (return-object v1)
      )
    )
  )");
  EXPECT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  make->get_code()->build_cfg();
  for (const auto& mie : cfg::InstructionIterable(make->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_FILLED_NEW_ARRAY) {
      EXPECT_EQ(show(mie.insn->get_type()), "[Ljava/lang/Integer;");
    }
  }
}

/* Run the usage analysis with `LUser;.x_of_y`, which reads `Bar.Y.x`, and
return the reasons that keep Bar, or an empty set if Bar can be boxed. */
std::set<optimize_enums::UnsafeType> reasons_with_user_method(
    bool no_optimizations) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  auto* user = assembler::method_from_string(R"(
    (method (public static) "LUser;.x_of_y:()I"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (iget v0 "LBar;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  if (no_optimizations) {
    user->rstate.set_no_optimizations();
  }
  uc.add_method(user);
  store.add_classes({uc.create()});

  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  std::mutex reasons_mutex;
  std::set<optimize_enums::UnsafeType> bar_reasons;
  optimize_enums::reject_unsafe_enums(
      scope, &config, [&](const DexType* type, optimize_enums::UnsafeType u) {
        std::lock_guard<std::mutex> lock(reasons_mutex);
        if (type == bar_type) {
          bar_reasons.insert(u);
        }
      });
  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type) == 0,
            !bar_reasons.empty());
  return bar_reasons;
}

// Redex must not change a method marked `no_optimizations`, and boxing an enum
// would rewrite every method that refers to it, so such a method keeps the
// enum.
TEST_F(OptimizeEnumsTest, noOptimizationsMethodKeepsEnum) {
  EXPECT_EQ(reasons_with_user_method(/* no_optimizations */ true),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageNoOptimizationsMethod});
}

TEST_F(OptimizeEnumsTest, optimizableMethodLetsEnumBeBoxed) {
  EXPECT_TRUE(reasons_with_user_method(/* no_optimizations */ false).empty());
}

/* Run the pass with `LUser;.use`, which reads `(Bar) Prebuilt.identity(Bar.Y)`
and `identity` returns its `Object` parameter. Return whether Bar is boxed. */
bool bar_boxed_through_identity(bool no_optimizations) {
  auto store = create_enum_store();
  ClassCreator pc(DexType::make_type("LPrebuilt;"));
  pc.set_super(type::java_lang_Object());
  pc.set_access(ACC_PUBLIC);
  auto* identity = assembler::method_from_string(R"(
    (method (public static) "LPrebuilt;.identity:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )");
  if (no_optimizations) {
    identity->rstate.set_no_optimizations();
  }
  pc.add_method(identity);
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use:()I"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LPrebuilt;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
        (move-result-object v0)
        (check-cast v0 "LBar;")
        (move-result-pseudo-object v0)
        (iget v0 "LBar;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )"));
  store.add_classes({pc.create(), uc.create()});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  return type_class(DexType::get_type("LBar;"))->get_super_class() ==
         type::java_lang_Object();
}

// The body of a method marked `no_optimizations` may not be the code that
// runs, so a call to it may return its argument or anything else.
TEST_F(OptimizeEnumsTest, noOptimizationsCalleeKeepsEnum) {
  EXPECT_FALSE(bar_boxed_through_identity(/* no_optimizations */ true));
}

TEST_F(OptimizeEnumsTest, optimizableCalleeLetsEnumBeBoxed) {
  EXPECT_TRUE(bar_boxed_through_identity(/* no_optimizations */ false));
}

constexpr const char* kCheckNotNullParameter =
    "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/"
    "Object;Ljava/lang/String;)V";

/* Run OptimizeEnums with `LUser;.use(Bar bar)`, which passes `bar` to the
in-APK method `check_method` with the given body, like Kotlin's parameter check
`Intrinsics.checkNotNullParameter(bar, "bar")`. With `wrap_null_checks`,
RemoveNullcheckStringArg runs first, as in app builds, and routes the call
through the wrapper it adds to `Intrinsics`. Return whether Bar is boxed. */
bool bar_boxed_through_in_apk_null_check(
    const std::string& body,
    bool no_optimizations,
    const std::string& check_method = kCheckNotNullParameter,
    bool wrap_null_checks = false) {
  auto store = create_enum_store();
  ClassCreator cc(DexMethod::make_method(check_method)->get_class());
  cc.set_super(type::java_lang_Object());
  cc.set_access(ACC_PUBLIC);
  auto* check = assembler::method_from_string(
      "(method (public static) \"" + check_method + "\" (" + body + "))");
  if (no_optimizations) {
    check->rstate.set_no_optimizations();
  }
  cc.add_method(check);
  ClassCreator sc(DexType::make_type("LSink;"));
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC);
  sc.add_field(DexField::make_field("LSink;.sink:Ljava/lang/Object;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  std::string use = R"(
    (method (public static) "LUser;.use:(LBar;)I"
      (
        (load-param-object v0)
        (const-string "bar")
        (move-result-pseudo-object v1)
        (invoke-static (v0 v1) "CHECK")
        (iget v0 "LBar;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )";
  boost::replace_all(use, "CHECK", check_method);
  uc.add_method(assembler::method_from_string(use));
  store.add_classes({cc.create(), sc.create(), uc.create()});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  // The wrapper's message building calls these.
  DexMethod::make_method("Ljava/lang/Integer;.toString:(I)Ljava/lang/String;");
  DexMethod::make_method("Ljava/lang/StringBuilder;.<init>:()V");
  RemoveNullcheckStringArg wrap_pass;
  optimize_enums::OptimizeEnumsPass pass;
  std::vector<Pass*> passes;
  if (wrap_null_checks) {
    passes.push_back(&wrap_pass);
  }
  passes.push_back(&pass);
  PassManager manager(passes);
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  if (wrap_null_checks) {
    EXPECT_NE(kotlin_nullcheck_wrapper::
                  kotlin_jvm_internal_Intrinsics_WrCheckParameter_V1_4(),
              nullptr);
  }
  return type_class(DexType::get_type("LBar;"))->get_super_class() ==
         type::java_lang_Object();
}

constexpr const char* kNullCheckBody = R"(
  (load-param-object v0)
  (load-param-object v1)
  (if-nez v0 :ok)
  (invoke-static (v1) "Lkotlin/jvm/internal/Intrinsics;.throwParameterIsNullNPE:(Ljava/lang/String;)V")
  (:ok)
  (return-void)
)";

// An external Kotlin null check is modeled by its contract: it only tests
// its first argument against null.
TEST_F(OptimizeEnumsTest, externalNullCheckLetsEnumBeBoxed) {
  auto store = create_enum_store();
  ClassCreator cc(DexMethod::make_method(kCheckNotNullParameter)->get_class());
  cc.set_super(type::java_lang_Object());
  cc.set_access(ACC_PUBLIC);
  cc.set_external();
  auto* check =
      dynamic_cast<DexMethod*>(DexMethod::make_method(kCheckNotNullParameter));
  check->set_access(ACC_PUBLIC | ACC_STATIC);
  check->set_external();
  cc.add_method(check);
  cc.create();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(std::string(R"(
    (method (public static) "LUser;.use:(LBar;)I"
      (
        (load-param-object v0)
        (const-string "bar")
        (move-result-pseudo-object v1)
        (invoke-static (v0 v1) ")") + kCheckNotNullParameter +
                                              R"(")
        (iget v0 "LBar;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Object());
}

// The code of an in-APK Kotlin null check marked `no_optimizations` may not be
// what runs, so its argument escapes.
TEST_F(OptimizeEnumsTest, noOptimizationsInApkNullCheckKeepsEnum) {
  EXPECT_FALSE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ true));
}

TEST_F(OptimizeEnumsTest, inApkNullCheckLetsEnumBeBoxed) {
  EXPECT_TRUE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ false));
}

// Apps ship the Kotlin standard library, and RemoveNullcheckStringArg routes
// each parameter check through a wrapper in `Intrinsics` that passes the
// argument on to the original check. The wrapper's summary follows that call,
// so the argument is as safe as the check's code keeps it.
TEST_F(OptimizeEnumsTest, inApkNullCheckBehindRedexWrapperLetsEnumBeBoxed) {
  EXPECT_TRUE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ false, kCheckNotNullParameter,
      /* wrap_null_checks */ true));
}

// A wrapper's summary follows its call into the null check, so a check marked
// `no_optimizations` makes the wrapper's argument escape too.
TEST_F(OptimizeEnumsTest,
       noOptimizationsInApkNullCheckBehindRedexWrapperKeepsEnum) {
  EXPECT_FALSE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ true, kCheckNotNullParameter,
      /* wrap_null_checks */ true));
}

// A helper of the same shape that lets its argument escape keeps the enum.
TEST_F(OptimizeEnumsTest, inApkHelperLettingArgumentEscapeKeepsEnum) {
  EXPECT_FALSE(bar_boxed_through_in_apk_null_check(
      R"(
        (load-param-object v0)
        (load-param-object v1)
        (sput-object v0 "LSink;.sink:Ljava/lang/Object;")
        (return-void)
      )",
      /* no_optimizations */ false,
      "LUtil;.checkNotNull:(Ljava/lang/Object;Ljava/lang/String;)V"));
}

// The switch-map cleanup, which runs for enums that are not boxed too, leaves
// a method marked `no_optimizations` as it is.
TEST_F(OptimizeEnumsTest, noOptimizationsSwitchMapUserIsUnchanged) {
  DexStoresVector stores({create_enum_store()});
  auto* enum_cls = type_class(type::java_lang_Enum());
  auto* ordinal = dynamic_cast<DexMethod*>(
      DexMethod::get_method("Ljava/lang/Enum;.ordinal:()I"));
  enum_cls->remove_method(ordinal);
  ordinal->set_access(ACC_PUBLIC | ACC_FINAL);
  ordinal->set_virtual(true);
  enum_cls->add_method(ordinal);

  ClassCreator gc(DexType::make_type("LFoo$1;"));
  gc.set_super(type::java_lang_Object());
  gc.set_access(ACC_FINAL | ACC_SYNTHETIC);
  gc.add_field(DexField::make_field("LFoo$1;.$SwitchMap$Bar:[I")
                   ->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC));
  gc.add_method(assembler::method_from_string(R"(
    (method (static constructor) "LFoo$1;.<clinit>:()V"
     (
      (const v0 2)
      (new-array v0 "[I")
      (move-result-pseudo-object v1)
      (sput-object v1 "LFoo$1;.$SwitchMap$Bar:[I")
      (sget-object "LFoo$1;.$SwitchMap$Bar:[I")
      (move-result-pseudo-object v1)
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v2)
      (invoke-virtual (v2) "Ljava/lang/Enum;.ordinal:()I")
      (move-result v3)
      (const v4 1)
      (aput v4 v1 v3)
      (return-void)
     )
    )
  )"));
  ClassCreator pc(DexType::make_type("LPrebuilt;"));
  pc.set_super(type::java_lang_Object());
  pc.set_access(ACC_PUBLIC);
  auto* is_y = assembler::method_from_string(R"(
    (method (public static) "LPrebuilt;.isY:(LBar;)I"
     (
      (load-param-object v0)
      (sget-object "LFoo$1;.$SwitchMap$Bar:[I")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0) "Ljava/lang/Enum;.ordinal:()I")
      (move-result v2)
      (aget v1 v2)
      (move-result-pseudo v3)
      (switch v3 (:y))
      (const v4 0)
      (return v4)
      (:y 1)
      (const v4 1)
      (return v4)
     )
    )
  )");
  is_y->rstate.set_no_optimizations();
  pc.add_method(is_y);
  stores[0].add_classes({gc.create(), pc.create()});
  const auto before = assembler::to_string(is_y->get_code());
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);

  is_y->get_code()->clear_cfg();
  EXPECT_EQ(assembler::to_string(is_y->get_code()), before);
}

/* Run the usage analysis with `method` added to Bar and return the reasons
that keep Bar. */
std::set<optimize_enums::UnsafeType> reasons_with_bar_method(
    const char* method) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->add_method(assembler::method_from_string(method));
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) {
    if (!code.cfg_built()) {
      code.build_cfg();
    }
  });

  auto* bar_type = bar->get_type();
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  std::mutex reasons_mutex;
  std::set<optimize_enums::UnsafeType> bar_reasons;
  optimize_enums::reject_unsafe_enums(
      scope, &config, [&](const DexType* type, optimize_enums::UnsafeType u) {
        std::lock_guard<std::mutex> lock(reasons_mutex);
        if (type == bar_type) {
          bar_reasons.insert(u);
        }
      });
  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type) == 0,
            !bar_reasons.empty());
  return bar_reasons;
}

// `Bar.first()` reads `$VALUES` itself instead of calling `values()`, as
// once an accessor has been inlined. Boxing deletes `$VALUES`, so the enum is
// kept.
TEST_F(OptimizeEnumsTest, valuesArrayReadOutsideValuesKeepsEnum) {
  EXPECT_EQ(reasons_with_bar_method(R"(
    (method (public static) "LBar;.first:()LBar;"
      (
        (sget-object "LBar;.$VALUES:[LBar;")
        (move-result-pseudo-object v0)
        (const v1 0)
        (aget-object v0 v1)
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageUsedValuesField});
}

// `User.first()` reads `Bar.$VALUES`, as `Bar.values()` inlined into another
// class leaves it. Boxing deletes `$VALUES`, so the enum is kept.
TEST_F(OptimizeEnumsTest, valuesArrayReadInAnotherClassKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.first:()LBar;"
      (
        (sget-object "LBar;.$VALUES:[LBar;")
        (move-result-pseudo-object v0)
        (const v1 0)
        (aget-object v0 v1)
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageUsedValuesField});
}

// A store to `$VALUES` outside <clinit>, which only hand-written bytecode
// contains, would be left behind when boxing deletes the field.
TEST_F(OptimizeEnumsTest, valuesArrayWrittenOutsideClinitKeepsEnum) {
  EXPECT_EQ(reasons_with_bar_method(R"(
    (method (public static) "LBar;.reset:()V"
      (
        (const v0 0)
        (new-array v0 "[LBar;")
        (move-result-pseudo-object v0)
        (sput-object v0 "LBar;.$VALUES:[LBar;")
        (return-void)
      )
    )
  )"),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageUsedValuesField});
}

/* Run the pass on Bar after removing its values array, as a first
OptimizeEnums run that deletes an unused `values()` followed by
RemoveUnusedFieldsPass leaves it, and giving it javac's `$assertionsDisabled`
field, written in <clinit> and read by `Bar.assertionsOn()`. `clinit_tail` runs
at the end of <clinit>. Return whether Bar is boxed. */
bool bar_with_only_assertions_field_boxed(const std::string& clinit_tail) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->remove_field(DexField::get_field("LBar;.$VALUES:[LBar;")->as_def());
  bar->remove_method(DexMethod::get_method("LBar;.$values:()[LBar;")->as_def());
  bar->add_field(DexField::make_field("LBar;.$assertionsDisabled:Z")
                     ->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC));
  auto* clinit = bar->get_clinit();
  clinit->get_code()->clear_cfg();
  clinit->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (sput-boolean v0 "LBar;.$assertionsDisabled:Z")
      (r-const v0 2132351567)
      (const-string "Y")
      (move-result-pseudo-object v1)
      (const v2 0)
      (new-instance "LBar;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2 v0) "LBar;.<init>:(Ljava/lang/String;II)V")
      (sput-object v3 "LBar;.Y:LBar;")
      (r-const v0 2132351568)
      (const-string "Z")
      (move-result-pseudo-object v1)
      (const v2 1)
      (new-instance "LBar;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v1 v2 v0) "LBar;.<init>:(Ljava/lang/String;II)V")
      (sput-object v3 "LBar;.Z:LBar;")
  )" + clinit_tail + ")"));
  bar->add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.assertionsOn:()Z"
      (
        (sget-boolean "LBar;.$assertionsDisabled:Z")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )"));
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
    if (!code.cfg_built()) {
      code.build_cfg();
    }
  });

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  return bar->get_super_class() == type::java_lang_Object();
}

// Boxing deletes the enum's static synthetic field as its values array. When
// the only one is javac's `$assertionsDisabled`, deleting it would leave
// `Bar.assertionsOn()` reading a field that no longer exists.
TEST_F(OptimizeEnumsTest, onlySyntheticFieldNotValuesArrayKeepsEnum) {
  EXPECT_FALSE(bar_with_only_assertions_field_boxed("(return-void)"));
}

// The same, with an `assert` in <clinit> that reads `$assertionsDisabled`.
TEST_F(OptimizeEnumsTest, assertionsFieldReadInClinitKeepsEnum) {
  EXPECT_FALSE(bar_with_only_assertions_field_boxed(R"(
    (sget-boolean "LBar;.$assertionsDisabled:Z")
    (move-result-pseudo v0)
    (if-nez v0 :done)
    (new-instance "Ljava/lang/AssertionError;")
    (move-result-pseudo-object v1)
    (invoke-direct (v1) "Ljava/lang/AssertionError;.<init>:()V")
    (throw v1)
    (:done)
    (return-void)
  )"));
}

// Boxing deletes the constant fields. A store to one outside <clinit>, which
// only hand-written bytecode contains, would be left behind.
TEST_F(OptimizeEnumsTest, constantWrittenOutsideClinitKeepsEnum) {
  EXPECT_EQ(reasons_with_bar_method(R"(
    (method (public static) "LBar;.swap:()V"
      (
        (sget-object "LBar;.Z:LBar;")
        (move-result-pseudo-object v0)
        (sput-object v0 "LBar;.Y:LBar;")
        (return-void)
      )
    )
  )"),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageConstantSetOutsideClinit});
}

/* Build the CFGs of `cls` and of the stub `java.lang.Enum`, which the <clinit>
analysis may follow calls into, as it can in a pass. */
void build_cfgs_for_clinit_analysis(DexClass* cls) {
  for (auto* c : {cls, type_class(type::java_lang_Enum())}) {
    for (auto* m : c->get_all_methods()) {
      if (m->get_code() != nullptr && !m->get_code()->cfg_built()) {
        m->get_code()->build_cfg();
      }
    }
  }
}

// Run the rejection analysis on Bar and a `LUser;.pick` that returns its
// parameter or the value that `other_return` computes into v2:
//
//   static Object pick(Object o, boolean b) { return b ? o : <other>; }
//   pick(Bar.Y, true).toString();  // "Y", but "0" once Y is boxed
//
// Return whether Bar stays a candidate.
bool is_candidate_after_pick(const std::string& other_return) {
  auto store = create_enum_store();

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_field(DexField::make_field("LUser;.CACHE:Ljava/lang/Object;")
                   ->make_concrete(ACC_STATIC | ACC_FINAL));
  std::string pick = R"(
    (method (public static) "LUser;.pick:(Ljava/lang/Object;Z)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (load-param v1)
        (if-eqz v1 :other)
        (return-object v0)
        (:other)
        OTHER_RETURN
        (return-object v2)
      )
    )
  )";
  boost::replace_all(pick, "OTHER_RETURN", other_return);
  uc.add_method(assembler::method_from_string(pick));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.print:()Ljava/lang/String;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (const v1 1)
        (invoke-static (v0 v1) "LUser;.pick:(Ljava/lang/Object;Z)Ljava/lang/Object;")
        (move-result-object v0)
        (invoke-virtual (v0) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
        (move-result-object v0)
        (return-object v0)
      )
    )
  )"));
  store.add_classes({uc.create()});

  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  always_assert(bar_type != nullptr);
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  auto override_graph = method_override_graph::build_graph(scope);
  optimize_enums::calculate_param_summaries(scope, *override_graph,
                                            &config.param_summary_map);
  optimize_enums::reject_unsafe_enums(
      scope, &config, [](const DexType*, optimize_enums::UnsafeType) {});
  return config.candidate_enums.count_unsafe(bar_type) != 0u;
}

// `pick` may return Y or an object that has already escaped, so the caller's
// `toString()` may run on Y.
TEST_F(OptimizeEnumsTest, rejectsEnumReturnedWithEscapedObject) {
  EXPECT_FALSE(is_candidate_after_pick(R"(
        (sget-object "LUser;.CACHE:Ljava/lang/Object;")
        (move-result-pseudo-object v2)
  )"));
}

// `pick` returns Y or null, so the caller's `toString()` is checked on Y.
TEST_F(OptimizeEnumsTest, rejectsEnumReturnedWithNull) {
  EXPECT_FALSE(is_candidate_after_pick("(const v2 0)"));
}

// A call through Bar, or through an array of Bar, that resolves to a method
// Bar does not define has no form on the boxed representation, so Bar must
// stay an enum, like these calls in Java code:
//
//   Class<?> c = Bar.Y.getDeclaringClass();  // Enum.getDeclaringClass()
//   Bar.valueOf(Bar.class, "Y");             // Enum.valueOf(Class, String)
//   Object copy = bars.clone();              // [LBar;.clone(), no cast back
struct InheritedCallCase {
  const char* name;
  const char* method;
};

class OptimizeEnumsInheritedCallTest
    : public OptimizeEnumsTest,
      public WithParamInterface<InheritedCallCase> {};

TEST_P(OptimizeEnumsInheritedCallTest, keepsEnum) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(GetParam().method));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  auto bar_reasons = rejection_reasons(scope, &config, bar_type);

  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u);
  EXPECT_TRUE(bar_reasons.contains(
      optimize_enums::UnsafeType::kUsageUnsafeInvocationOnCandidateEnum));
}

INSTANTIATE_TEST_SUITE_P(InheritedCalls,
                         OptimizeEnumsInheritedCallTest,
                         Values(InheritedCallCase{"virtual", R"(
          (method (public static) "LUser;.f:()Ljava/lang/Class;"
            (
              (sget-object "LBar;.Y:LBar;")
              (move-result-pseudo-object v0)
              (invoke-virtual (v0) "LBar;.getDeclaringClass:()Ljava/lang/Class;")
              (move-result-object v0)
              (return-object v0)
            )
          )
        )"},
                                InheritedCallCase{"static", R"(
          (method (public static) "LUser;.f:()Ljava/lang/Enum;"
            (
              (const v0 0)
              (const-string "Y")
              (move-result-pseudo-object v1)
              (invoke-static (v0 v1) "LBar;.valueOf:(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;")
              (move-result-object v0)
              (return-object v0)
            )
          )
        )"},
                                InheritedCallCase{"arrayClone", R"(
          (method (public static) "LUser;.f:([LBar;)V"
            (
              (load-param-object v0)
              (invoke-virtual (v0) "[LBar;.clone:()Ljava/lang/Object;")
              (move-result-object v1)
              (return-void)
            )
          )
        )"}),
                         [](const auto& info) { return info.param.name; });

// A field reference through Bar that names a field Bar does not define has no
// form on the boxed representation either. An enum that implements no
// interface inherits no field javac could name, so this check is defensive.
TEST_F(OptimizeEnumsTest, inheritedFieldRefKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.f:()Ljava/lang/Object;"
      (
        (sget-object "LBar;.inherited:Ljava/lang/Object;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  auto bar_reasons = rejection_reasons(scope, &config, bar_type);

  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u);
  EXPECT_TRUE(bar_reasons.contains(
      optimize_enums::UnsafeType::kUsageInheritedFieldRef));
}

// The usage analysis checks the code of a candidate's constructor like that of
// any other method, except that initializing the instance under construction
// as an `Enum` and writing its own fields on it are allowed. `ctor` is the
// constructor of the candidate `LCtorOwner;`, whose field `o` has type
// `Object`; `Bar` is a candidate too.
struct CandidateCtorCase {
  const char* name;
  const char* ctor;
  std::set<optimize_enums::UnsafeType> owner_reasons;
  std::set<optimize_enums::UnsafeType> bar_reasons;
};

class OptimizeEnumsCandidateCtorTest
    : public OptimizeEnumsTest,
      public WithParamInterface<CandidateCtorCase> {};

TEST_P(OptimizeEnumsCandidateCtorTest, rejectionReasons) {
  auto store = create_enum_store();
  ClassCreator cc(DexType::make_type("LCtorOwner;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LCtorOwner;.o:Ljava/lang/Object;")
                   ->make_concrete(ACC_PUBLIC));
  cc.add_method(assembler::method_from_string(GetParam().ctor));
  store.add_classes({cc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* owner_type = DexType::get_type("LCtorOwner;");
  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(owner_type);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, owner_type),
            GetParam().owner_reasons);
  // The first run erased the candidates it rejected.
  config.candidate_enums.insert(owner_type);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            GetParam().bar_reasons);
}

INSTANTIATE_TEST_SUITE_P(
    CandidateCtors,
    OptimizeEnumsCandidateCtorTest,
    Values(
        // Storing a constant of `Bar` in an `Object` field upcasts it.
        CandidateCtorCase{"storesOtherCandidateAsObject",
                          R"(
          (method (private constructor) "LCtorOwner;.<init>:(Ljava/lang/String;ILBar;)V"
            ((load-param-object v0)
             (load-param-object v1)
             (load-param v2)
             (load-param-object v3)
             (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
             (iput-object v3 v0 "LCtorOwner;.o:Ljava/lang/Object;")
             (return-void)))
        )",
                          {},
                          {optimize_enums::UnsafeType::kUsageCastISPutObject}},
        // The exemptions follow the instance under construction through the
        // code, not parameter positions: this constructor, which only
        // hand-written bytecode contains, takes its name and ordinal last.
        CandidateCtorCase{"nameAndOrdinalInOtherPositions",
                          R"(
          (method (private constructor) "LCtorOwner;.<init>:(Ljava/lang/Object;ILjava/lang/String;)V"
            ((load-param-object v0)
             (load-param-object v1)
             (load-param v2)
             (load-param-object v3)
             (invoke-direct (v0 v3 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
             (iput-object v1 v0 "LCtorOwner;.o:Ljava/lang/Object;")
             (return-void)))
        )",
                          {},
                          {}},
        // Storing the instance under construction in an `Object` field upcasts
        // it like any other value.
        CandidateCtorCase{"storesInstanceAsObject",
                          R"(
          (method (private constructor) "LCtorOwner;.<init>:(Ljava/lang/String;I)V"
            ((load-param-object v0)
             (load-param-object v1)
             (load-param v2)
             (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
             (move-object v3 v0)
             (iput-object v3 v0 "LCtorOwner;.o:Ljava/lang/Object;")
             (return-void)))
        )",
                          {optimize_enums::UnsafeType::kUsageCastISPutObject},
                          {}},
        // Only the instance under construction may have its fields set.
        CandidateCtorCase{
            "writesAnotherInstance",
            R"(
          (method (private constructor) "LCtorOwner;.<init>:(Ljava/lang/String;ILCtorOwner;)V"
            ((load-param-object v0)
             (load-param-object v1)
             (load-param v2)
             (load-param-object v3)
             (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
             (iput-object v1 v3 "LCtorOwner;.o:Ljava/lang/Object;")
             (return-void)))
        )",
            {optimize_enums::UnsafeType::kUsageIFieldSetOutsideInit},
            {}}),
    [](const auto& info) { return info.param.name; });

/* Create an enum with constants A and B whose <clinit> runs `clinit_prefix`
and then passes the given ordinals to the constructor, like this hand-written
Java-like code:

enum E {
  A("A", 0), B("B", ordinal_b);  // javac would pass ordinal 1 for B
}
*/
DexClass* create_two_constant_enum(const std::string& name,
                                   int ordinal_b,
                                   const std::string& clinit_prefix = "") {
  auto with_names = [&](std::string s_expr) {
    boost::replace_all(s_expr, "LE;", name);
    boost::replace_all(s_expr, "ORDINAL_B", std::to_string(ordinal_b));
    boost::replace_all(s_expr, "CLINIT_PREFIX", clinit_prefix);
    return s_expr;
  };
  ClassCreator cc(DexType::make_type(name));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  for (const char* constant : {"A", "B"}) {
    cc.add_field(DexField::make_field(
                     with_names("LE;." + std::string(constant) + ":LE;"))
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  }
  cc.add_method(assembler::method_from_string(with_names(R"(
    (method (private constructor) "LE;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )")));
  cc.add_method(assembler::method_from_string(with_names(R"(
    (method (public static) "LE;.<clinit>:()V"
      (
        CLINIT_PREFIX
        (const-string "A")
        (move-result-pseudo-object v0)
        (const v1 0)
        (new-instance "LE;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1) "LE;.<init>:(Ljava/lang/String;I)V")
        (sput-object v2 "LE;.A:LE;")
        (const-string "B")
        (move-result-pseudo-object v0)
        (const v1 ORDINAL_B)
        (new-instance "LE;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1) "LE;.<init>:(Ljava/lang/String;I)V")
        (sput-object v2 "LE;.B:LE;")
        (return-void)
      )
    )
  )")));
  auto* cls = cc.create();
  build_cfgs_for_clinit_analysis(cls);
  return cls;
}

// Ordinals of an enum with N constants must be exactly 0..N-1. An ordinal of
// N is out of range and must reject the enum.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsOrdinalEqualToConstantCount) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LOrdinalTooLarge;", 2);
  auto attributes = analyze_clinit(cls, false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// A negative ordinal is out of range too and must reject the enum rather than
// abort Redex.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsNegativeOrdinal) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LNegativeOrdinal;", -1);
  auto attributes = analyze_clinit(cls, false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// The same clinit with in-range ordinals is accepted, so the rejections above
// come from the ordinals alone.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsConsecutiveOrdinals) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LConsecutiveOrdinals;", 1);
  auto attributes = analyze_clinit(cls, false);
  EXPECT_EQ(attributes.m_constants_map.size(), 2);
}

// enum E {
//   A, B;
//   static final long START;
//   static { START = (long) NOW.invokeExact(); }  // NOW is a MethodHandle
// }
// The analysis cannot model a method handle call, which may run any code, so
// the enum is kept.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsMethodHandleCall) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LHandleCall;", 1, R"(
    (const v3 0)
    (invoke-polymorphic (v3) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
  )");
  auto attributes = analyze_clinit(cls, false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// Likewise a call site, which `invoke-custom` calls through a bootstrap
// method. S-expressions cannot spell `invoke-custom`, so it replaces a
// placeholder call.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsCallSite) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LCallSite;", 1, R"(
    (invoke-static () "LCallSite;.placeholder:()V")
  )");
  for (auto& mie :
       cfg::InstructionIterable(cls->get_clinit()->get_code()->cfg())) {
    if (mie.insn->has_method() &&
        mie.insn->get_method()->str() == "placeholder") {
      mie.insn->set_opcode(OPCODE_INVOKE_CUSTOM)
          ->set_callsite(redex::make_callsite("run", "()V"));
    }
  }
  auto attributes = analyze_clinit(cls, false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// A signature-polymorphic call in the constructor is just as unsupported as
// one in <clinit>. An ordinary Java enum constructor can make this call.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsConstructorMethodHandleCall) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LHandleCtor;", 1);
  auto* ctor = cls->get_ctors().front();
  ctor->set_code(assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (load-param v2)
      (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
      (sget-object "LHandles;.NOW:Ljava/lang/invoke/MethodHandle;")
      (move-result-pseudo-object v3)
      (invoke-polymorphic (v3) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (return-void)
    )
  )"));
  ctor->get_code()->build_cfg();
  const auto before = show(ctor->get_code()->cfg());
  for (size_t run = 0; run < 2; ++run) {
    const auto attributes = analyze_clinit(cls, false);
    EXPECT_TRUE(attributes.m_constants_map.empty());
    EXPECT_EQ(show(ctor->get_code()->cfg()), before);
  }
}

// enum E {
//   A, B;
//   static final boolean B_WAS_NULL = E.B == null;  // placed before A and B
// }
// The read of B before <clinit> assigns it sees null. Once boxed, it would see
// B's boxed ordinal, so the enum is kept.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsReadBeforeAssignment) {
  auto store = create_enum_store();
  ClassCreator cc(DexType::make_type("LForward;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  for (const char* constant :
       {"LForward;.A:LForward;", "LForward;.B:LForward;"}) {
    cc.add_field(DexField::make_field(constant)->make_concrete(
        ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  }
  cc.add_field(DexField::make_field("LForward;.B_WAS_NULL:Z")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LForward;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LForward;.<clinit>:()V"
      (
        (sget-object "LForward;.B:LForward;")
        (move-result-pseudo-object v3)
        (const v4 0)
        (if-nez v3 :assigned)
        (const v4 1)
        (:assigned)
        (sput-boolean v4 "LForward;.B_WAS_NULL:Z")
        (const-string "A")
        (move-result-pseudo-object v0)
        (const v1 0)
        (new-instance "LForward;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1) "LForward;.<init>:(Ljava/lang/String;I)V")
        (sput-object v2 "LForward;.A:LForward;")
        (const-string "B")
        (move-result-pseudo-object v0)
        (const v1 1)
        (new-instance "LForward;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1) "LForward;.<init>:(Ljava/lang/String;I)V")
        (sput-object v2 "LForward;.B:LForward;")
        (return-void)
      )
    )
  )"));
  auto* cls = cc.create();
  build_cfgs_for_clinit_analysis(cls);
  auto attributes = analyze_clinit(cls, false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

/* Direct tests of the read summaries, over the enum `LBar;` of
`create_enum_store()` and the methods of a class `LReads;` the test adds. */
class OptimizeEnumsReadSummaryTest : public OptimizeEnumsTest {
 protected:
  using Summary = optimize_enums::ConstantReadSummaries::Summary;

  // Adds `LReads;` with `methods`, and its subclass `LSubReads;` with
  // `sub_methods`, and returns the summaries of the methods named `names`,
  // which `num_threads` threads all ask for at once from the same summaries;
  // every thread must get the same ones.
  std::vector<Summary> summaries_of(
      const std::vector<std::string>& methods,
      const std::vector<std::string>& names,
      size_t num_threads = 1,
      const std::vector<std::string>& sub_methods = {}) {
    auto store = create_enum_store();
    ClassCreator cc(DexType::make_type("LReads;"));
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC);
    for (const auto& method : methods) {
      cc.add_method(assembler::method_from_string(method));
    }
    ClassCreator sc(DexType::make_type("LSubReads;"));
    sc.set_super(DexType::get_type("LReads;"));
    sc.set_access(ACC_PUBLIC);
    for (const auto& method : sub_methods) {
      sc.add_method(assembler::method_from_string(method));
    }
    store.add_classes({cc.create(), sc.create()});
    DexStoresVector stores({std::move(store)});
    auto scope = build_class_scope(stores);
    walk::code(scope, [](DexMethod*, IRCode& code) {
      if (!code.cfg_built()) {
        code.build_cfg();
      }
    });
    auto override_graph = method_override_graph::build_graph(scope);
    optimize_enums::ConstantReadSummaries reads(*override_graph);
    std::vector<std::vector<Summary>> per_thread(num_threads);
    std::vector<std::thread> threads;
    threads.reserve(num_threads);
    for (size_t t = 0; t < num_threads; ++t) {
      threads.emplace_back([&, t] {
        for (const auto& name : names) {
          per_thread[t].push_back(
              reads.of(DexMethod::get_method(name)->as_def()));
        }
      });
    }
    for (auto& thread : threads) {
      thread.join();
    }
    for (size_t t = 1; t < num_threads; ++t) {
      for (size_t i = 0; i < names.size(); ++i) {
        const auto& a = per_thread[0][i];
        const auto& b = per_thread[t][i];
        EXPECT_EQ(a.has_value(), b.has_value()) << names[i];
        if (a && b) {
          EXPECT_EQ(a->size(), b->size()) << names[i];
          EXPECT_TRUE(unordered_all_of(*b, [&](const DexField* f) {
            return a->count(f) != 0u;
          })) << names[i];
        }
      }
    }
    return per_thread[0];
  }

  // `ping()` calls `pong()`, which reads Bar.Y and calls `ping()`.
  static std::vector<std::string> ping_pong_methods() {
    return {R"(
      (method (public static) "LReads;.ping:()V"
        (
          (invoke-static () "LReads;.pong:()V")
          (return-void)
        )
      )
    )",
            R"(
      (method (public static) "LReads;.pong:()V"
        (
          (sget-object "LBar;.Y:LBar;")
          (move-result-pseudo-object v0)
          (invoke-static () "LReads;.ping:()V")
          (return-void)
        )
      )
    )"};
  }

  Summary summary_of(const std::vector<std::string>& methods,
                     const std::string& name) {
    return summaries_of(methods, {name}).front();
  }

  // The summary of `LCaller;.call`, which calls `read()` on an `LReader;`, an
  // interface with the abstract method `read()` that only `LReads;`
  // implements, with `impl`. When `impl` is a method of `LSubReader;`
  // instead, it is a default method of that sub-interface of `LReader;`, which
  // `LReads;` implements without a `read()` of its own.
  Summary interface_call_summary(const std::string& impl) {
    auto store = create_enum_store();
    ClassCreator ic(DexType::make_type("LReader;"));
    ic.set_super(type::java_lang_Object());
    ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    auto* read = DexMethod::make_method("LReader;.read:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                     /* is_virtual */ true);
    ic.add_method(read);
    auto* impl_method = assembler::method_from_string(impl);
    ClassCreator rc(DexType::make_type("LReads;"));
    rc.set_super(type::java_lang_Object());
    rc.set_access(ACC_PUBLIC);
    if (impl_method->get_class() == DexType::get_type("LReads;")) {
      rc.add_interface(DexType::get_type("LReader;"));
      rc.add_method(impl_method);
    } else {
      ClassCreator sc(DexType::make_type("LSubReader;"));
      sc.set_super(type::java_lang_Object());
      sc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
      sc.add_interface(DexType::get_type("LReader;"));
      sc.add_method(impl_method);
      store.add_classes({sc.create()});
      rc.add_interface(DexType::get_type("LSubReader;"));
    }
    ClassCreator cc(DexType::make_type("LCaller;"));
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC);
    cc.add_method(assembler::method_from_string(R"(
      (method (public static) "LCaller;.call:(LReader;)V"
        (
          (load-param-object v0)
          (invoke-interface (v0) "LReader;.read:()V")
          (return-void)
        )
      )
    )"));
    store.add_classes({ic.create(), rc.create(), cc.create()});
    DexStoresVector stores({std::move(store)});
    auto scope = build_class_scope(stores);
    walk::code(scope, [](DexMethod*, IRCode& code) {
      if (!code.cfg_built()) {
        code.build_cfg();
      }
    });
    auto override_graph = method_override_graph::build_graph(scope);
    optimize_enums::ConstantReadSummaries reads(*override_graph);
    return reads.of(
        DexMethod::get_method("LCaller;.call:(LReader;)V")->as_def());
  }

  static const DexField* bar_y() {
    return dynamic_cast<DexField*>(DexField::get_field("LBar;.Y:LBar;"));
  }
};

// A method that reads no constant has an empty summary.
TEST_F(OptimizeEnumsReadSummaryTest, readsNothing) {
  auto summary = summary_of({R"(
    (method (public static) "LReads;.nothing:()V"
      ((return-void))
    )
  )"},
                            "LReads;.nothing:()V");
  ASSERT_TRUE(summary);
  EXPECT_TRUE(summary->empty());
}

// A method that reads one constant has exactly that one in its summary.
TEST_F(OptimizeEnumsReadSummaryTest, readsOneConstant) {
  auto summary = summary_of({R"(
    (method (public static) "LReads;.one:()Ljava/lang/Object;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"},
                            "LReads;.one:()Ljava/lang/Object;");
  ASSERT_TRUE(summary);
  EXPECT_EQ(summary->size(), 1);
  EXPECT_EQ(summary->count(bar_y()), 1);
}

// An interface call runs one of the interface's implementations; the abstract
// interface method itself runs nothing. The only implementation reads
// nothing, so neither does the call.
TEST_F(OptimizeEnumsReadSummaryTest, interfaceCallWithQuietImplementation) {
  auto summary = interface_call_summary(R"(
    (method (public) "LReads;.read:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )");
  ASSERT_TRUE(summary);
  EXPECT_TRUE(summary->empty());
}

// The same call, whose only implementation reads a constant.
TEST_F(OptimizeEnumsReadSummaryTest, interfaceCallReadsThroughImplementation) {
  auto summary = interface_call_summary(R"(
    (method (public) "LReads;.read:()V"
      (
        (load-param-object v0)
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v1)
        (return-void)
      )
    )
  )");
  ASSERT_TRUE(summary);
  EXPECT_EQ(summary->size(), 1);
  EXPECT_EQ(summary->count(bar_y()), 1);
}

// The same call, where the only implementation is a default method of a
// sub-interface, which reads a constant.
TEST_F(OptimizeEnumsReadSummaryTest,
       interfaceCallReadsThroughSubInterfaceDefaultMethod) {
  auto summary = interface_call_summary(R"(
    (method (public) "LSubReader;.read:()V"
      (
        (load-param-object v0)
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v1)
        (return-void)
      )
    )
  )");
  ASSERT_TRUE(summary);
  EXPECT_EQ(summary->size(), 1);
  EXPECT_EQ(summary->count(bar_y()), 1);
}

// A static call of a trusted method that Redex has only a reference to, as a
// Kotlin null check is when the Kotlin library is not in the input, runs
// exactly that method, so the summary stays known.
TEST_F(OptimizeEnumsReadSummaryTest, trustedReferenceOnlyCalleeIsKnown) {
  auto summary = summary_of({R"(
    (method (public static) "LReads;.check:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (const-string "value")
        (move-result-pseudo-object v1)
        (invoke-static (v0 v1) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V")
        (return-void)
      )
    )
  )"},
                            "LReads;.check:(Ljava/lang/Object;)V");
  ASSERT_TRUE(summary);
  EXPECT_TRUE(summary->empty());
}

// A call of a method Redex has no code for may run anything, so the summary
// is unknown.
TEST_F(OptimizeEnumsReadSummaryTest, opaqueCallIsUnknown) {
  auto summary = summary_of({R"(
    (method (public static) "LReads;.opaque:()V"
      (
        (invoke-static () "LUnknown;.run:()V")
        (return-void)
      )
    )
  )"},
                            "LReads;.opaque:()V");
  EXPECT_FALSE(summary);
}

// A constant read in a method that two methods call each other through is in
// the summary of both.
TEST_F(OptimizeEnumsReadSummaryTest, readThroughCycle) {
  auto summaries = summaries_of(ping_pong_methods(),
                                {"LReads;.ping:()V", "LReads;.pong:()V"});
  for (const auto& summary : summaries) {
    ASSERT_TRUE(summary);
    EXPECT_EQ(summary->count(bar_y()), 1);
  }
}

// Threads that ask for the same summaries at once, as the analyses of several
// enums do, get the same ones.
TEST_F(OptimizeEnumsReadSummaryTest, concurrentQueriesAgree) {
  auto summaries =
      summaries_of(ping_pong_methods(),
                   {"LReads;.ping:()V", "LReads;.pong:()V"}, /*num_threads=*/8);
  for (const auto& summary : summaries) {
    ASSERT_TRUE(summary);
    EXPECT_EQ(summary->count(bar_y()), 1);
  }
}

// A virtual call runs any override, so what an override reads is in the
// caller's summary.
TEST_F(OptimizeEnumsReadSummaryTest, overrideReadIsFollowed) {
  const std::string base = R"(
    (method (public) "LReads;.read:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )";
  const std::string caller = R"(
    (method (public static) "LReads;.call:(LReads;)V"
      (
        (load-param-object v0)
        (invoke-virtual (v0) "LReads;.read:()V")
        (return-void)
      )
    )
  )";
  const std::string override = R"(
    (method (public) "LSubReads;.read:()V"
      (
        (load-param-object v0)
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v1)
        (return-void)
      )
    )
  )";
  auto summary = summaries_of({base, caller}, {"LReads;.call:(LReads;)V"},
                              /*num_threads=*/1, {override})
                     .front();
  ASSERT_TRUE(summary);
  EXPECT_EQ(summary->size(), 1);
  EXPECT_EQ(summary->count(bar_y()), 1);
}

/* Create the enum `LMode;` with constants FAST and SLOW, its values array, a
static fields `sink` and `ready` and the given extra `methods`, and analyze its
<clinit>, which runs `middle` after assigning FAST and before creating SLOW, as
code in SLOW's arguments does, once `edit` has changed the code:

enum Mode { FAST, SLOW(middle); ... }

`java.lang.String` is an external final class with external `valueOf(Object)`
and `toUpperCase()`, and `java.lang.Class` one with external `newInstance()`,
as in an app. Return the number of constants found, which is 0 when the enum is
kept. */
size_t constants_with_code_before_slow(
    const std::string& middle,
    const std::vector<std::string>& methods = {},
    const std::function<void()>& edit = {}) {
  auto store = create_enum_store();
  auto add_external_method = [](ClassCreator& creator, const char* name,
                                DexAccessFlags access, bool is_virtual) {
    auto* method = dynamic_cast<DexMethod*>(DexMethod::make_method(name));
    method->set_access(access);
    method->set_virtual(is_virtual);
    method->set_external();
    creator.add_method(method);
  };
  ClassCreator sc(type::java_lang_String());
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC | ACC_FINAL);
  add_external_method(
      sc, "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;",
      ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  add_external_method(sc, "Ljava/lang/String;.trim:()Ljava/lang/String;",
                      ACC_PUBLIC, /* is_virtual */ true);
  sc.set_external();
  sc.create();
  ClassCreator kc(type::java_lang_Class());
  kc.set_super(type::java_lang_Object());
  kc.set_access(ACC_PUBLIC | ACC_FINAL);
  add_external_method(kc, "Ljava/lang/Class;.newInstance:()Ljava/lang/Object;",
                      ACC_PUBLIC, /* is_virtual */ true);
  kc.set_external();
  kc.create();

  ClassCreator cc(DexType::make_type("LMode;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  for (const char* constant : {"LMode;.FAST:LMode;", "LMode;.SLOW:LMode;"}) {
    cc.add_field(DexField::make_field(constant)->make_concrete(
        ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  }
  cc.add_field(DexField::make_field("LMode;.$VALUES:[LMode;")
                   ->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC));
  cc.add_field(DexField::make_field("LMode;.sink:Ljava/lang/Object;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_field(DexField::make_field("LMode;.ready:Z")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LMode;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  for (const auto& method : methods) {
    cc.add_method(assembler::method_from_string(method));
  }
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LMode;.<clinit>:()V"
      (
        (const-string "FAST")
        (move-result-pseudo-object v1)
        (const v2 0)
        (new-instance "LMode;")
        (move-result-pseudo-object v3)
        (invoke-direct (v3 v1 v2) "LMode;.<init>:(Ljava/lang/String;I)V")
        (sput-object v3 "LMode;.FAST:LMode;")
  )" + middle + R"(
        (const-string "SLOW")
        (move-result-pseudo-object v1)
        (const v2 1)
        (new-instance "LMode;")
        (move-result-pseudo-object v4)
        (invoke-direct (v4 v1 v2) "LMode;.<init>:(Ljava/lang/String;I)V")
        (sput-object v4 "LMode;.SLOW:LMode;")
        (return-void)
      )
    )
  )"));
  auto* cls = cc.create();
  build_cfgs_for_clinit_analysis(cls);
  if (edit) {
    edit();
  }
  return analyze_clinit(cls, false).m_constants_map.size();
}

// enum Mode {
//   FAST, SLOW(String.valueOf(FAST));
//   @Override public String toString() { return SLOW == null ? "a" : "b"; }
// }
// `String.valueOf(Object)` calls the overridden `FAST.toString()`, which reads
// SLOW before it is assigned.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsLibraryCallThatCallsBack) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (sget-object "LMode;.FAST:LMode;")
                  (move-result-pseudo-object v0)
                  (invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
                  (move-result-object v0)
                  (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
                )",
                {R"(
                  (method (public) "LMode;.toString:()Ljava/lang/String;"
                    (
                      (load-param-object v0)
                      (const-string "a")
                      (move-result-pseudo-object v1)
                      (sget-object "LMode;.SLOW:LMode;")
                      (move-result-pseudo-object v2)
                      (if-eqz v2 :unassigned)
                      (const-string "b")
                      (move-result-pseudo-object v1)
                      (:unassigned)
                      (return-object v1)
                    )
                  )
                )"}),
            0);
}

// enum Mode {
//   FAST, SLOW(label(FAST));
//   @Override public String toString() { return SLOW == null ? "a" : "b"; }
//   static String label(Enum<?> e) { return e.toString(); }
// }
// `label` calls `Enum.toString()`, which Redex treats as pure, but the call
// runs the override, which reads SLOW before it is assigned.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsCallOfOverriddenPureMethod) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (sget-object "LMode;.FAST:LMode;")
                  (move-result-pseudo-object v0)
                  (invoke-static (v0) "LMode;.label:(Ljava/lang/Enum;)Ljava/lang/String;")
                  (move-result-object v0)
                  (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
                )",
                {R"(
                  (method (public) "LMode;.toString:()Ljava/lang/String;"
                    (
                      (load-param-object v0)
                      (const-string "a")
                      (move-result-pseudo-object v1)
                      (sget-object "LMode;.SLOW:LMode;")
                      (move-result-pseudo-object v2)
                      (if-eqz v2 :unassigned)
                      (const-string "b")
                      (move-result-pseudo-object v1)
                      (:unassigned)
                      (return-object v1)
                    )
                  )
                )",
                 R"(
                  (method (private static) "LMode;.label:(Ljava/lang/Enum;)Ljava/lang/String;"
                    (
                      (load-param-object v0)
                      (invoke-virtual (v0) "Ljava/lang/Enum;.toString:()Ljava/lang/String;")
                      (move-result-object v0)
                      (return-object v0)
                    )
                  )
                )"},
                [] {
                  // As in an app, `Enum.toString()` is defined outside it.
                  auto* to_string =
                      dynamic_cast<DexMethod*>(DexMethod::make_method(
                          "Ljava/lang/Enum;.toString:()Ljava/lang/String;"));
                  to_string->set_access(ACC_PUBLIC);
                  to_string->set_virtual(true);
                  to_string->set_external();
                  type_class(type::java_lang_Enum())->add_method(to_string);
                }),
            0);
}

// `SLOW(new Probe().ready())` where `ready()` is a method of the non-final
// class `Probe`: a subclass may override it with code that reads SLOW.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsCallThatMayReachOverride) {
  ClassCreator pc(DexType::make_type("LProbe;"));
  pc.set_super(type::java_lang_Object());
  pc.set_access(ACC_PUBLIC);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LProbe;.<init>:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )");
  auto* ready = assembler::method_from_string(R"(
    (method (public) "LProbe;.ready:()Z"
      (
        (load-param-object v0)
        (const v1 1)
        (return v1)
      )
    )
  )");
  pc.add_method(ctor);
  pc.add_method(ready);
  pc.create();
  ctor->get_code()->build_cfg();
  ready->get_code()->build_cfg();
  // A subclass overrides `ready()` with code that reads SLOW.
  ClassCreator sc(DexType::make_type("LSlowProbe;"));
  sc.set_super(DexType::get_type("LProbe;"));
  sc.set_access(ACC_PUBLIC);
  auto* overriding = assembler::method_from_string(R"(
    (method (public) "LSlowProbe;.ready:()Z"
      (
        (load-param-object v0)
        (sget-object "LMode;.SLOW:LMode;")
        (move-result-pseudo-object v1)
        (if-eqz v1 :unassigned)
        (const v2 1)
        (return v2)
        (:unassigned)
        (const v2 0)
        (return v2)
      )
    )
  )");
  sc.add_method(overriding);
  sc.create();
  overriding->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (new-instance "LProbe;")
              (move-result-pseudo-object v0)
              (invoke-direct (v0) "LProbe;.<init>:()V")
              (invoke-virtual (v0) "LProbe;.ready:()Z")
              (move-result v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )"),
            0);
}

// The same call where `Probe` has no subclass: the analysis follows the one
// method the call can run, which reads no constant, so the enum is boxed.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsCallOfSoleImplementation) {
  ClassCreator pc(DexType::make_type("LProbe;"));
  pc.set_super(type::java_lang_Object());
  pc.set_access(ACC_PUBLIC);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LProbe;.<init>:()V"
      (
        (load-param-object v0)
        (return-void)
      )
    )
  )");
  auto* ready = assembler::method_from_string(R"(
    (method (public) "LProbe;.ready:()Z"
      (
        (load-param-object v0)
        (const v1 1)
        (return v1)
      )
    )
  )");
  pc.add_method(ctor);
  pc.add_method(ready);
  pc.create();
  ctor->get_code()->build_cfg();
  ready->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (new-instance "LProbe;")
              (move-result-pseudo-object v0)
              (invoke-direct (v0) "LProbe;.<init>:()V")
              (invoke-virtual (v0) "LProbe;.ready:()Z")
              (move-result v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )"),
            2);
}

// `SLOW(" fast ".trim())`: `String.trim()` is pure, so it runs no app code.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsPureLibraryCall) {
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (const-string " fast ")
              (move-result-pseudo-object v0)
              (invoke-virtual (v0) "Ljava/lang/String;.trim:()Ljava/lang/String;")
              (move-result-object v0)
              (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
            )"),
            2);
}

/* `values()` and `valueOf(String)` of `LMode;`, as javac generates them. */
std::vector<std::string> mode_values_methods() {
  return {R"(
            (method (public static) "LMode;.values:()[LMode;"
              (
                (sget-object "LMode;.$VALUES:[LMode;")
                (move-result-pseudo-object v0)
                (invoke-virtual (v0) "[LMode;.clone:()Ljava/lang/Object;")
                (move-result-object v0)
                (check-cast v0 "[LMode;")
                (move-result-pseudo-object v0)
                (return-object v0)
              )
            )
          )",
          R"(
            (method (public static) "LMode;.valueOf:(Ljava/lang/String;)LMode;"
              (
                (load-param-object v0)
                (const-class "LMode;")
                (move-result-pseudo-object v1)
                (invoke-static (v1 v0) "Ljava/lang/Enum;.valueOf:(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;")
                (move-result-object v0)
                (check-cast v0 "LMode;")
                (move-result-pseudo-object v0)
                (return-object v0)
              )
            )
          )"};
}

// `SLOW(new Tag())` with `class Tag { Tag() {} }`: the constructor only calls
// `Object.<init>`, whose body is empty, so it runs no app code.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsObjectConstructorCall) {
  ClassCreator tc(DexType::make_type("LTag;"));
  tc.set_super(type::java_lang_Object());
  tc.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LTag;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )");
  tc.add_method(ctor);
  tc.create();
  ctor->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (new-instance "LTag;")
                  (move-result-pseudo-object v0)
                  (invoke-direct (v0) "LTag;.<init>:()V")
                  (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
                )",
                {},
                [] {
                  // As in an app, `Object.<init>` is defined outside it.
                  auto* object_ctor = dynamic_cast<DexMethod*>(
                      DexMethod::get_method("Ljava/lang/Object;.<init>:()V"));
                  object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
                  object_ctor->set_external();
                  type_class(type::java_lang_Object())->add_method(object_ctor);
                }),
            2);
}

// `SLOW(Tag(FAST))` with `class Tag(val value: Any)`, whose constructor passes
// FAST to Kotlin's null assertion. The assertion only throws, through library
// code, when its argument is null, so it runs no app code.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsKotlinNullAssertion) {
  ClassCreator ic(DexType::make_type("Lkotlin/jvm/internal/Intrinsics;"));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* check = assembler::method_from_string(R"(
    (method (public static) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (if-nez v0 :not_null)
        (new-instance "Ljava/lang/NullPointerException;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v1) "Ljava/lang/NullPointerException;.<init>:(Ljava/lang/String;)V")
        (throw v2)
        (:not_null)
        (return-void)
      )
    )
  )");
  ic.add_method(check);
  ic.create();
  check->get_code()->build_cfg();
  ClassCreator tc(DexType::make_type("LTag;"));
  tc.set_super(type::java_lang_Object());
  tc.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LTag;.<init>:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (const-string "value")
        (move-result-pseudo-object v2)
        (invoke-static (v1 v2) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V")
        (return-void)
      )
    )
  )");
  tc.add_method(ctor);
  tc.create();
  ctor->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (new-instance "LTag;")
              (move-result-pseudo-object v0)
              (sget-object "LMode;.FAST:LMode;")
              (move-result-pseudo-object v5)
              (invoke-direct (v0 v5) "LTag;.<init>:(Ljava/lang/Object;)V")
              (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
            )"),
            2);
}

// A wrapper that RemoveNullcheckStringArg made for a null check whose code is
// marked `no_optimizations`: the code that runs may be anything, so the
// wrapper is no more trusted than the check it calls.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsUntrustedKotlinNullAssertion) {
  ClassCreator ic(DexType::make_type("Lkotlin/jvm/internal/Intrinsics;"));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* check = assembler::method_from_string(R"(
    (method (public static) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (return-void)
      )
    )
  )");
  auto* wrapper = assembler::method_from_string(R"(
    (method (public static) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V"
      (
        (load-param-object v0)
        (load-param v1)
        (const-string "value")
        (move-result-pseudo-object v2)
        (invoke-static (v0 v2) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V")
        (return-void)
      )
    )
  )");
  ic.add_method(check);
  ic.add_method(wrapper);
  ic.create();
  check->get_code()->build_cfg();
  wrapper->get_code()->build_cfg();
  check->rstate.set_no_optimizations();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (sget-object "LMode;.FAST:LMode;")
              (move-result-pseudo-object v0)
              (const v1 0)
              (invoke-static (v0 v1) "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_4:(Ljava/lang/Object;I)V")
            )"),
            0);
}

// Reading a static field of another class runs that class's initializer,
// which here reads SLOW while it is still null:
//
//   class Registry { static final boolean SLOW_KNOWN = Mode.SLOW != null; }
//   enum Mode { FAST, SLOW(record(Registry.SLOW_KNOWN)); ... }
//
// Exercises L02: the enum is still boxed, since Redex may change when static
// initializers run.
TEST_F(OptimizeEnumsTest, clinitAnalysisIgnoresTriggeredClassInitializer) {
  ClassCreator rc(DexType::make_type("LRegistry;"));
  rc.set_super(type::java_lang_Object());
  rc.set_access(ACC_PUBLIC | ACC_FINAL);
  rc.add_field(DexField::make_field("LRegistry;.SLOW_KNOWN:Z")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
  auto* clinit = assembler::method_from_string(R"(
    (method (public static constructor) "LRegistry;.<clinit>:()V"
      (
        (sget-object "LMode;.SLOW:LMode;")
        (move-result-pseudo-object v0)
        (if-eqz v0 :unassigned)
        (const v1 1)
        (goto :store)
        (:unassigned)
        (const v1 0)
        (:store)
        (sput-boolean v1 "LRegistry;.SLOW_KNOWN:Z")
        (return-void)
      )
    )
  )");
  rc.add_method(clinit);
  rc.create();
  clinit->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (sget-boolean "LRegistry;.SLOW_KNOWN:Z")
              (move-result-pseudo v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )"),
            2);
}

// A call into another class whose method reads SLOW: the analysis follows
// callees wherever they are defined.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsReadInAnotherClass) {
  ClassCreator rc(DexType::make_type("LReader;"));
  rc.set_super(type::java_lang_Object());
  rc.set_access(ACC_PUBLIC | ACC_FINAL);
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LReader;.readsSlow:()Z"
      (
        (sget-object "LMode;.SLOW:LMode;")
        (move-result-pseudo-object v0)
        (if-eqz v0 :unassigned)
        (const v1 1)
        (return v1)
        (:unassigned)
        (const v1 0)
        (return v1)
      )
    )
  )");
  rc.add_method(read);
  rc.create();
  read->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (invoke-static () "LReader;.readsSlow:()Z")
              (move-result v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )"),
            0);
}

// enum Mode { FAST, SLOW(probe()); ... }
// static boolean probe() { Callback.class.newInstance(); return true; }
// class Callback { Callback() { Mode.sink = Mode.SLOW; } }
// `Class.newInstance()`, a library method, runs the app constructor
// `Callback()`, which reads SLOW before it is assigned.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsClassNewInstance) {
  ClassCreator cbc(DexType::make_type("LCallback;"));
  cbc.set_super(type::java_lang_Object());
  cbc.set_access(ACC_PUBLIC);
  auto* ctor = assembler::method_from_string(R"(
    (method (public constructor) "LCallback;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (sget-object "LMode;.SLOW:LMode;")
        (move-result-pseudo-object v1)
        (sput-object v1 "LMode;.sink:Ljava/lang/Object;")
        (return-void)
      )
    )
  )");
  cbc.add_method(ctor);
  cbc.create();
  ctor->get_code()->build_cfg();
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (invoke-static () "LMode;.probe:()Z")
              (move-result v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )",
                                            {R"(
              (method (private static) "LMode;.probe:()Z"
                (
                  (const-class "LCallback;")
                  (move-result-pseudo-object v0)
                  (invoke-virtual (v0) "Ljava/lang/Class;.newInstance:()Ljava/lang/Object;")
                  (move-result-object v0)
                  (const v1 1)
                  (return v1)
                )
              )
            )"}),
            0);
}

// Before SLOW is assigned, `values()` throws, as the values array is still
// null, but would return the boxed constants once Mode is boxed.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsValuesCallBeforeAllAssigned) {
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (invoke-static () "LMode;.values:()[LMode;")
              (move-result-object v0)
              (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
            )",
                                            mode_values_methods()),
            0);
}

// Likewise `valueOf("SLOW")`, which looks the name up in the values array
// through the library method `Enum.valueOf`, whose code Redex does not have.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsValueOfCallBeforeAllAssigned) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (const-string "SLOW")
                  (move-result-pseudo-object v0)
                  (invoke-static (v0) "LMode;.valueOf:(Ljava/lang/String;)LMode;")
                  (move-result-object v0)
                  (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
                )",
                mode_values_methods(),
                [] {
                  DexMethod::get_method(
                      "Ljava/lang/Enum;.valueOf:(Ljava/lang/Class;Ljava/lang/"
                      "String;)Ljava/lang/Enum;")
                      ->as_def()
                      ->set_code(nullptr);
                }),
            0);
}

// Likewise a read of the values array itself, which is still null.
TEST_F(OptimizeEnumsTest,
       clinitAnalysisRejectsValuesArrayReadBeforeAllAssigned) {
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (sget-object "LMode;.$VALUES:[LMode;")
              (move-result-pseudo-object v0)
              (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
            )"),
            0);
}

// The code of a callee marked `no_optimizations` may not be what runs, so it
// may read SLOW.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsNoOptimizationsCallee) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (invoke-static () "LMode;.ready:()Z")
                  (move-result v0)
                  (sput-boolean v0 "LMode;.ready:Z")
                )",
                {R"(
                  (method (private static) "LMode;.ready:()Z"
                    (
                      (const v0 1)
                      (return v0)
                    )
                  )
                )"},
                [] {
                  DexMethod::get_method("LMode;.ready:()Z")
                      ->as_def()
                      ->rstate.set_no_optimizations();
                }),
            0);
}

// A callee that reads a constant through a second method, which calls back
// into the first: neither reads SLOW, so the enum is boxed.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsMutuallyRecursiveCallees) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (const v0 1)
                  (invoke-static (v0) "LMode;.ping:(I)Z")
                  (move-result v0)
                  (sput-boolean v0 "LMode;.ready:Z")
                )",
                {R"(
                  (method (private static) "LMode;.ping:(I)Z"
                    (
                      (load-param v0)
                      (if-eqz v0 :done)
                      (const v1 0)
                      (invoke-static (v1) "LMode;.pong:(I)Z")
                      (move-result v0)
                      (return v0)
                      (:done)
                      (const v0 1)
                      (return v0)
                    )
                  )
                )",
                 R"(
                  (method (private static) "LMode;.pong:(I)Z"
                    (
                      (load-param v0)
                      (invoke-static (v0) "LMode;.ping:(I)Z")
                      (move-result v0)
                      (return v0)
                    )
                  )
                )"}),
            2);
}

// The same two methods, where the second reads SLOW: the cycle does not hide
// the read.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsReadThroughRecursiveCallees) {
  EXPECT_EQ(constants_with_code_before_slow(
                R"(
                  (const v0 1)
                  (invoke-static (v0) "LMode;.ping:(I)Z")
                  (move-result v0)
                  (sput-boolean v0 "LMode;.ready:Z")
                )",
                {R"(
                  (method (private static) "LMode;.ping:(I)Z"
                    (
                      (load-param v0)
                      (if-eqz v0 :done)
                      (const v1 0)
                      (invoke-static (v1) "LMode;.pong:(I)Z")
                      (move-result v0)
                      (return v0)
                      (:done)
                      (const v0 1)
                      (return v0)
                    )
                  )
                )",
                 R"(
                  (method (private static) "LMode;.pong:(I)Z"
                    (
                      (load-param v0)
                      (sget-object "LMode;.SLOW:LMode;")
                      (move-result-pseudo-object v1)
                      (if-eqz v1 :unassigned)
                      (invoke-static (v0) "LMode;.ping:(I)Z")
                      (move-result v0)
                      (return v0)
                      (:unassigned)
                      (const v0 0)
                      (return v0)
                    )
                  )
                )"}),
            0);
}

/* `SLOW(Mode.viaHandle())` where `viaHandle()` makes the method handle call
`handle_call`. */
size_t constants_with_method_handle_call_before_slow(
    const std::string& handle_call, const std::function<void()>& edit = {}) {
  return constants_with_code_before_slow(
      R"(
        (invoke-static () "LMode;.viaHandle:()V")
      )",
      {R"(
        (method (private static) "LMode;.viaHandle:()V"
          (
            (sget-object "LMode;.sink:Ljava/lang/Object;")
            (move-result-pseudo-object v0)
            (check-cast v0 "Ljava/lang/invoke/MethodHandle;")
            (move-result-pseudo-object v0)
      )" +
       handle_call + R"(
            (return-void)
          )
        )
      )"},
      edit);
}

// A method handle call may run any code, which may read SLOW.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsCalleeInvokingMethodHandle) {
  EXPECT_EQ(constants_with_method_handle_call_before_slow(R"(
              (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
            )"),
            0);
}

// Likewise a call site. S-expressions cannot spell `invoke-custom`, so it
// replaces a placeholder call.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsCalleeInvokingCallSite) {
  EXPECT_EQ(constants_with_method_handle_call_before_slow(
                R"(
            (invoke-static () "LMode;.placeholder:()V")
          )",
                [] {
                  auto* via_handle =
                      DexMethod::get_method("LMode;.viaHandle:()V")->as_def();
                  for (auto& mie : cfg::InstructionIterable(
                           via_handle->get_code()->cfg())) {
                    if (mie.insn->has_method() &&
                        mie.insn->get_method()->str() == "placeholder") {
                      auto* call_site = new DexCallSite(
                          nullptr, DexString::make_string("run"),
                          DexProto::make_proto(type::_void(),
                                               DexTypeList::make_type_list({})),
                          {});
                      mie.insn->set_opcode(OPCODE_INVOKE_CUSTOM)
                          ->set_callsite(call_site);
                    }
                  }
                }),
            0);
}

// `SLOW(fastReady())` where `fastReady()` reads only FAST, which is assigned on
// every path to the call.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsCalleeReadingAssignedConstant) {
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (invoke-static () "LMode;.fastReady:()Z")
              (move-result v0)
              (sput-boolean v0 "LMode;.ready:Z")
            )",
                                            {R"(
              (method (private static) "LMode;.fastReady:()Z"
                (
                  (sget-object "LMode;.FAST:LMode;")
                  (move-result-pseudo-object v0)
                  (if-eqz v0 :unassigned)
                  (const v1 1)
                  (return v1)
                  (:unassigned)
                  (const v1 0)
                  (return v1)
                )
              )
            )"}),
            2);
}

// A read of SLOW in code that never runs cannot see null.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsReadInUnreachableCode) {
  EXPECT_EQ(constants_with_code_before_slow(R"(
              (const v0 0)
              (if-eqz v0 :skip)
              (sget-object "LMode;.SLOW:LMode;")
              (move-result-pseudo-object v0)
              (sput-object v0 "LMode;.sink:Ljava/lang/Object;")
              (:skip)
            )"),
            2);
}

/* An enum whose synthetic `$values()` never returns (not javac output):

  enum Tab {
    A;
    private static final Map<String, Tab> MAP = new HashMap<>();
    private static Tab[] $values() { throw new IllegalStateException(); }
    static { $VALUES = $values(); MAP.put("a", A); }
  }

OptimizeEnums' own inline_enum_values step inlines `$values()` into <clinit>,
which leaves the rest of <clinit> unreachable. The usage analysis that runs
next requires every block to be reachable.
*/
TEST_F(OptimizeEnumsTest, inlinedNonReturningValuesLeavesNoUnreachableBlocks) {
  auto store = create_enum_store();
  ClassCreator tc(DexType::make_type("LTab;"));
  tc.set_super(type::java_lang_Enum());
  tc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  tc.add_field(
      DexField::make_field("LTab;.A:LTab;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  tc.add_field(DexField::make_field("LTab;.$VALUES:[LTab;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  tc.add_field(DexField::make_field("LTab;.MAP:Ljava/util/Map;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL));
  tc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LTab;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  tc.add_method(assembler::method_from_string(R"(
    (method (private static synthetic) "LTab;.$values:()[LTab;"
      (
        (new-instance "Ljava/lang/IllegalStateException;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "Ljava/lang/IllegalStateException;.<init>:()V")
        (throw v0)
      )
    )
  )"));
  tc.add_method(assembler::method_from_string(R"(
    (method (public static) "LTab;.<clinit>:()V"
      (
        (new-instance "LTab;")
        (move-result-pseudo-object v0)
        (const-string "A")
        (move-result-pseudo-object v1)
        (const v2 0)
        (invoke-direct (v0 v1 v2) "LTab;.<init>:(Ljava/lang/String;I)V")
        (sput-object v0 "LTab;.A:LTab;")
        (invoke-static () "LTab;.$values:()[LTab;")
        (move-result-object v3)
        (sput-object v3 "LTab;.$VALUES:[LTab;")
        (new-instance "Ljava/util/HashMap;")
        (move-result-pseudo-object v4)
        (invoke-direct (v4) "Ljava/util/HashMap;.<init>:()V")
        (const-string "a")
        (move-result-pseudo-object v1)
        (sget-object "LTab;.A:LTab;")
        (move-result-pseudo-object v0)
        (invoke-interface (v4 v1 v0) "Ljava/util/Map;.put:(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;")
        (sput-object v4 "LTab;.MAP:Ljava/util/Map;")
        (return-void)
      )
    )
  )"));
  auto* tab = tc.create();
  store.add_classes({tab});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  ASSERT_EQ(inline_enum_values::run(tab), inline_enum_values::Result::kChanged);

  auto* tab_type = DexType::get_type("LTab;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(tab_type);
  optimize_enums::reject_unsafe_enums(scope, &config, [](auto, auto) {});
  EXPECT_EQ(inline_enum_values::run(tab),
            inline_enum_values::Result::kIneligible);

  optimize_enums::OptimizeEnumsPass first_pass;
  optimize_enums::OptimizeEnumsPass second_pass;
  PassManager manager({&first_pass, &second_pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  EXPECT_EQ(tab->get_super_class(), type::java_lang_Enum());
}

namespace {

// enum Tab { A; }, as javac 15+ compiles it, with `$values()`, and with
// `clinit_extra` at the end of <clinit> and `other_method` as another method
// when they are not empty.
DexClass* make_tab_enum(const std::string& clinit_extra,
                        const std::string& other_method) {
  ClassCreator tc(DexType::make_type("LTab;"));
  tc.set_super(type::java_lang_Enum());
  tc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  tc.add_field(
      DexField::make_field("LTab;.A:LTab;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  tc.add_field(DexField::make_field("LTab;.$VALUES:[LTab;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  tc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LTab;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )"));
  tc.add_method(assembler::method_from_string(R"(
    (method (private static synthetic) "LTab;.$values:()[LTab;"
      (
        (const v0 1)
        (new-array v0 "[LTab;")
        (move-result-pseudo-object v1)
        (const v0 0)
        (sget-object "LTab;.A:LTab;")
        (move-result-pseudo-object v2)
        (aput-object v2 v1 v0)
        (return-object v1)
      )
    )
  )"));
  tc.add_method(assembler::method_from_string(R"(
    (method (public static) "LTab;.<clinit>:()V"
      (
        (new-instance "LTab;")
        (move-result-pseudo-object v0)
        (const-string "A")
        (move-result-pseudo-object v1)
        (const v2 0)
        (invoke-direct (v0 v1 v2) "LTab;.<init>:(Ljava/lang/String;I)V")
        (sput-object v0 "LTab;.A:LTab;")
        (invoke-static () "LTab;.$values:()[LTab;")
        (move-result-object v3)
        (sput-object v3 "LTab;.$VALUES:[LTab;")
        )" + clinit_extra +
                                              R"(
        (return-void)
      )
    )
  )"));
  if (!other_method.empty()) {
    tc.add_method(assembler::method_from_string(other_method));
  }
  auto* tab = tc.create();
  walk::code(std::vector<DexClass*>{tab},
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  return tab;
}

} // namespace

TEST_F(OptimizeEnumsTest, inlineEnumValuesInlinesValuesCalledOnlyByClinit) {
  auto* tab = make_tab_enum("", "");
  EXPECT_EQ(inline_enum_values::run(tab), inline_enum_values::Result::kChanged);
  EXPECT_EQ(DexMethod::get_method("LTab;.$values:()[LTab;"), nullptr);
}

// `$values()` stays when a method handle calls it, in <clinit> or elsewhere in
// the enum: deleting it would leave the handle naming a method that does not
// exist. Such handles are tool-generated bytecode.
TEST_F(OptimizeEnumsTest, inlineEnumValuesKeepsValuesCalledByMethodHandle) {
  auto* tab = make_tab_enum(R"(
        (const-method-handle invoke-static "LTab;.$values:()[LTab;")
        (move-result-pseudo-object v4)
  )",
                            "");
  EXPECT_EQ(inline_enum_values::run(tab),
            inline_enum_values::Result::kIneligible);
}

TEST_F(OptimizeEnumsTest,
       inlineEnumValuesKeepsValuesCalledByMethodHandleInOtherMethod) {
  auto* tab = make_tab_enum("", R"(
    (method (public static) "LTab;.valuesHandle:()Ljava/lang/invoke/MethodHandle;"
      (
        (const-method-handle invoke-static "LTab;.$values:()[LTab;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  EXPECT_EQ(inline_enum_values::run(tab),
            inline_enum_values::Result::kIneligible);
}

// javac calls `$values()` once, but other DEX producers may call it again in
// <clinit>, as in this Java-like code (`make_tab_enum` emits the first call):
//
//   static {
//     A = new Tab("A", 0);
//     $VALUES = $values();
//     ALL = Arrays.asList($values());
//   }
//
// Inlining one call would leave the other calling the deleted method, and
// inlining both would duplicate the array construction, so `$values()` stays.
TEST_F(OptimizeEnumsTest, inlineEnumValuesKeepsValuesCalledTwiceByClinit) {
  auto* tab = make_tab_enum(R"(
        (invoke-static () "LTab;.$values:()[LTab;")
        (move-result-object v4)
        (invoke-static (v4) "Ljava/util/Arrays;.asList:([Ljava/lang/Object;)Ljava/util/List;")
  )",
                            "");
  EXPECT_EQ(inline_enum_values::run(tab),
            inline_enum_values::Result::kIneligible);
  EXPECT_NE(DexMethod::get_method("LTab;.$values:()[LTab;"), nullptr);
}

// An Object parameter passed to a method handle call may reach any code, so an
// enum passed for it cannot be boxed:
//
//   static void print(Object value) throws Throwable { PRINT.invoke(value); }
TEST_F(OptimizeEnumsTest, objectParamPassedToMethodHandleCallIsNotSafe) {
  auto summary = get_summary(R"(
    (method (public static) "LFoo;.call:(Ljava/lang/invoke/MethodHandle;Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (load-param-object v1)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )");
  EXPECT_FALSE(summary.safe_params.contains(1));
}

// The same for an Object parameter passed to a call site.
TEST_F(OptimizeEnumsTest, objectParamPassedToCallSiteIsNotSafe) {
  // The `invoke-static` becomes an `invoke-custom`.
  auto summary = get_summary(
      R"(
    (method (public static) "LFoo;.link:(Ljava/lang/Object;)V"
     (
      (load-param-object v0)
      (invoke-static (v0) "LFoo;.placeholder:(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )",
      [](DexMethod* method) {
        redex::make_invoke_custom(method->get_code(), "run",
                                  "(Ljava/lang/Object;)V");
      });
  EXPECT_FALSE(summary.safe_params.contains(0));
}

// `Arrays.asList(new Object[] {Bar.Y})`, with the array built by
// filled-new-array: the enum escapes into an Object[], so Bar must not be boxed
// as an Integer.
TEST_F(OptimizeEnumsTest, enumStoredByFilledNewArrayIsRejected) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.list:()Ljava/util/List;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (filled-new-array (v0) "[Ljava/lang/Object;")
        (move-result-object v1)
        (invoke-static (v1) "Ljava/util/Arrays;.asList:([Ljava/lang/Object;)Ljava/util/List;")
        (move-result-object v2)
        (return-object v2)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  std::set<optimize_enums::UnsafeType> bar_reasons;
  std::mutex reasons_mutex;
  optimize_enums::reject_unsafe_enums(
      scope, &config, [&](const DexType* type, optimize_enums::UnsafeType u) {
        if (type == bar_type) {
          std::lock_guard<std::mutex> lock(reasons_mutex);
          bar_reasons.insert(u);
        }
      });
  EXPECT_EQ(bar_reasons,
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageCastFilledNewArray});
}

// `Bar[][] rows = {new Bar[] {Bar.Y}};` with both arrays built by
// filled-new-array: the outer one stores a row, a `Bar[]`, so every value stays
// a Bar, and Bar is boxed in both array types.
TEST_F(OptimizeEnumsTest, rowStoredByFilledNewArrayLetsEnumBeBoxed) {
  auto* make = run_pass_on_rows_maker(R"(
    (method (public static) "LRows;.make:()[[LBar;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (filled-new-array (v0) "[LBar;")
        (move-result-object v1)
        (filled-new-array (v1) "[[LBar;")
        (move-result-object v2)
        (return-object v2)
      )
    )
  )");
  EXPECT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  EXPECT_EQ(show(make->get_proto()->get_rtype()), "[[Ljava/lang/Integer;");
  make->get_code()->build_cfg();
  for (const auto& mie : cfg::InstructionIterable(make->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_FILLED_NEW_ARRAY) {
      EXPECT_EQ(type::make_array_element_type(mie.insn->get_type()),
                type::java_lang_Integer());
    }
  }
}

namespace {

// Run the usage analysis over the Bar store plus `LUser;` with `methods`, and
// return the reasons Bar was rejected for.
std::set<optimize_enums::UnsafeType> bar_rejection_reasons(
    const std::vector<DexMethod*>& methods) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  for (auto* method : methods) {
    uc.add_method(method);
  }
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  std::mutex reasons_mutex;
  std::set<optimize_enums::UnsafeType> reasons;
  optimize_enums::reject_unsafe_enums(
      scope, &config,
      [&](const DexType* type, optimize_enums::UnsafeType reason) {
        if (type == bar_type) {
          std::lock_guard<std::mutex> lock(reasons_mutex);
          reasons.insert(reason);
        }
      });
  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type) == 0u,
            !reasons.empty());
  return reasons;
}

} // namespace

TEST_F(OptimizeEnumsTest, enumPassedToMethodHandleCallIsRejected) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.call:(Ljava/lang/invoke/MethodHandle;)V"
     (
      (load-param-object v0)
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v1)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invoke:([Ljava/lang/Object;)Ljava/lang/Object;" "(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsagePassedToCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumNamedByMethodHandleCallPrototypeIsRejected) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.callTyped:(Ljava/lang/invoke/MethodHandle;)V"
     (
      (load-param-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()LBar;")
      (return-void)
     )
    )
  )");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumPassedToCallSiteIsRejected) {
  // The `invoke-static` becomes an `invoke-custom`.
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.link:()V"
     (
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LUser;.placeholder:(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )");
  redex::make_invoke_custom(method->get_code(), "run", "(Ljava/lang/Object;)V");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsagePassedToCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumNamedByCallSiteMethodHandleIsRejected) {
  // A tool-generated call site with an app-defined bootstrap method, whose
  // bootstrap arguments include a method handle to `User.take(Bar)`.
  auto* take = assembler::method_from_string(R"(
    (method (public static) "LUser;.take:(LBar;)V"
     (
      (load-param-object v0)
      (return-void)
     )
    )
  )");
  // The `invoke-static` becomes an `invoke-custom`.
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.lambda:()V"
     (
      (invoke-static () "LUser;.placeholder:()Ljava/util/function/Consumer;")
      (return-void)
     )
    )
  )");
  std::vector<std::unique_ptr<DexEncodedValue>> args;
  args.push_back(
      std::make_unique<DexEncodedValueMethodHandle>(redex::make_method_handle(
          METHOD_HANDLE_TYPE_INVOKE_STATIC, "LUser;.take:(LBar;)V")));
  redex::make_invoke_custom(method->get_code(), "accept",
                            "()Ljava/util/function/Consumer;", std::move(args));
  EXPECT_EQ(
      bar_rejection_reasons({take, method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumNamedByCallSiteMethodTypeIsRejected) {
  // A tool-generated call site with an app-defined bootstrap method, whose
  // bootstrap arguments include the method type `(LBar;)V`.
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.lambda:()V"
     (
      (invoke-static () "LUser;.placeholder:()Ljava/util/function/Consumer;")
      (return-void)
     )
    )
  )");
  std::vector<std::unique_ptr<DexEncodedValue>> args;
  args.push_back(std::make_unique<DexEncodedValueMethodType>(
      DexProto::make_proto("(LBar;)V")));
  redex::make_invoke_custom(method->get_code(), "accept",
                            "()Ljava/util/function/Consumer;", std::move(args));
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumNamedByConstMethodTypeIsRejected) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.type:()V"
     (
      (const-method-type "(LBar;)V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumFieldTypeOfConstMethodHandleIsRejected) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.handle:()V"
     (
      (const-method-handle static-get "LUser;.f:LBar;")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

TEST_F(OptimizeEnumsTest, enumInMethodOfConstMethodHandleIsRejected) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LUser;.handle:()V"
     (
      (const-method-handle invoke-static "LUser;.take:(LBar;)V")
      (move-result-pseudo-object v0)
      (return-void)
     )
    )
  )");
  EXPECT_EQ(
      bar_rejection_reasons({method}),
      std::set<optimize_enums::UnsafeType>{
          optimize_enums::UnsafeType::kUsageNamedByCallSiteOrMethodHandle});
}

namespace {

// Adds the generated `values` and `valueOf` to `bar` and returns them.
std::pair<DexMethod*, DexMethod*> add_generated_methods(DexClass* bar) {
  auto* values = assembler::method_from_string(R"(
    (method (public static) "LBar;.values:()[LBar;"
     (
      (sget-object "LBar;.$VALUES:[LBar;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  auto* value_of = assembler::method_from_string(R"(
    (method (public static) "LBar;.valueOf:(Ljava/lang/String;)LBar;"
     (
      (load-param-object v0)
      (const-class "LBar;")
      (move-result-pseudo-object v1)
      (invoke-static (v1 v0) "Ljava/lang/Enum;.valueOf:(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;")
      (move-result-object v1)
      (check-cast v1 "LBar;")
      (move-result-pseudo-object v1)
      (return-object v1)
     )
    )
  )");
  bar->add_method(values);
  bar->add_method(value_of);
  return {values, value_of};
}

// Run the analysis that deletes unused generated enum methods over the Bar
// store, with `values` and `valueOf` added to Bar, plus `LUser;` with
// `caller`, and return the names of the generated methods it keeps.
std::set<std::string> generated_methods_kept(DexMethod* caller) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  auto [values, value_of] = add_generated_methods(bar);
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(caller);
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::EnumAnalyzeGeneratedMethods analyzer;
  analyzer.consider_enum_type(bar->get_type(), value_of, values);
  analyzer.transform_code(scope);
  std::set<std::string> kept;
  for (const auto* method : bar->get_dmethods()) {
    if (method == values || method == value_of) {
      kept.insert(method->get_name()->str_copy());
    }
  }
  return kept;
}

} // namespace

// `static Object[] all() { return new Object[] {Bar.Y}; }` with the array built
// by filled-new-array: the enum escapes as an Object, and code that receives
// it can call `values` reflectively through its class, so both are kept.
TEST_F(OptimizeEnumsTest, enumStoredByFilledNewArrayKeepsGeneratedMethods) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.all:()[Ljava/lang/Object;"
     (
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v0)
      (filled-new-array (v0) "[Ljava/lang/Object;")
      (move-result-object v1)
      (return-object v1)
     )
    )
  )");
  EXPECT_EQ(generated_methods_kept(caller),
            (std::set<std::string>{"valueOf", "values"}));
}

// `static int ordinal(Bar bar) { return bar.ordinal(); }` makes an allowed
// call, so the pass deletes Bar's `values` and `valueOf` with boxing disabled.
// The input defines only some of the allowlisted `java.lang.Enum` methods, as
// an input loaded without the SDK does, and the pass runs in two contexts in a
// row.
TEST_F(OptimizeEnumsTest, allowedCallWithoutSdkLetsGeneratedMethodsGo) {
  for (int run = 0; run < 2; ++run) {
    if (run > 0) {
      delete g_redex;
      g_redex = new RedexContext();
    }
    auto store = create_enum_store();
    auto* bar = type_class(DexType::get_type("LBar;"));
    auto [values, value_of] = add_generated_methods(bar);
    ClassCreator uc(DexType::make_type("LUser;"));
    uc.set_super(type::java_lang_Object());
    uc.set_access(ACC_PUBLIC);
    uc.add_method(assembler::method_from_string(R"(
      (method (public static) "LUser;.ordinal:(LBar;)I"
       (
        (load-param-object v0)
        (invoke-virtual (v0) "LBar;.ordinal:()I")
        (move-result v1)
        (return v1)
       )
      )
    )"));
    store.add_classes({uc.create()});
    DexStoresVector stores({std::move(store)});
    walk::code(build_class_scope(stores),
               [](DexMethod*, IRCode& code) { code.build_cfg(); });

    Json::Value json_conf;
    json_conf["OptimizeEnumsPass"]["max_enum_size"] = 0;
    ConfigFiles conf(json_conf);
    conf.parse_global_config();
    optimize_enums::OptimizeEnumsPass pass;
    PassManager manager({&pass}, conf, RedexOptions{});
    manager.run_passes(stores, conf);

    const auto& dmethods = bar->get_dmethods();
    EXPECT_EQ(std::find(dmethods.begin(), dmethods.end(), values),
              dmethods.end());
    EXPECT_EQ(std::find(dmethods.begin(), dmethods.end(), value_of),
              dmethods.end());
  }
}

// A method handle to `values` keeps it.
TEST_F(OptimizeEnumsTest, methodHandleToValuesKeepsIt) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.handle:()Ljava/lang/invoke/MethodHandle;"
     (
      (const-method-handle invoke-static "LBar;.values:()[LBar;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  EXPECT_EQ(generated_methods_kept(caller), std::set<std::string>{"values"});
}

// A method handle to `valueOf` keeps it, and `values`, which it calls.
TEST_F(OptimizeEnumsTest, methodHandleToValueOfKeepsBoth) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.handle:()Ljava/lang/invoke/MethodHandle;"
     (
      (const-method-handle invoke-static "LBar;.valueOf:(Ljava/lang/String;)LBar;")
      (move-result-pseudo-object v0)
      (return-object v0)
     )
    )
  )");
  EXPECT_EQ(generated_methods_kept(caller),
            (std::set<std::string>{"valueOf", "values"}));
}

// A tool-generated call site with an app-defined bootstrap method, whose
// bootstrap arguments include a method handle to `Bar.values`, keeps `values`.
TEST_F(OptimizeEnumsTest, callSiteNamingValuesKeepsIt) {
  // The `invoke-static` becomes an `invoke-custom`.
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.supplier:()Ljava/util/function/Supplier;"
     (
      (invoke-static () "LUser;.placeholder:()Ljava/util/function/Supplier;")
      (move-result-object v0)
      (return-object v0)
     )
    )
  )");
  std::vector<std::unique_ptr<DexEncodedValue>> args;
  args.push_back(
      std::make_unique<DexEncodedValueMethodHandle>(redex::make_method_handle(
          METHOD_HANDLE_TYPE_INVOKE_STATIC, "LBar;.values:()[LBar;")));
  redex::make_invoke_custom(caller->get_code(), "get",
                            "()Ljava/util/function/Supplier;", std::move(args));
  EXPECT_EQ(generated_methods_kept(caller), std::set<std::string>{"values"});
}

// An enum passed to a method handle call may reach code that calls `valueOf`
// or `values` on its class, so both are kept.
TEST_F(OptimizeEnumsTest, enumPassedToMethodHandleCallKeepsBoth) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.call:(Ljava/lang/invoke/MethodHandle;)V"
     (
      (load-param-object v0)
      (sget-object "LBar;.Y:LBar;")
      (move-result-pseudo-object v1)
      (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(Ljava/lang/Object;)V")
      (return-void)
     )
    )
  )");
  EXPECT_EQ(generated_methods_kept(caller),
            (std::set<std::string>{"valueOf", "values"}));
}

// `Bar bar = (Bar) handle.invokeExact(); bar.getClass();` exposes Bar's class,
// through which code can call `values` reflectively, so both are kept.
TEST_F(OptimizeEnumsTest, classOfEnumReturnedByMethodHandleCallKeepsBoth) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LUser;.call:(Ljava/lang/invoke/MethodHandle;)Ljava/lang/Class;"
     (
      (load-param-object v0)
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()LBar;")
      (move-result-object v1)
      (invoke-virtual (v1) "Ljava/lang/Object;.getClass:()Ljava/lang/Class;")
      (move-result-object v2)
      (return-object v2)
     )
    )
  )");
  EXPECT_EQ(generated_methods_kept(caller),
            (std::set<std::string>{"valueOf", "values"}));
}

/* Run OptimizeEnumsPass over Bar and a user of Bar that passes a constant
through an Object-typed identity method, like this Java code:

class User {
  static Object identity(Object x) { return x; }
  static String show() { return String.valueOf(identity(Bar.Y)); }
  ...
}

javac emits no check-cast on the result of identity(), so the verifier types it
as Object, while the parameter summary of identity() tells the analysis that it
is a Bar.
*/
DexClass* run_pass_with_user(const std::vector<std::string>& user_methods) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )"));
  for (const auto& method : user_methods) {
    uc.add_method(assembler::method_from_string(method));
  }
  auto* user = uc.create();
  for (auto* m : user->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({user});
  DexStoresVector stores({std::move(store)});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);
  for (auto* m : user->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return user;
}

size_t count_integer_casts(DexMethod* method) {
  size_t count = 0;
  for (const auto& mie : cfg::InstructionIterable(method->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_CHECK_CAST &&
        mie.insn->get_type() == type::java_lang_Integer()) {
      ++count;
    }
  }
  return count;
}

// String.valueOf(Object) and StringBuilder.append(Object) on such a value are
// rewritten into helpers that take an Integer, so the value needs a cast to
// Integer for the method to verify.
TEST_F(OptimizeEnumsTest, objectReturningCallResultIsCastToInteger) {
  auto* user = run_pass_with_user({R"(
      (method (public static) "LUser;.show:()Ljava/lang/String;"
        (
          (sget-object "LBar;.Y:LBar;")
          (move-result-pseudo-object v0)
          (invoke-static (v0) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
          (move-result-object v1)
          (invoke-static (v1) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
          (move-result-object v2)
          (return-object v2)
        )
      )
    )",
                                   R"(
      (method (public static) "LUser;.append:(Ljava/lang/StringBuilder;)Ljava/lang/String;"
        (
          (load-param-object v0)
          (sget-object "LBar;.Z:LBar;")
          (move-result-pseudo-object v1)
          (invoke-static (v1) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
          (move-result-object v2)
          (move-object v3 v2)
          (invoke-virtual (v0 v3) "Ljava/lang/StringBuilder;.append:(Ljava/lang/Object;)Ljava/lang/StringBuilder;")
          (move-result-object v0)
          (invoke-virtual (v0) "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;")
          (move-result-object v0)
          (return-object v0)
        )
      )
    )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))))
      << "Bar must be transformed for this test to be meaningful";
  for (const char* name : {"show", "append"}) {
    auto* method = user->find_method_from_simple_deobfuscated_name(name);
    ASSERT_NE(method, nullptr) << name;
    EXPECT_EQ(count_integer_casts(method), 1) << show(method);
    IRTypeChecker checker(method);
    checker.run();
    EXPECT_TRUE(checker.good()) << name << ": " << checker.what();
  }
}

// Inside a try region the inserted cast can throw like any check-cast, so it
// gets the same exception edge as the call that takes the value.
TEST_F(OptimizeEnumsTest, castInsideTryKeepsExceptionEdge) {
  auto* user = run_pass_with_user({R"(
      (method (public static) "LUser;.show:()Ljava/lang/String;"
        (
          (.try_start a)
          (sget-object "LBar;.Y:LBar;")
          (move-result-pseudo-object v0)
          (invoke-static (v0) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
          (move-result-object v1)
          (invoke-static (v1) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
          (move-result-object v2)
          (.try_end a)
          (return-object v2)
          (.catch (a) "Ljava/lang/RuntimeException;")
          (const-string "")
          (move-result-pseudo-object v2)
          (return-object v2)
        )
      )
    )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  auto* method = user->find_method_from_simple_deobfuscated_name("show");
  ASSERT_NE(method, nullptr);
  auto& cfg = method->get_code()->cfg();
  size_t casts = 0;
  for (auto* block : cfg.blocks()) {
    for (const auto& mie : InstructionIterable(block)) {
      if (mie.insn->opcode() == OPCODE_CHECK_CAST &&
          mie.insn->get_type() == type::java_lang_Integer()) {
        ++casts;
        EXPECT_FALSE(cfg.get_succ_edges_of_type(block, cfg::EDGE_THROW).empty())
            << show(cfg);
      }
    }
  }
  EXPECT_EQ(casts, 1) << show(cfg);
  IRTypeChecker checker(method);
  checker.run();
  EXPECT_TRUE(checker.good()) << checker.what();
}

// Bar b = null; int x = b.x; int y = b.x; takesEnum(b);
// `b` is the constant null, which the verifier accepts as an Integer, so its
// field reads get no cast, and it can still be passed as an `Enum`.
TEST_F(OptimizeEnumsTest, nullConstantGetsNoIntegerCast) {
  auto* user = run_pass_with_user({R"(
      (method (public static) "LUser;.takesEnum:(Ljava/lang/Enum;)V"
        (
          (load-param-object v0)
          (return-void)
        )
      )
    )",
                                   R"(
      (method (public static) "LUser;.readTwice:()I"
        (
          (const v0 0)
          (iget v0 "LBar;.x:I")
          (move-result-pseudo v1)
          (iget v0 "LBar;.x:I")
          (move-result-pseudo v2)
          (invoke-static (v0) "LUser;.takesEnum:(Ljava/lang/Enum;)V")
          (return v1)
        )
      )
    )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  auto* method = user->find_method_from_simple_deobfuscated_name("readTwice");
  ASSERT_NE(method, nullptr);
  EXPECT_EQ(count_integer_casts(method), 0) << show(method);
  IRTypeChecker checker(method);
  checker.run();
  EXPECT_TRUE(checker.good()) << checker.what();
}

// A value that no rewritten instruction needs as an Integer gets no cast.
TEST_F(OptimizeEnumsTest, noCastWithoutIntegerUse) {
  auto* user = run_pass_with_user({R"(
      (method (public static) "LUser;.isNull:()Z"
        (
          (sget-object "LBar;.Y:LBar;")
          (move-result-pseudo-object v0)
          (invoke-static (v0) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
          (move-result-object v1)
          (const v2 0)
          (if-nez v1 :nonnull)
          (const v2 1)
          (:nonnull)
          (return v2)
        )
      )
    )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  auto* method = user->find_method_from_simple_deobfuscated_name("isNull");
  ASSERT_NE(method, nullptr);
  EXPECT_EQ(count_integer_casts(method), 0) << show(method);
}

// javac emits the enum cast in String.valueOf((Bar) identity(Bar.Y)).
// Rewriting that cast already gives the verifier an Integer.
TEST_F(OptimizeEnumsTest, explicitEnumCastNeedsNoAdditionalIntegerCast) {
  auto* user = run_pass_with_user({R"(
    (method (public static) "LUser;.show:()Ljava/lang/String;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LUser;.identity:(Ljava/lang/Object;)Ljava/lang/Object;")
        (move-result-object v1)
        (check-cast v1 "LBar;")
        (move-result-pseudo-object v1)
        (invoke-static (v1) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
        (move-result-object v2)
        (return-object v2)
      )
    )
  )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  auto* method = user->find_method_from_simple_deobfuscated_name("show");
  ASSERT_NE(method, nullptr);
  EXPECT_EQ(count_integer_casts(method), 1) << show(method->get_code()->cfg());
}

// Defensive bytecode: a redundant Object cast erases the verifier's type.
TEST_F(OptimizeEnumsTest, objectCastResultGetsIntegerCast) {
  auto* user = run_pass_with_user({R"(
    (method (public static) "LUser;.show:()Ljava/lang/String;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (check-cast v0 "Ljava/lang/Object;")
        (move-result-pseudo-object v1)
        (invoke-static (v1) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
        (move-result-object v2)
        (return-object v2)
      )
    )
  )"});
  ASSERT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
  auto* method = user->find_method_from_simple_deobfuscated_name("show");
  ASSERT_NE(method, nullptr);
  EXPECT_EQ(count_integer_casts(method), 1) << show(method->get_code()->cfg());
  IRTypeChecker checker(method);
  checker.run();
  EXPECT_TRUE(checker.good()) << checker.what();
}

/* An enum whose constructor writes a field of another object, like this Java
code:

class Box { int n; }
class Holder { static Box BOX = new Box(); }
enum WritesBox {
  A(Holder.BOX);
  WritesBox(Box b) { b.n = 7; }
}

Initializing WritesBox sets Holder.BOX.n to 7. Boxing the enum would delete
the constructor call from <clinit>, and the write with it, so the enum must
stay.
*/
TEST_F(OptimizeEnumsTest, constructorWritingAnotherObjectKeepsEnum) {
  auto store = create_enum_store();

  ClassCreator bc(DexType::make_type("LBox;"));
  bc.set_super(type::java_lang_Object());
  bc.set_access(ACC_PUBLIC);
  bc.add_field(DexField::make_field("LBox;.n:I")->make_concrete(ACC_PUBLIC));
  auto* box = bc.create();

  ClassCreator hc(DexType::make_type("LHolder;"));
  hc.set_super(type::java_lang_Object());
  hc.set_access(ACC_PUBLIC);
  hc.add_field(DexField::make_field("LHolder;.BOX:LBox;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  auto* holder = hc.create();

  ClassCreator ec(DexType::make_type("LWritesBox;"));
  ec.set_super(type::java_lang_Enum());
  ec.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  ec.add_field(DexField::make_field("LWritesBox;.A:LWritesBox;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  ec.add_field(DexField::make_field("LWritesBox;.$VALUES:[LWritesBox;")
                   ->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC));
  ec.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LWritesBox;.<init>:(Ljava/lang/String;ILBox;)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (load-param-object v3)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (const v4 7)
        (iput v4 v3 "LBox;.n:I")
        (return-void)
      )
    )
  )"));
  ec.add_method(assembler::method_from_string(R"(
    (method (public static) "LWritesBox;.<clinit>:()V"
      (
        (sget-object "LHolder;.BOX:LBox;")
        (move-result-pseudo-object v3)
        (const-string "A")
        (move-result-pseudo-object v0)
        (const v1 0)
        (new-instance "LWritesBox;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1 v3) "LWritesBox;.<init>:(Ljava/lang/String;ILBox;)V")
        (sput-object v2 "LWritesBox;.A:LWritesBox;")
        (const v4 1)
        (new-array v4 "[LWritesBox;")
        (move-result-pseudo-object v4)
        (const v5 0)
        (aput-object v2 v4 v5)
        (sput-object v4 "LWritesBox;.$VALUES:[LWritesBox;")
        (return-void)
      )
    )
  )"));
  auto* writes_box = ec.create();
  for (auto* m : writes_box->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({box, holder, writes_box});
  DexStoresVector stores({std::move(store)});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);

  EXPECT_TRUE(is_enum(writes_box));
  EXPECT_FALSE(writes_box->get_ctors().empty());
  // Bar, whose constructor writes only its own field, is still boxed.
  EXPECT_FALSE(is_enum(type_class(DexType::get_type("LBar;"))));
}
/* Create an enum whose int and long constructors delegate to each other, like
this hand-written Java-like code (javac and kotlinc reject recursive
constructor invocation, so only hand-written bytecode has this shape):

enum Cycle {
  A;  // or A(0) when clinit_enters_cycle
  Cycle() { super(); }
  Cycle(int i) { this(0L); }
  Cycle(long l) { this(0); }
}
*/
DexClass* create_ctor_cycle_enum(const std::string& name,
                                 bool clinit_enters_cycle = false) {
  auto with_name = [&](std::string s_expr) {
    boost::replace_all(
        s_expr,
        "CONSTRUCT_A",
        clinit_enters_cycle
            ? R"((invoke-direct (v2 v0 v1 v1) "LE;.<init>:(Ljava/lang/String;II)V"))"
            : R"((invoke-direct (v2 v0 v1) "LE;.<init>:(Ljava/lang/String;I)V"))");
    boost::replace_all(s_expr, "LE;", name);
    return s_expr;
  };
  ClassCreator cc(DexType::make_type(name));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field(with_name("LE;.A:LE;"))
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  cc.add_field(DexField::make_field(with_name("LE;.$VALUES:[LE;"))
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (private constructor) "LE;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
        (return-void)
      )
    )
  )")));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (private constructor) "LE;.<init>:(Ljava/lang/String;II)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (load-param v3)
        (const-wide v4 0)
        (invoke-direct (v0 v1 v2 v4) "LE;.<init>:(Ljava/lang/String;IJ)V")
        (return-void)
      )
    )
  )")));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (private constructor) "LE;.<init>:(Ljava/lang/String;IJ)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (load-param-wide v3)
        (const v5 0)
        (invoke-direct (v0 v1 v2 v5) "LE;.<init>:(Ljava/lang/String;II)V")
        (return-void)
      )
    )
  )")));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (public static) "LE;.<clinit>:()V"
      (
        (const-string "A")
        (move-result-pseudo-object v0)
        (const v1 0)
        (new-instance "LE;")
        (move-result-pseudo-object v2)
        CONSTRUCT_A
        (sput-object v2 "LE;.A:LE;")
        (const v3 1)
        (new-array v3 "[LE;")
        (move-result-pseudo-object v4)
        (aput-object v2 v4 v1)
        (sput-object v4 "LE;.$VALUES:[LE;")
        (return-void)
      )
    )
  )")));
  auto* cls = cc.create();
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return cls;
}

int64_t get_metric(const PassManager& manager,
                   const Pass& pass,
                   const std::string& key) {
  for (const auto& info : manager.get_pass_info()) {
    if (info.pass == &pass) {
      auto it = info.metrics.find(key);
      return it == info.metrics.end() ? 0 : it->second;
    }
  }
  ADD_FAILURE() << "OptimizeEnumsPass did not run";
  return -1;
}

/* Create an enum whose only constructor calls `delegate` where it would call
`Enum.<init>`, like this hand-written Java-like code:

enum E {
  A;
  E() { delegate(); }
}
*/
DexClass* create_enum_with_ctor_delegating_to(const std::string& name,
                                              const std::string& delegate) {
  auto with_name = [&](std::string s_expr) {
    boost::replace_all(s_expr, "LE;", name);
    boost::replace_all(s_expr, "DELEGATE", delegate);
    return s_expr;
  };
  ClassCreator cc(DexType::make_type(name));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field(with_name("LE;.A:LE;"))
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (private constructor) "LE;.<init>:(Ljava/lang/String;I)V"
      (
        (load-param-object v0)
        (load-param-object v1)
        (load-param v2)
        (invoke-direct (v0 v1 v2) "DELEGATE")
        (return-void)
      )
    )
  )")));
  cc.add_method(assembler::method_from_string(with_name(R"(
    (method (public static) "LE;.<clinit>:()V"
      (
        (const-string "A")
        (move-result-pseudo-object v0)
        (const v1 0)
        (new-instance "LE;")
        (move-result-pseudo-object v2)
        (invoke-direct (v2 v0 v1) "LE;.<init>:(Ljava/lang/String;I)V")
        (sput-object v2 "LE;.A:LE;")
        (return-void)
      )
    )
  )")));
  auto* cls = cc.create();
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return cls;
}

// Defensive: a constructor whose delegating call names a constructor its class
// does not define has no known ordinal parameter, so the ordinal analysis
// leaves the enum unanalyzed.
TEST_F(OptimizeEnumsTest, ctorDelegatingToUndefinedCtorLeavesEnumUnoptimized) {
  auto store = create_enum_store();
  auto* undefined = create_enum_with_ctor_delegating_to(
      "LDelegatesToUndefined;",
      "LDelegatesToUndefined;.<init>:(Ljava/lang/String;Z)V");
  store.add_classes({undefined});
  DexStoresVector stores({std::move(store)});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();

  manager.run_passes(stores, dummy_config);

  EXPECT_EQ(undefined->get_super_class(), type::java_lang_Enum());
  EXPECT_EQ(get_metric(manager, pass, "num_ordinal_bail_non_unique_delegate"),
            1);
}

// The ordinal analysis runs for every enum, candidate or not. A cycle of
// delegating constructors never reaches `Enum.<init>`, so it must leave the
// enum unanalyzed instead of following the cycle forever.
TEST_F(OptimizeEnumsTest, ctorDelegationCycleLeavesEnumUnoptimized) {
  auto store = create_enum_store();
  auto* cycle = create_ctor_cycle_enum("LCtorCycle;");
  store.add_classes({cycle});
  DexStoresVector stores({std::move(store)});

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();

  manager.run_passes(stores, dummy_config);

  EXPECT_EQ(cycle->get_super_class(), type::java_lang_Enum());
  EXPECT_TRUE(is_enum(cycle));
  EXPECT_EQ(get_metric(manager, pass, "num_ordinal_bail_ctor_delegation_cycle"),
            1);
}

namespace {

struct EnumObservationCase {
  const char* name;
  const char* instructions;
  bool bar_safe;
  bool baz_safe;
  // Baz has no constants, so the pass itself keeps it an enum. Bar is boxed
  // by the pass where its only problem was meeting a candidate Baz, since
  // comparing with an enum that stays an enum keeps its result.
  bool bar_boxed_beside_enum_baz{false};
};

class OptimizeEnumsObservationTest
    : public OptimizeEnumsTest,
      public WithParamInterface<EnumObservationCase> {};

TEST_P(OptimizeEnumsObservationTest, preservesObservedObjects) {
  const auto& test = GetParam();
  auto store = create_enum_store();
  auto* bar_type = DexType::get_type("LBar;");
  auto* baz_type = DexType::make_type("LBaz;");
  ClassCreator bc(baz_type);
  bc.set_super(type::java_lang_Enum());
  bc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  store.add_classes({bc.create()});
  ClassCreator mc(DexType::make_type("LMarker;"));
  mc.set_super(type::java_lang_Object());
  mc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  store.add_classes({mc.create()});
  ClassCreator sc(type::java_lang_String());
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC | ACC_FINAL);
  store.add_classes({sc.create()});

  ClassCreator gc(DexType::make_type("Lcom/google/common/base/Objects;"));
  gc.set_super(type::java_lang_Object());
  gc.set_access(ACC_PUBLIC);
  auto* equal = assembler::method_from_string(R"(
    (method (public static) "Lcom/google/common/base/Objects;.equal:(Ljava/lang/Object;Ljava/lang/Object;)Z"
      ((load-param-object v0)
       (load-param-object v1)
       (if-eq v0 v1 :equal)
       (if-eqz v0 :unequal)
       (invoke-virtual (v0 v1) "Ljava/lang/Object;.equals:(Ljava/lang/Object;)Z")
       (move-result v2)
       (return v2)
       (:equal)
       (const v2 1)
       (return v2)
       (:unequal)
       (const v2 0)
       (return v2)))
  )");
  gc.add_method(equal);
  store.add_classes({gc.create()});

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(std::string(R"(
        (method (public static) "LUser;.observe:(LBar;LBar;LBaz;Ljava/lang/Integer;Ljava/lang/Object;Z)V"
          (
            (load-param-object v0)
            (load-param-object v1)
            (load-param-object v2)
            (load-param-object v3)
            (load-param-object v4)
            (load-param v5)
      )") + test.instructions + R"(
            (return-void)
          )
        )
      )"));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.isNumber:(Ljava/lang/Object;)Z"
      ((load-param-object v0)
       (instance-of v0 "Ljava/lang/Number;")
       (move-result-pseudo v1)
       (return v1)))
  )"));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.isEnum:(Ljava/lang/Object;)Z"
      ((load-param-object v0)
       (instance-of v0 "Ljava/lang/Enum;")
       (move-result-pseudo v1)
       (return v1)))
  )"));
  for (const auto& [name, type] :
       std::vector<std::pair<std::string, std::string>>{
           {"Integer", "Ljava/lang/Integer;"},
           {"Comparable", "Ljava/lang/Comparable;"},
           {"User", "LUser;"},
           {"IntegerArray", "[Ljava/lang/Integer;"},
           {"ObjectArray", "[Ljava/lang/Object;"}}) {
    uc.add_method(assembler::method_from_string(
        "(method (public static) \"LUser;.is" + name +
        ":(Ljava/lang/Object;)Z\" ((load-param-object v0) (instance-of v0 \"" +
        type + "\") (move-result-pseudo v1) (return v1)))"));
  }
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.same:(Ljava/lang/Object;Ljava/lang/Object;)Z"
      ((load-param-object v0)
       (load-param-object v1)
       (if-eq v0 v1 :equal)
       (const v2 0)
       (return v2)
       (:equal)
       (const v2 1)
       (return v2)))
  )"));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.lock:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (monitor-enter v0)
       (monitor-exit v0)
       (return-void)))
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  config.candidate_enums.insert(baz_type);
  auto graph = method_override_graph::build_graph(scope);
  optimize_enums::calculate_param_summaries(scope, *graph,
                                            &config.param_summary_map);
  optimize_enums::reject_unsafe_enums(
      scope, &config, [](const DexType*, optimize_enums::UnsafeType) {});
  EXPECT_EQ(config.candidate_enums.count(bar_type), test.bar_safe ? 1u : 0u);
  EXPECT_EQ(config.candidate_enums.count(baz_type), test.baz_safe ? 1u : 0u);

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles files(Json::nullValue);
  files.parse_global_config();
  manager.run_passes(stores, files);
  EXPECT_EQ(type_class(bar_type)->get_super_class(),
            test.bar_safe || test.bar_boxed_beside_enum_baz
                ? type::java_lang_Object()
                : type::java_lang_Enum());
}

INSTANTIATE_TEST_SUITE_P(
    ObjectObservations,
    OptimizeEnumsObservationTest,
    Values(
        EnumObservationCase{
            "ObjectParameterInstanceOfNumber",
            R"((invoke-static (v0) "LUser;.isNumber:(Ljava/lang/Object;)Z"))",
            false, true},
        EnumObservationCase{
            "ObjectParameterInstanceOfEnum",
            R"((invoke-static (v0) "LUser;.isEnum:(Ljava/lang/Object;)Z"))",
            false, true},
        EnumObservationCase{
            "ObjectParameterIdentity",
            R"((invoke-static (v0 v3) "LUser;.same:(Ljava/lang/Object;Ljava/lang/Object;)Z"))",
            false, true},
        EnumObservationCase{
            "ObjectParameterMonitor",
            R"((invoke-static (v0) "LUser;.lock:(Ljava/lang/Object;)V"))",
            false, true},
        EnumObservationCase{"InstanceOfNumber",
                            R"((instance-of v0 "Ljava/lang/Number;")
                               (move-result-pseudo v6))",
                            false, true},
        EnumObservationCase{"InstanceOfEnum",
                            R"((instance-of v0 "Ljava/lang/Enum;")
                               (move-result-pseudo v6))",
                            false, true},
        EnumObservationCase{"EqualInteger", "(if-eq v0 v3 :done) (:done)",
                            false, true},
        EnumObservationCase{"EqualInterface",
                            R"((sget-object "LUser;.marker:LMarker;")
                               (move-result-pseudo-object v6)
                               (if-eq v0 v6 :done)
                               (:done))",
                            false, true},
        EnumObservationCase{"NotEqualObject", "(if-ne v4 v0 :done) (:done)",
                            false, true},
        EnumObservationCase{.name = "EqualDifferentEnums",
                            .instructions = "(if-eq v0 v2 :done) (:done)",
                            .bar_safe = false,
                            .baz_safe = false,
                            .bar_boxed_beside_enum_baz = true},
        EnumObservationCase{
            "EqualsInteger",
            R"((invoke-virtual (v0 v3) "LBar;.equals:(Ljava/lang/Object;)Z")
               (move-result v6))",
            false, true},
        EnumObservationCase{
            .name = "EqualsDifferentEnums",
            .instructions =
                R"((invoke-virtual (v0 v2) "LBar;.equals:(Ljava/lang/Object;)Z")
               (move-result v6))",
            .bar_safe = false,
            .baz_safe = false,
            .bar_boxed_beside_enum_baz = true},
        EnumObservationCase{.name = "EqualJoinedEnums",
                            .instructions = R"((if-eqz v5 :baz)
                               (move-object v6 v0)
                               (goto :compare)
                               (:baz)
                               (move-object v6 v2)
                               (:compare)
                               (if-ne v6 v1 :done)
                               (:done))",
                            .bar_safe = false,
                            .baz_safe = false,
                            .bar_boxed_beside_enum_baz = true},
        EnumObservationCase{"EqualUnloaded",
                            R"((sget-object "LUser;.unknown:LUnknownType;")
                               (move-result-pseudo-object v6)
                               (if-eq v0 v6 :done)
                               (:done))",
                            false, true},
        EnumObservationCase{"Monitor", "(monitor-enter v0) (monitor-exit v0)",
                            false, true},
        EnumObservationCase{
            "ObjectParameterInstanceOfInteger",
            R"((invoke-static (v0) "LUser;.isInteger:(Ljava/lang/Object;)Z"))",
            false, true},
        EnumObservationCase{"InstanceOfInteger",
                            R"((instance-of v0 "Ljava/lang/Integer;")
                               (move-result-pseudo v6))",
                            false, true},
        EnumObservationCase{"InstanceOfBar",
                            R"((instance-of v4 "LBar;")
                               (move-result-pseudo v6))",
                            false, true},
        EnumObservationCase{"ObjectParameterArrayInstanceOfIntegerArray",
                            R"((const v6 1)
                               (new-array v6 "[LBar;")
                               (move-result-pseudo-object v7)
                               (invoke-static (v7) "LUser;.isIntegerArray:(Ljava/lang/Object;)Z"))",
                            false, true},
        EnumObservationCase{"NestedArrayInstanceOfNestedNumberArray",
                            R"((const v6 1)
                               (new-array v6 "[[LBar;")
                               (move-result-pseudo-object v7)
                               (instance-of v7 "[[Ljava/lang/Number;")
                               (move-result-pseudo v6))",
                            false, true},
        EnumObservationCase{
            "GuavaEqual",
            R"((invoke-static (v0 v2) "Lcom/google/common/base/Objects;.equal:(Ljava/lang/Object;Ljava/lang/Object;)Z"))",
            false, false},
        EnumObservationCase{"EqualSameEnum", "(if-eq v0 v1 :done) (:done)",
                            true, true},
        EnumObservationCase{
            "EqualsSameEnum",
            R"((invoke-virtual (v0 v1) "LBar;.equals:(Ljava/lang/Object;)Z")
               (move-result v6))",
            true, true},
        EnumObservationCase{"EqualsString",
                            R"((const-string "RED")
               (move-result-pseudo-object v6)
               (invoke-virtual (v0 v6) "LBar;.equals:(Ljava/lang/Object;)Z")
               (move-result v6))",
                            true, true},
        EnumObservationCase{
            "ObjectParameterInstanceOfComparable",
            R"((invoke-static (v0) "LUser;.isComparable:(Ljava/lang/Object;)Z"))",
            true, true},
        EnumObservationCase{
            "ObjectParameterInstanceOfAppClass",
            R"((invoke-static (v0) "LUser;.isUser:(Ljava/lang/Object;)Z"))",
            true, true},
        EnumObservationCase{"InstanceOfComparable",
                            R"((instance-of v0 "Ljava/lang/Comparable;")
                               (move-result-pseudo v6))",
                            true, true},
        EnumObservationCase{"InstanceOfString",
                            R"((instance-of v0 "Ljava/lang/String;")
                               (move-result-pseudo v6))",
                            true, true},
        EnumObservationCase{"ObjectParameterArrayInstanceOfObjectArray",
                            R"((const v6 1)
                               (new-array v6 "[LBar;")
                               (move-result-pseudo-object v7)
                               (invoke-static (v7) "LUser;.isObjectArray:(Ljava/lang/Object;)Z"))",
                            true, true},
        EnumObservationCase{"EqualString",
                            R"((const-string "RED")
                               (move-result-pseudo-object v6)
                               (if-eq v0 v6 :done)
                               (:done))",
                            true, true},
        EnumObservationCase{"EnumArrayEqualObject",
                            R"((const v7 1)
                               (new-array v7 "[LBar;")
                               (move-result-pseudo-object v6)
                               (if-eq v6 v4 :done)
                               (:done))",
                            true, true},
        EnumObservationCase{"EqualObjectArray",
                            R"((const v7 1)
                               (new-array v7 "[Ljava/lang/Object;")
                               (move-result-pseudo-object v6)
                               (if-eq v0 v6 :done)
                               (:done))",
                            true, true},
        EnumObservationCase{"EqualEnumKeptForAnotherReason",
                            R"((instance-of v2 "Ljava/lang/Number;")
                               (move-result-pseudo v6)
                               (if-eq v0 v2 :done)
                               (:done))",
                            true, false},
        EnumObservationCase{"MergedSameEnumComparisons",
                            R"((if-eqz v5 :baz)
                               (move-object v6 v0)
                               (move-object v7 v1)
                               (goto :compare)
                               (:baz)
                               (move-object v6 v2)
                               (move-object v7 v2)
                               (:compare)
                               (if-ne v6 v7 :done)
                               (:done))",
                            true, true},
        EnumObservationCase{"MergedComparisonAfterMoves",
                            R"((if-eqz v5 :baz)
                               (move-object v6 v0)
                               (move-object v7 v1)
                               (goto :compare)
                               (:baz)
                               (move-object v6 v2)
                               (move-object v7 v2)
                               (:compare)
                               (move-object v8 v6)
                               (move-object v9 v7)
                               (if-ne v8 v9 :done)
                               (:done))",
                            true, true},
        EnumObservationCase{"NotEqualSameEnum", "(if-ne v0 v1 :done) (:done)",
                            true, true},
        EnumObservationCase{"EqualNull",
                            "(const v6 0) (if-eq v0 v6 :done) (:done)", true,
                            true},
        EnumObservationCase{"NullCheck", "(if-nez v0 :done) (:done)", true,
                            true}),
    [](const TestParamInfo<EnumObservationCase>& info) {
      return info.param.name;
    });

} // namespace

// `const-method-handle` and `const-method-type` cannot reach
// OptimizeEnumsPass, but the analysis takes each of their results to be an
// object, never null, even where a register held a candidate before.
TEST_F(OptimizeEnumsTest, methodHandleConstantsHaveObjectTypes) {
  auto code = assembler::ircode_from_string("((return-void))");
  code->build_cfg();
  optimize_enums::Config config(100);
  optimize_enums::EnumFixpointIterator analysis(code->cfg(), config);
  auto check = [&](const IRInstruction& insn) {
    optimize_enums::EnumTypeEnvironment env;
    env.set(RESULT_REGISTER,
            optimize_enums::EnumTypes(DexType::make_type("LBar;")));
    analysis.analyze_instruction(&insn, &env);
    EXPECT_EQ(env.get(RESULT_REGISTER),
              optimize_enums::EnumTypes(type::java_lang_Object()))
        << show(&insn);
  };
  IRInstruction handle(OPCODE_CONST_METHOD_HANDLE);
  check(handle);
  IRInstruction method_type(OPCODE_CONST_METHOD_TYPE);
  check(method_type);
}

// Java: `Bar.Y == handle.invoke()`, where the handle may return any object,
// like an unrelated Integer, so the comparison keeps Bar.
TEST_F(OptimizeEnumsTest, comparisonWithMethodHandleResultKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.same:(Ljava/lang/invoke/MethodHandle;)Z"
      (
        (load-param-object v0)
        (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invoke:()Ljava/lang/Object;" "()Ljava/lang/Object;")
        (move-result-object v1)
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v2)
        (if-eq v1 v2 :same)
        (const v3 0)
        (return v3)
        (:same)
        (const v3 1)
        (return v3)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageComparedByIdentity});
  EXPECT_EQ(config.candidate_enums.count(bar_type), 0u);
}

// The method entry is a path into the entry block even when a back edge
// enters it too: there, `v1` is the `Object` parameter, compared with Bar.
TEST_F(OptimizeEnumsTest, comparisonInEntryBlockWithBackEdgeKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.loop:(LBar;Ljava/lang/Object;)V"
      (
        (:top)
        (load-param-object v0)
        (load-param-object v1)
        (if-eq v0 v1 :out)
        (move-object v1 v0)
        (goto :top)
        (:out)
        (return-void)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  auto* bar_type = DexType::get_type("LBar;");
  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageComparedByIdentity});
  EXPECT_EQ(config.candidate_enums.count(bar_type), 0u);
}

TEST_F(OptimizeEnumsTest, objectParameterObservationsAreUnsafe) {
  struct ObservationCase {
    std::string instructions;
    bool second_param_safe;
  };
  const std::vector<ObservationCase> observations = {
      {R"((instance-of v0 "Ljava/lang/Number;") (move-result-pseudo v2))",
       true},
      {R"((instance-of v0 "Ljava/lang/Enum;") (move-result-pseudo v2))", true},
      {"(if-eq v0 v1 :done) (:done)", false},
      {"(if-ne v1 v0 :done) (:done)", false},
      {"(monitor-enter v0) (monitor-exit v0)", true},
      {R"((if-eqz v2 :other)
          (move-object v3 v0)
          (goto :observe)
          (:other)
          (move-object v3 v1)
          (:observe)
          (instance-of v3 "Ljava/lang/Number;")
          (move-result-pseudo v4))",
       false}};
  for (size_t i = 0; i < observations.size(); ++i) {
    const auto& [instructions, second_param_safe] = observations[i];
    SCOPED_TRACE(instructions);
    auto summary = get_summary(
        "(method (public static) \"LFoo;.observe" + std::to_string(i) +
        ":(Ljava/lang/Object;Ljava/lang/Object;Z)Ljava/lang/Object;\" "
        "((load-param-object v0) (load-param-object v1) (load-param v2) " +
        instructions + " (return-object v0)))");
    EXPECT_FALSE(summary.safe_params.contains(0));
    EXPECT_EQ(summary.returned_param, std::nullopt);
    EXPECT_EQ(summary.safe_params.contains(1), second_param_safe);
  }
}

TEST_F(OptimizeEnumsTest, objectParameterNullChecksRemainSafe) {
  auto summary = get_summary(R"(
    (method (public static) "LFoo;.nullCheck:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (move-object v1 v0)
        (if-eqz v1 :done)
        (const v2 0)
        (if-ne v1 v2 :done)
        (:done)
        (return-object v0)
      )
    )
  )");
  EXPECT_TRUE(summary.safe_params.contains(0));
  EXPECT_EQ(summary.returned_param, 0);
}

TEST_F(OptimizeEnumsTest, nullableParameterObservationsAreUnsafe) {
  const std::vector<std::string> observations = {
      "(if-eq v3 v1 :done) (:done)", "(monitor-enter v3) (monitor-exit v3)"};
  for (size_t i = 0; i < observations.size(); ++i) {
    auto summary = get_summary(
        "(method (public static) \"LFoo;.nullable" + std::to_string(i) +
        ":(Ljava/lang/Object;Ljava/lang/Object;Z)Ljava/lang/Object;\" "
        "((load-param-object v0) (load-param-object v1) (load-param v2) "
        "(if-eqz v2 :null) (move-object v3 v0) (goto :observe) "
        "(:null) (const v3 0) (:observe) " +
        observations[i] + " (return-object v0)))");
    EXPECT_FALSE(summary.safe_params.contains(0));
    EXPECT_EQ(summary.safe_params.contains(1), i != 0);
    EXPECT_EQ(summary.returned_param, std::nullopt);
  }
}

TEST_F(OptimizeEnumsTest, joinedNullChecksRemainSafe) {
  auto summary = get_summary(R"(
    (method (public static) "LFoo;.joinedNull:(Ljava/lang/Object;Z)Ljava/lang/Object;"
      ((load-param-object v0)
       (load-param v1)
       (if-eqz v1 :other)
       (const v2 0)
       (goto :compare)
       (:other)
       (const v2 0)
       (:compare)
       (if-eq v0 v2 :done)
       (:done)
       (return-object v0)))
  )");
  EXPECT_TRUE(summary.safe_params.contains(0));
  EXPECT_EQ(summary.returned_param, 0);
}

TEST_F(OptimizeEnumsTest, instanceParameterObservationUsesArgumentIndex) {
  auto summary = get_summary(R"(
    (method (public) "LFoo;.observeInstance:(Ljava/lang/Object;)Ljava/lang/Object;"
      ((load-param-object v4)
       (load-param-object v0)
       (move-object v1 v0)
       (instance-of v1 "Ljava/lang/Number;")
       (move-result-pseudo v2)
       (return-object v0)))
  )");
  EXPECT_TRUE(summary.safe_params.empty());
  EXPECT_EQ(summary.returned_param, std::nullopt);
}

// Runs OptimizeEnumsPass, configured by `options`, on `store` and returns the
// metrics it reports. If `inspect` is set, it runs right after
// OptimizeEnumsPass, as a pass of its own, while every CFG is still built.
UnorderedMap<std::string, int64_t> run_optimize_enums(
    DexStore store,
    const Json::Value& options = Json::objectValue,
    std::function<void()> inspect = nullptr) {
  DexStoresVector stores({std::move(store)});
  optimize_enums::OptimizeEnumsPass pass;
  std::vector<Pass*> passes{&pass};
  std::optional<CallbackPass> inspect_pass;
  if (inspect) {
    passes.push_back(&inspect_pass.emplace(std::move(inspect)));
  }
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"] = options;
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  PassManager manager(passes, conf, RedexOptions{});
  manager.run_passes(stores, conf);
  for (const auto& info : manager.get_pass_info()) {
    if (info.pass == &pass) {
      return info.metrics;
    }
  }
  ADD_FAILURE() << "OptimizeEnumsPass did not run";
  return {};
}

// Without `box_enums_with_interfaces`, an enum that implements an interface
// stays an enum for that reason alone.
TEST_F(OptimizeEnumsTest, enumWithInterfaceStaysEnumWhenOptionIsOff) {
  auto store = create_enum_store();
  ClassCreator ic(DexType::make_type("LMarker;"));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* marker = ic.create();
  store.add_classes({marker});
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->set_interfaces(DexTypeList::make_type_list({marker->get_type()}));

  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_interfaces", false));

  EXPECT_TRUE(is_enum(bar));
  EXPECT_EQ(metrics["reason.HasInterfaces"], 1);
}

// Models the build SDK: `Bar` implements the external interface `Channel`,
// which does not extend the external `AutoCloseable`. A newer device could add
// that parent, as API 36 made `ExecutorService` extend `AutoCloseable`. Also
// adds `String` and a method `User.test` to `store`. At `use`, `v1` holds
// `Bar.Y` or a string, and `use` must leave a boolean in `v3`, which
// `User.test` returns. When `use` tests `v1` against `AutoCloseable`,
// `User.test` is:
//
//   static boolean test(boolean b) {
//     Object o = Bar.Y;
//     if (b) o = "s";
//     return o instanceof AutoCloseable;
//   }
//
// A `use` may also set `v3` without testing `v1`.
void add_external_interface_user(DexStore& store, const std::string& use) {
  auto* channel = DexType::make_type("Llib/Channel;");
  auto* auto_closeable = DexType::make_type("Ljava/lang/AutoCloseable;");
  for (auto* intf : {channel, auto_closeable}) {
    ClassCreator creator(intf);
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_external();
    creator.create();
  }
  type_class(DexType::get_type("LBar;"))
      ->set_interfaces(DexTypeList::make_type_list({channel}));
  ClassCreator sc(type::java_lang_String());
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC | ACC_FINAL);
  store.add_classes({sc.create()});
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.test:(Z)Z"
      ((load-param v0)
       (sget-object "LBar;.Y:LBar;")
       (move-result-pseudo-object v1)
       (if-eqz v0 :use)
       (const-string "s")
       (move-result-pseudo-object v1)
       (:use)
  )" + use + R"(
       (return v3)))
  )"));
  store.add_classes({uc.create()});
}

// Control: without a type test on `Bar.Y`, OptimizeEnums still boxes `Bar`.
TEST_F(OptimizeEnumsTest,
       enumImplementingAnExternalInterfaceIsBoxedWithoutATypeTest) {
  auto store = create_enum_store();
  add_external_interface_user(store, "(const v3 0)");
  auto* bar = type_class(DexType::get_type("LBar;"));

  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_interfaces", true));

  EXPECT_FALSE(is_enum(bar));
  EXPECT_EQ(metrics["reason.UsageUsedInInstanceOf"], 0);
}

// On a device where `Channel` extends `AutoCloseable`, the `instanceof` holds
// for `Bar.Y` but not for its boxed `Integer`, so `Bar` must stay an enum.
TEST_F(OptimizeEnumsTest,
       instanceOfATypeThatAnExternalInterfaceMayGainKeepsTheEnum) {
  auto store = create_enum_store();
  add_external_interface_user(store, R"(
       (instance-of v1 "Ljava/lang/AutoCloseable;")
       (move-result-pseudo v3))");
  auto* bar = type_class(DexType::get_type("LBar;"));

  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_interfaces", true));

  EXPECT_TRUE(is_enum(bar));
  EXPECT_EQ(metrics["reason.UsageUsedInInstanceOf"], 1);
}

// The opcodes of the method of `LOuter;` whose name starts with `prefix`.
std::vector<IROpcode> outer_method_opcodes(const std::string& prefix) {
  for (auto* m : type_class(DexType::get_type("LOuter;"))->get_all_methods()) {
    auto* code = m->get_code();
    if (code == nullptr || !m->str().starts_with(prefix)) {
      continue;
    }
    std::vector<IROpcode> opcodes;
    for (const auto& mie : InstructionIterable(*code)) {
      opcodes.push_back(mie.insn->opcode());
    }
    return opcodes;
  }
  return {};
}

void build_outer(DexStore& store,
                 const std::string& field,
                 const std::string& ctor,
                 const std::string& clinit,
                 const std::string& read) {
  ClassCreator cc(DexType::make_type("LOuter;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(
      DexField::make_field(field)->make_concrete(ACC_PUBLIC | ACC_FINAL));
  cc.add_field(DexField::make_field("LOuter;.$VALUES:[LOuter;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_field(
      DexField::make_field("LOuter;.A:LOuter;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  for (const auto& method : {ctor, clinit, read}) {
    cc.add_method(assembler::method_from_string(method));
  }
  auto* outer = cc.create();
  for (auto* m : outer->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({outer});
}

// `Outer` with a second constructor that calls the simple one on a fresh
// instance instead of its own `this`, as only hand-written bytecode does:
//
//   private Outer(String name, int ordinal, int k) {
//     Outer fresh = <new Outer>;
//     fresh.<init>(name, k);
//     throw null;
//   }
DexClass* build_outer_with_fresh_instance_ctor(DexStore& store) {
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2) "LOuter;.<init>:(Ljava/lang/String;I)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()I"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget v0 "LOuter;.i:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  auto* outer = type_class(DexType::get_type("LOuter;"));
  auto* fresh = assembler::method_from_string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;II)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (new-instance "LOuter;")
       (move-result-pseudo-object v4)
       (invoke-direct (v4 v1 v3) "LOuter;.<init>:(Ljava/lang/String;I)V")
       (const v5 0)
       (throw v5)))
  )");
  outer->add_method(fresh);
  fresh->get_code()->build_cfg();
  return outer;
}

// The call on the fresh instance is not the constructor's delegation: it does
// not initialize the instance under construction, and its ordinal argument,
// `k`, is not the constructor's ordinal.
TEST_F(OptimizeEnumsTest, ctorCallOnFreshInstanceIsNoDelegation) {
  auto store = create_enum_store();
  const auto* outer = build_outer_with_fresh_instance_ctor(store);
  EXPECT_EQ(optimize_enums::analyze_enum_ctors(outer).result,
            optimize_enums::CtorAnalysisResult::NonUniqueDelegate);
}

TEST_F(OptimizeEnumsTest, ctorCallOnFreshInstanceKeepsEnum) {
  auto store = create_enum_store();
  const auto* outer = build_outer_with_fresh_instance_ctor(store);
  run_optimize_enums(std::move(store));
  EXPECT_EQ(outer->get_super_class(), type::java_lang_Enum());
}

// `<clinit>` reads a field of a constant before it assigns the constant, as in
// this Java-like view of hand-written or transformed code:
//
//   enum Outer {
//     A(5);
//     final int i;
//     Outer(int i) { this.i = i; }
//     static {
//       Outer a = new Outer("A", 0, 5);
//       use(a.i);
//       A = a;
//     }
//   }
//
// Once boxed, every use of the allocation reads the boxed constant, so no
// instance of `Outer` remains.
TEST_F(OptimizeEnumsTest, constantUsedBeforeItsAssignmentIsBoxed) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;II)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v3 v0 "LOuter;.i:I")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (const v6 5)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v6) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (iget v3 "LOuter;.i:I")
       (move-result-pseudo v7)
       (invoke-static (v7) "LOuter;.use:(I)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.use:(I)V"
      ((load-param v0)
       (return-void)))
  )");
  run_optimize_enums(std::move(store));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_method_opcodes("<clinit>"),
              ::testing::Not(::testing::Contains(OPCODE_NEW_INSTANCE)));
}

// `<clinit>` keeps a copy of a constant's allocation in a second register and
// stores it in another static field, as a pass that reuses the register instead
// of reading `A` again may leave this Java code:
//
//   enum Outer {
//     A(5);
//     static final Outer ALIAS = A;
//     final int i;
//     Outer(int i) { this.i = i; }
//   }
//
// Once boxed, the copy holds the boxed constant too, so no instance of `Outer`
// remains.
TEST_F(OptimizeEnumsTest, constantCopiedToAnotherFieldIsBoxed) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;II)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v3 v0 "LOuter;.i:I")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (const v6 5)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v6) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (move-object v7 v3)
       (sput-object v3 "LOuter;.A:LOuter;")
       (sput-object v7 "LOuter;.ALIAS:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.alias:()LOuter;"
      ((sget-object "LOuter;.ALIAS:LOuter;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )");
  type_class(DexType::get_type("LOuter;"))
      ->add_field(DexField::make_field("LOuter;.ALIAS:LOuter;")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
  run_optimize_enums(std::move(store));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_method_opcodes("<clinit>"),
              ::testing::Not(::testing::Contains(OPCODE_NEW_INSTANCE)));
}

/* Add to `store` the interface

  interface Shape {
    int LIMIT = 4;
    long BIG = 1L << 40;
    Object OBJ = new Object();
    int sides();
    default String label() { return "shape"; }
  }

and make Bar implement it. */
DexType* add_shape_interface(DexStore* store) {
  auto* shape_type = DexType::make_type("LShape;");
  ClassCreator sc(shape_type);
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  for (const char* field :
       {"LShape;.LIMIT:I", "LShape;.BIG:J", "LShape;.OBJ:Ljava/lang/Object;"}) {
    auto* def = DexField::make_field(field)->make_concrete(
        ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
    sc.add_field(def);
  }
  auto* sides = DexMethod::make_method("LShape;.sides:()I")
                    ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                    std::unique_ptr<IRCode>(nullptr),
                                    /* is_virtual */ true);
  sc.add_method(sides);
  sc.add_method(assembler::method_from_string(R"(
    (method (public) "LShape;.label:()Ljava/lang/String;"
      (
        (load-param-object v0)
        (const-string "shape")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )"));
  store->add_classes({sc.create()});
  type_class(DexType::get_type("LBar;"))
      ->set_interfaces(DexTypeList::make_type_list({shape_type}));
  return shape_type;
}

// Shape[] shapes = {Bar.Y}; where Bar implements the interface Shape. The array
// holds Y as a Shape, so a call such as shapes[0].sides() would reach the
// boxed Integer.
TEST_F(OptimizeEnumsTest, filledNewArrayInterfaceEscapeRejectsEnum) {
  auto store = create_enum_store();
  add_shape_interface(&store);
  auto* bar_type = DexType::get_type("LBar;");

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.shapes:()[LShape;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (filled-new-array (v0) "[LShape;")
        (move-result-object v1)
        (return-object v1)
      )
    )
  )"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) {
    if (!code.cfg_built()) {
      code.build_cfg();
    }
  });

  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);
  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            std::set<optimize_enums::UnsafeType>{
                optimize_enums::UnsafeType::kUsageCastFilledNewArray});
  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u);
}

// Bar implements the interface Shape. Each case is a way code could use Y or
// the members Bar inherits from Shape; none can be rewritten once Bar is boxed,
// so Bar must stay an enum.
struct InterfaceUseCase {
  const char* name;
  const char* proto;
  const char* body;
  optimize_enums::UnsafeType reason;
};

class OptimizeEnumsInterfaceUseTest
    : public OptimizeEnumsTest,
      public WithParamInterface<InterfaceUseCase> {};

TEST_P(OptimizeEnumsInterfaceUseTest, keepsEnum) {
  auto store = create_enum_store();
  add_shape_interface(&store);
  auto* bar_type = DexType::get_type("LBar;");

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(
      std::string("(method (public static) \"LUser;.f:") + GetParam().proto +
      "\" (" + GetParam().body + "))"));
  store.add_classes({uc.create()});
  DexStoresVector stores({std::move(store)});
  auto scope = build_class_scope(stores);
  walk::code(scope, [](DexMethod*, IRCode& code) {
    if (!code.cfg_built()) {
      code.build_cfg();
    }
  });

  optimize_enums::Config config(100);
  config.candidate_enums.insert(bar_type);

  EXPECT_EQ(rejection_reasons(scope, &config, bar_type),
            std::set<optimize_enums::UnsafeType>{GetParam().reason});
  EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u);
}

#define BAR_Y_TO_V0 \
  "(sget-object \"LBar;.Y:LBar;\") (move-result-pseudo-object v0) "

INSTANTIATE_TEST_SUITE_P(
    InterfaceUses,
    OptimizeEnumsInterfaceUseTest,
    Values(
        InterfaceUseCase{"returned_as_interface", "()LShape;",
                         BAR_Y_TO_V0 "(return-object v0)",
                         optimize_enums::UnsafeType::kUsageCastWhenReturn},
        InterfaceUseCase{"stored_in_instance_field", "(LUser;)V",
                         "(load-param-object v1) " BAR_Y_TO_V0
                         "(iput-object v0 v1 \"LUser;.s:LShape;\") "
                         "(return-void)",
                         optimize_enums::UnsafeType::kUsageCastISPutObject},
        InterfaceUseCase{"stored_in_static_field", "()V",
                         BAR_Y_TO_V0
                         "(sput-object v0 \"LUser;.S:LShape;\") (return-void)",
                         optimize_enums::UnsafeType::kUsageCastISPutObject},
        InterfaceUseCase{"cast_to_interface", "()V",
                         BAR_Y_TO_V0 "(check-cast v0 \"LShape;\") "
                                     "(move-result-pseudo-object v0) "
                                     "(return-void)",
                         optimize_enums::UnsafeType::kUsageCastCheckCast},
        InterfaceUseCase{"interface_call", "()I",
                         BAR_Y_TO_V0
                         "(invoke-interface (v0) \"LShape;.sides:()I\") "
                         "(move-result v0) (return v0)",
                         optimize_enums::UnsafeType::kUsageCastThisPointer},
        InterfaceUseCase{"passed_as_interface", "()V",
                         BAR_Y_TO_V0
                         "(invoke-static (v0) \"LUser;.take:(LShape;)V\") "
                         "(return-void)",
                         optimize_enums::UnsafeType::kUsageCastParameter},
        InterfaceUseCase{"stored_in_interface_array", "()V",
                         BAR_Y_TO_V0
                         "(const v1 1) (new-array v1 \"[LShape;\") "
                         "(move-result-pseudo-object v2) (const v3 0) "
                         "(aput-object v0 v2 v3) (return-void)",
                         optimize_enums::UnsafeType::kUsageCastAputObject},
        InterfaceUseCase{"tested_against_interface", "()Z",
                         BAR_Y_TO_V0 "(instance-of v0 \"LShape;\") "
                                     "(move-result-pseudo v1) (return v1)",
                         optimize_enums::UnsafeType::kUsageUsedInInstanceOf},
        InterfaceUseCase{
            "inherited_default_method", "()Ljava/lang/String;",
            BAR_Y_TO_V0
            "(invoke-virtual (v0) \"LBar;.label:()Ljava/lang/String;\") "
            "(move-result-object v0) (return-object v0)",
            optimize_enums::UnsafeType::kUsageUnsafeInvocationOnCandidateEnum},
        InterfaceUseCase{"inherited_int_constant", "()I",
                         "(sget \"LBar;.LIMIT:I\") (move-result-pseudo v0) "
                         "(return v0)",
                         optimize_enums::UnsafeType::kUsageInheritedFieldRef},
        InterfaceUseCase{"inherited_wide_constant", "()J",
                         "(sget-wide \"LBar;.BIG:J\") "
                         "(move-result-pseudo-wide v0) (return-wide v0)",
                         optimize_enums::UnsafeType::kUsageInheritedFieldRef},
        InterfaceUseCase{"inherited_object_constant", "()Ljava/lang/Object;",
                         "(sget-object \"LBar;.OBJ:Ljava/lang/Object;\") "
                         "(move-result-pseudo-object v0) (return-object v0)",
                         optimize_enums::UnsafeType::kUsageInheritedFieldRef}),
    [](const auto& info) { return info.param.name; });

#undef BAR_Y_TO_V0

// The static fields of `LOuter;` by type, which the pass may have renamed.
std::vector<std::string> outer_sfield_types() {
  std::vector<std::string> types;
  for (auto* field : type_class(DexType::get_type("LOuter;"))->get_sfields()) {
    types.push_back(show(field->get_type()));
  }
  return types;
}

// Adds `LHelper;` with a method `compute`, whose result the analysis of
// `<clinit>` cannot tell, returning `rtype`.
void add_helper(DexStore& store,
                const std::string& rtype,
                const std::string& body) {
  ClassCreator hc(DexType::make_type("LHelper;"));
  hc.set_super(type::java_lang_Object());
  hc.set_access(ACC_PUBLIC);
  hc.add_method(assembler::method_from_string(
      "(method (public static) \"LHelper;.compute:()" + rtype + "\" (" + body +
      "))"));
  auto* helper = hc.create();
  for (auto* m : helper->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({helper});
}

// A field of a wide primitive type is kept in an array of that type, written
// and read with the wide opcodes.
//
//   enum Outer {
//     A(Helper.compute());
//     final double d;
//     Outer(double d) { this.d = d; }
//     static double read() { return A.d; }
//   }
TEST_F(OptimizeEnumsTest, storedFieldOfWidePrimitiveType) {
  auto store = create_enum_store();
  add_helper(store, "D", "(const-wide v0 1) (return-wide v0)");
  build_outer(store, "LOuter;.d:D", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ID)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-wide v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-wide v3 v0 "LOuter;.d:D")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()D")
       (move-result-wide v6)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v6) "LOuter;.<init>:(Ljava/lang/String;ID)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()D"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-wide v0 "LOuter;.d:D")
       (move-result-pseudo-wide v0)
       (return-wide v0)))
  )");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(), ::testing::ElementsAre("[D"));
  EXPECT_THAT(outer_method_opcodes("<clinit>"),
              ::testing::Contains(OPCODE_APUT_WIDE));
  EXPECT_THAT(outer_method_opcodes("redex$OE$get_d"),
              ::testing::Contains(OPCODE_AGET_WIDE));
}

// The literal slots of the array stores in `<clinit>` of `LOuter;`.
std::vector<int64_t> stored_slots() {
  auto* outer = type_class(DexType::get_type("LOuter;"));
  cfg::ScopedCFG cfg(outer->get_clinit()->get_code());
  UnorderedMap<reg_t, int64_t> literals;
  std::vector<int64_t> slots;
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (mie.insn->opcode() == OPCODE_CONST) {
      literals[mie.insn->dest()] = mie.insn->get_literal();
    } else if (opcode::is_an_aput(mie.insn->opcode())) {
      auto it = literals.find(mie.insn->src(2));
      slots.push_back(it == literals.end() ? -1 : it->second);
    }
  }
  return slots;
}

// The stored values of `i` are indexed by the ordinal of the constant each
// constructor call constructs, here 1 for `B` and then 0 for `A`, not by any
// argument of the call or the order of the calls:
//
//   enum Outer {
//     B("B", 7, 1, Helper.compute()),  // constructed first
//     A("A", 7, 0, Helper.compute());
//     final int i;
//     Outer(String name, int unused, int ordinal, int i) {
//       super(name, ordinal);
//       this.i = i;
//     }
//     static int read() { return A.i; }
//   }
TEST_F(OptimizeEnumsTest, storedPrimitiveFieldSlotIsTheConstantsOrdinal) {
  auto store = create_enum_store();
  add_helper(store, "I", "(const v0 3) (return v0)");
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;III)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (load-param v4)
       (invoke-direct (v0 v1 v3) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v4 v0 "LOuter;.i:I")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()I")
       (move-result v6)
       (const v5 7)
       (const-string "B")
       (move-result-pseudo-object v8)
       (const v9 1)
       (new-instance "LOuter;")
       (move-result-pseudo-object v10)
       (invoke-direct (v10 v8 v5 v9 v6) "LOuter;.<init>:(Ljava/lang/String;III)V")
       (sput-object v10 "LOuter;.B:LOuter;")
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v5 v2 v6) "LOuter;.<init>:(Ljava/lang/String;III)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 2)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (aput-object v10 v4 v9)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()I"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget v0 "LOuter;.i:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  type_class(DexType::get_type("LOuter;"))
      ->add_field(
          DexField::make_field("LOuter;.B:LOuter;")
              ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  ASSERT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_EQ(stored_slots(), (std::vector<int64_t>{1, 0}));
}

constexpr const char* OUTER_CTOR_STORING_INT = R"(
  (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;II)V"
    ((load-param-object v0)
     (load-param-object v1)
     (load-param v2)
     (load-param v3)
     (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
     (iput v3 v0 "LOuter;.i:I")
     (return-void)))
)";

constexpr const char* OUTER_READ_INT = R"(
  (method (public static) "LOuter;.read:()I"
    ((sget-object "LOuter;.A:LOuter;")
     (move-result-pseudo-object v0)
     (iget v0 "LOuter;.i:I")
     (move-result-pseudo v0)
     (return v0)))
)";

// `<clinit>` of an `LOuter;` built by `build_outer_computing` that constructs
// `A` with the result of `LHelper;.compute()`, which it puts in `v0`.
constexpr const char* OUTER_CLINIT_COMPUTING = R"(
  (method (public static) "LOuter;.<clinit>:()V"
    ((invoke-static () "LHelper;.compute:()I")
     (move-result v0)
     (const-string "A")
     (move-result-pseudo-object v1)
     (const v2 0)
     (new-instance "LOuter;")
     (move-result-pseudo-object v3)
     (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
     (sput-object v3 "LOuter;.A:LOuter;")
     (const v4 1)
     (new-array v4 "[LOuter;")
     (move-result-pseudo-object v4)
     (aput-object v3 v4 v2)
     (sput-object v4 "LOuter;.$VALUES:[LOuter;")
     (return-void)))
)";

// Adds `LOuter;`, an enum like this Java code, with the `<clinit>` `clinit`:
//
//   enum Outer {
//     A(Helper.compute());
//     final int i;
//     Outer(int i) { this.i = i; }
//     static int read() { return A.i; }
//   }
void build_outer_computing(DexStore& store,
                           const std::string& clinit = OUTER_CLINIT_COMPUTING) {
  add_helper(store, "I", "(const v0 3) (return v0)");
  build_outer(store, "LOuter;.i:I", OUTER_CTOR_STORING_INT, clinit,
              OUTER_READ_INT);
}

// Without `box_enums_with_computed_fields`, an enum whose int field gets a
// value that the analysis of `<clinit>` cannot tell stays an enum.
TEST_F(OptimizeEnumsTest, enumWithComputedFieldStaysEnumWhenOptionIsOff) {
  auto store = create_enum_store();
  build_outer_computing(store);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", false));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

// The arrays are allocated before the first instruction `<clinit>` runs, which
// is the first instruction of the entry block and not the first one in block
// order: blocks are not iterated in the order they run.
TEST_F(OptimizeEnumsTest, storedFieldsAllocateArraysInTheEntryBlock) {
  auto store = create_enum_store();
  build_outer_computing(store);
  // Put a block that runs first in front of the one the constants are built
  // in. It is created last, so it is also the last in block order.
  auto* outer = type_class(DexType::get_type("LOuter;"));
  outer->add_field(DexField::make_field("LOuter;.n:I")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  auto& clinit_cfg = outer->get_clinit()->get_code()->cfg();
  auto* body = clinit_cfg.entry_block();
  auto* preamble = clinit_cfg.create_block();
  auto* zero = new IRInstruction(OPCODE_CONST);
  zero->set_dest(8)->set_literal(0);
  auto* write = new IRInstruction(OPCODE_SPUT);
  write->set_field(DexField::get_field("LOuter;.n:I"))->set_src(0, 8);
  preamble->push_back(zero);
  preamble->push_back(write);
  clinit_cfg.add_edge(preamble, body, cfg::EDGE_GOTO);
  clinit_cfg.set_entry_block(preamble);
  ASSERT_LT(body->id(), preamble->id());

  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(outer->get_super_class(), type::java_lang_Object());
  // The array holding the values of `i` exists before the write the entry
  // block runs first.
  auto* code = outer->get_clinit()->get_code();
  ASSERT_FALSE(code->cfg_built());
  std::vector<IROpcode> opcodes;
  for (const auto& mie : InstructionIterable(*code)) {
    opcodes.push_back(mie.insn->opcode());
  }
  auto new_array = std::find(opcodes.begin(), opcodes.end(), OPCODE_NEW_ARRAY);
  auto write_n = std::find(opcodes.begin(), opcodes.end(), OPCODE_SPUT);
  ASSERT_NE(new_array, opcodes.end());
  ASSERT_NE(write_n, opcodes.end());
  EXPECT_LT(new_array, write_n);
}

// `<clinit>` starts with a call inside a try region whose handler goes on to
// construct the constants. The arrays are allocated before the try region, so
// the handler cannot reach a store without them.
TEST_F(OptimizeEnumsTest, storedFieldArraysAreAllocatedBeforeTryRegions) {
  auto store = create_enum_store();
  ClassCreator mc(DexType::make_type("LMaker;"));
  mc.set_super(type::java_lang_Object());
  mc.set_access(ACC_PUBLIC);
  mc.add_method(assembler::method_from_string(R"(
    (method (public static) "LMaker;.prepare:()V"
      ((return-void)))
  )"));
  auto* maker = mc.create();
  for (auto* m : maker->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({maker});
  build_outer_computing(store, R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((.try_start t)
       (invoke-static () "LMaker;.prepare:()V")
       (.try_end t)
       (:construct)
       (invoke-static () "LHelper;.compute:()I")
       (move-result v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)
       (.catch (t))
       (goto :construct)))
  )");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  auto* outer = type_class(DexType::get_type("LOuter;"));
  EXPECT_EQ(outer->get_super_class(), type::java_lang_Object());
  auto* code = outer->get_clinit()->get_code();
  ASSERT_FALSE(code->cfg_built());
  bool allocated = false;
  bool allocated_before_try = false;
  for (const auto& mie : *code) {
    if (mie.type == MFLOW_OPCODE && mie.insn->opcode() == OPCODE_NEW_ARRAY &&
        mie.insn->get_type() == DexType::get_type("[I")) {
      allocated = true;
    }
    if (mie.type == MFLOW_TRY && mie.tentry->type == TRY_START) {
      allocated_before_try = allocated;
      break;
    }
  }
  EXPECT_TRUE(allocated_before_try);
}

// A second constructor call on the same allocation, on a path that throws,
// passes another ordinal, but it constructs the same constant, so it writes
// that constant's slot too. This is synthetic bytecode.
TEST_F(OptimizeEnumsTest, storedFieldAllocationConstructedTwiceUsesItsSlot) {
  auto store = create_enum_store();
  ClassCreator mc(DexType::make_type("LMaker;"));
  mc.set_super(type::java_lang_Object());
  mc.set_access(ACC_PUBLIC);
  mc.add_method(assembler::method_from_string(R"(
    (method (public static) "LMaker;.flag:()Z"
      ((const v0 0)
       (return v0)))
  )"));
  auto* maker = mc.create();
  for (auto* m : maker->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({maker});
  build_outer_computing(store, R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()I")
       (move-result v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-static () "LMaker;.flag:()Z")
       (move-result v6)
       (if-nez v6 :bad)
       (const v2 0)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)
       (:bad)
       (const v7 1)
       (invoke-direct (v3 v1 v7 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (const v9 0)
       (throw v9)))
  )");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  ASSERT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_EQ(stored_slots(), (std::vector<int64_t>{0, 0}));
}

// The array field gets a name that no field of `Outer` has, even when the
// class already declares one by that name and type.
TEST_F(OptimizeEnumsTest, storedFieldArrayAvoidsExistingFieldName) {
  auto store = create_enum_store();
  build_outer_computing(store);
  auto* outer = type_class(DexType::get_type("LOuter;"));
  auto* existing = DexField::make_field("LOuter;.redex$OE$i:[I")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  outer->add_field(existing);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(outer->get_super_class(), type::java_lang_Object());
  EXPECT_EQ(existing->get_access(), ACC_PUBLIC | ACC_STATIC);
  std::vector<std::string> names;
  for (auto* field : outer->get_sfields()) {
    names.push_back(field->str_copy());
  }
  EXPECT_THAT(names,
              ::testing::UnorderedElementsAre("redex$OE$i", "redex$OE$ir$0"));
}

// A constructor that sets a field twice has no single argument whose value the
// field holds, so the enum is kept:
//
//   enum Outer {
//     A(Helper.compute(), Helper.compute());
//     final int i;
//     Outer(int a, int b) { this.i = a; this.i = b; }
//   }
TEST_F(OptimizeEnumsTest, storedFieldSetTwiceKeepsEnum) {
  auto store = create_enum_store();
  add_helper(store, "I", "(const v0 3) (return v0)");
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;III)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (load-param v4)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v3 v0 "LOuter;.i:I")
       (iput v4 v0 "LOuter;.i:I")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()I")
       (move-result v0)
       (invoke-static () "LHelper;.compute:()I")
       (move-result v5)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0 v5) "LOuter;.<init>:(Ljava/lang/String;III)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              OUTER_READ_INT);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

// Adds the class `type`, a subclass of `super`, with the static int fields
// `fields` and the static initializer `clinit`.
void add_class_with_clinit(DexStore& store,
                           const std::string& type,
                           const DexType* super,
                           const std::vector<std::string>& fields,
                           const std::string& clinit) {
  ClassCreator cc(DexType::make_type(type));
  cc.set_super(const_cast<DexType*>(super));
  cc.set_access(ACC_PUBLIC);
  for (const auto& name : fields) {
    cc.add_field(DexField::make_field(type + "." + name + ":I")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  }
  cc.add_method(assembler::method_from_string(clinit));
  auto* cls = cc.create();
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({cls});
}

// `<clinit>` of an `LOuter;` built by `build_outer_computing` that constructs
// `A` with `H.value`.
constexpr const char* OUTER_CLINIT_READING_H = R"(
  (method (public static) "LOuter;.<clinit>:()V"
    ((sget "LH;.value:I")
     (move-result-pseudo v0)
     (const-string "A")
     (move-result-pseudo-object v1)
     (const v2 0)
     (new-instance "LOuter;")
     (move-result-pseudo-object v3)
     (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
     (sput-object v3 "LOuter;.A:LOuter;")
     (const v4 1)
     (new-array v4 "[LOuter;")
     (move-result-pseudo-object v4)
     (aput-object v3 v4 v2)
     (sput-object v4 "LOuter;.$VALUES:[LOuter;")
     (return-void)))
)";

// The static initializer of `type` that sets `value` to `Helper.compute()` and
// `snapshot` to `Outer.A.i`.
std::string clinit_reading_outer_a(const std::string& type) {
  return "(method (public static) \"" + type + ".<clinit>:()V\"" + R"(
    ((invoke-static () "LHelper;.compute:()I")
     (move-result v0)
     (sput v0 ")" +
         type + R"(.value:I")
     (sget-object "LOuter;.A:LOuter;")
     (move-result-pseudo-object v1)
     (iget v1 "LOuter;.i:I")
     (move-result-pseudo v2)
     (sput v2 ")" +
         type + R"(.snapshot:I")
     (return-void))))";
}

// `Outer`'s constructor argument reads `H.value`, and `H`'s static initializer
// reads `Outer.A.i`:
//
//   class H {
//     static int value = Helper.compute();
//     static int snapshot = Outer.A.i;
//   }
//   enum Outer { A(H.value); ... }
//
// Initializing `Outer` first runs `H`'s initializer before `A` is assigned,
// so `Outer.A.i` throws; initializing `H` first ends with `snapshot == A.i`.
// Once boxed, `A` is never null and the read would see `A`'s slot before it
// is written, so `snapshot` would end as 0, a state neither order produces.
// Exercises L22.
TEST_F(OptimizeEnumsTest, storedFieldReadByTriggeredInitializerKeepsEnum) {
  auto store = create_enum_store();
  build_outer_computing(store, OUTER_CLINIT_READING_H);
  add_class_with_clinit(store, "LH;", type::java_lang_Object(),
                        {"value", "snapshot"}, clinit_reading_outer_a("LH;"));
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

// Builds `Outer` and `H` as above, but the read of `Outer.A.i` is in the
// static initializer of `G`: `H`'s superclass, whose initializer runs before
// `H`'s own, or a class whose initializer `H`'s triggers in turn.
void build_outer_with_reader_g(DexStore& store, bool g_is_superclass) {
  build_outer_computing(store, OUTER_CLINIT_READING_H);
  add_class_with_clinit(store, "LG;", type::java_lang_Object(),
                        {"value", "snapshot"}, clinit_reading_outer_a("LG;"));
  add_class_with_clinit(store, "LH;",
                        g_is_superclass ? DexType::get_type("LG;")
                                        : type::java_lang_Object(),
                        {"value"},
                        g_is_superclass ? R"(
        (method (public static) "LH;.<clinit>:()V"
          ((const v0 8)
           (sput v0 "LH;.value:I")
           (return-void)))
      )"
                                        : R"(
        (method (public static) "LH;.<clinit>:()V"
          ((sget "LG;.value:I")
           (move-result-pseudo v0)
           (sput v0 "LH;.value:I")
           (return-void)))
      )");
}

TEST_F(OptimizeEnumsTest, storedFieldReadBySuperclassInitializerKeepsEnum) {
  auto store = create_enum_store();
  build_outer_with_reader_g(store, /* g_is_superclass */ true);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

TEST_F(OptimizeEnumsTest,
       storedFieldReadByTransitivelyTriggeredInitializerKeepsEnum) {
  auto store = create_enum_store();
  build_outer_with_reader_g(store, /* g_is_superclass */ false);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

// `H`'s initializer reads `Outer.A.i` as above, but `<clinit>` triggers it
// only after assigning `A`, whose slot is written by then:
//
//   enum Outer {
//     A(Helper.compute());
//     static int n = H.value;
//     ...
//   }
TEST_F(OptimizeEnumsTest, storedFieldReadByInitializerTriggeredLaterIsBoxed) {
  auto store = create_enum_store();
  build_outer_computing(store, R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()I")
       (move-result v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (sget "LH;.value:I")
       (move-result-pseudo v5)
       (sput v5 "LOuter;.n:I")
       (return-void)))
  )");
  type_class(DexType::get_type("LOuter;"))
      ->add_field(DexField::make_field("LOuter;.n:I")
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  add_class_with_clinit(store, "LH;", type::java_lang_Object(),
                        {"value", "snapshot"}, clinit_reading_outer_a("LH;"));
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
}

// `<clinit>` computes `A`'s value with a static method of `Outer` itself.
// Calling it would trigger `Outer`'s static initializer, which is already
// running, so it runs nothing:
//
//   enum Outer {
//     A(Outer.compute());
//     static int compute() { return 3; }
//     ...
//   }
TEST_F(OptimizeEnumsTest, storedFieldComputedByOwnStaticMethodIsBoxed) {
  auto store = create_enum_store();
  build_outer_computing(store, R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LOuter;.compute:()I")
       (move-result v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )");
  auto* outer = type_class(DexType::get_type("LOuter;"));
  auto* compute = assembler::method_from_string(R"(
    (method (public static) "LOuter;.compute:()I"
      ((const v0 3)
       (return v0)))
  )");
  outer->add_method(compute);
  compute->get_code()->build_cfg();
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  EXPECT_EQ(outer->get_super_class(), type::java_lang_Object());
}

// Without `box_enums_with_several_ctors`, an enum with a second simple
// constructor stays an enum for that reason alone.
TEST_F(OptimizeEnumsTest, enumWithSeveralCtorsStaysEnumWhenOptionIsOff) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  auto* second_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LBar;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )");
  second_ctor->get_code()->build_cfg();
  bar->add_method(second_ctor);
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_several_ctors", false));

  EXPECT_TRUE(is_enum(bar));
  EXPECT_EQ(metrics["reason.MultipleCtors"], 1);
}

// Two simple constructors set one stored field from different arguments, and
// each constant's slot gets the argument of the constructor that builds it, in
// this Java-like view of `<clinit>`:
//
//   enum Outer {
//     A, B;
//     final int i;
//     Outer(int i) { this.i = i; }
//     Outer(int unused, int i) { this.i = i; }
//     static {
//       int c = Helper.compute();
//       A = new Outer(c);     // A.i is c
//       B = new Outer(c, 9);  // B.i is 9
//     }
//   }
TEST_F(OptimizeEnumsTest, storedFieldOfSeveralSimpleConstructors) {
  auto store = create_enum_store();
  build_outer_computing(store, R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((invoke-static () "LHelper;.compute:()I")
       (move-result v0)
       (const v7 9)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const-string "B")
       (move-result-pseudo-object v8)
       (const v9 1)
       (new-instance "LOuter;")
       (move-result-pseudo-object v10)
       (invoke-direct (v10 v8 v9 v0 v7) "LOuter;.<init>:(Ljava/lang/String;III)V")
       (sput-object v10 "LOuter;.B:LOuter;")
       (const v4 2)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (aput-object v10 v4 v9)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )");
  auto* outer = type_class(DexType::get_type("LOuter;"));
  outer->add_field(
      DexField::make_field("LOuter;.B:LOuter;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  auto* second_ctor = assembler::method_from_string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;III)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (load-param v4)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v4 v0 "LOuter;.i:I")
       (return-void)))
  )");
  second_ctor->get_code()->build_cfg();
  outer->add_method(second_ctor);
  auto options = pass_option("box_enums_with_several_ctors", true);
  options["box_enums_with_computed_fields"] = true;
  run_optimize_enums(std::move(store), options);

  ASSERT_EQ(outer->get_super_class(), type::java_lang_Object());
  // The slot and the register each array store in `<clinit>` writes.
  cfg::ScopedCFG cfg(outer->get_clinit()->get_code());
  UnorderedMap<reg_t, int64_t> literals;
  std::vector<std::pair<int64_t, reg_t>> stores;
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (mie.insn->opcode() == OPCODE_CONST) {
      literals[mie.insn->dest()] = mie.insn->get_literal();
    } else if (opcode::is_an_aput(mie.insn->opcode())) {
      auto it = literals.find(mie.insn->src(2));
      stores.emplace_back(it == literals.end() ? -1 : it->second,
                          mie.insn->src(0));
    }
  }
  EXPECT_EQ(stores, (std::vector<std::pair<int64_t, reg_t>>{{0, 0}, {1, 7}}));
}

// Adds `LOuter;`, an enum like this Java code, whose constructor stores a
// constant of the enum `Bar` in a field of type `Object`:
//
//   enum Outer {
//     A(Bar.Y);
//     final Object o;
//     Outer(Bar b) { o = b; }
//   }
//
// `ctors` are the constructors of `Outer`; `<clinit>` creates `A` with
// `clinit_ctor`, passing the registers `clinit_args`. By default these are the
// new instance, the name "A", the ordinal 0 and `Bar.Y`; `v5` holds 7.
void add_outer_enum(DexStore& store,
                    const std::vector<std::string>& ctors,
                    const std::string& clinit_ctor,
                    const std::string& clinit_args = "v3 v1 v2 v0") {
  ClassCreator cc(DexType::make_type("LOuter;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LOuter;.o:Ljava/lang/Object;")
                   ->make_concrete(ACC_PUBLIC | ACC_FINAL));
  cc.add_field(DexField::make_field("LOuter;.$VALUES:[LOuter;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_field(
      DexField::make_field("LOuter;.A:LOuter;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  for (const auto& ctor : ctors) {
    cc.add_method(assembler::method_from_string(ctor));
  }
  cc.add_method(assembler::method_from_string(
      boost::replace_all_copy(boost::replace_all_copy(std::string(R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((sget-object "LBar;.Y:LBar;")
       (move-result-pseudo-object v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (const v5 7)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (ARGS) "CTOR")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )"),
                                                      "CTOR", clinit_ctor),
                              "ARGS", clinit_args)));
  auto* outer = cc.create();
  for (auto* m : outer->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({outer});
}

constexpr const char* OUTER_CTOR_STORING_PARAM = R"(
  (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;IPARAM)V"
    ((load-param-object v0)
     (load-param-object v1)
     (load-param v2)
     (load-param-object v3)
     (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
     (iput-object v3 v0 "LOuter;.o:Ljava/lang/Object;")
     (return-void)))
)";

std::string outer_ctor_storing(const std::string& param_type) {
  return boost::replace_all_copy(std::string(OUTER_CTOR_STORING_PARAM), "PARAM",
                                 param_type);
}

// The constructor upcasts `Bar` to `Object` when it stores its parameter, so
// `Bar` must stay an enum. `Outer` itself is still boxed.
TEST_F(OptimizeEnumsTest, enumUpcastByConstructorStoreStaysEnum) {
  auto store = create_enum_store();
  add_outer_enum(store, {outer_ctor_storing("LBar;")},
                 "LOuter;.<init>:(Ljava/lang/String;ILBar;)V");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
}

// Here `<clinit>` already upcasts `Bar` to the `Object` parameter, which keeps
// `Bar`. The constructor's store into its own field is no upcast, so `Outer`
// is boxed.
TEST_F(OptimizeEnumsTest, constructorStoringObjectParameterIsBoxed) {
  auto store = create_enum_store();
  add_outer_enum(store, {outer_ctor_storing("Ljava/lang/Object;")},
                 "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Object;)V");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
}

// Without `box_enums_with_object_fields`, an enum with an instance field of
// type `Object` stays an enum for that reason alone.
TEST_F(OptimizeEnumsTest, enumWithObjectFieldStaysEnumWhenOptionIsOff) {
  auto store = create_enum_store();
  add_outer_enum(store, {outer_ctor_storing("Ljava/lang/Object;")},
                 "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Object;)V");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", false));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 1);
}

// A constructor that takes its name and ordinal in other positions, which only
// hand-written bytecode contains, is boxed too: the transformer stores the
// argument that the constructor's code puts into the field, whatever its
// position. `<clinit>` passes `Bar.Y` as an `Object`, so `Bar` stays an enum:
//
//   enum Outer {
//     A(Bar.Y, 0, "A");
//     final Object o;
//     Outer(Object o, int ordinal, String name) {
//       super(name, ordinal);
//       this.o = o;
//     }
//   }
TEST_F(OptimizeEnumsTest, constructorWithNameAndOrdinalLastIsBoxed) {
  auto store = create_enum_store();
  add_outer_enum(store, {R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/Object;ILjava/lang/String;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v3 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-object v1 v0 "LOuter;.o:Ljava/lang/Object;")
       (return-void)))
  )"},
                 "LOuter;.<init>:(Ljava/lang/Object;ILjava/lang/String;)V",
                 "v3 v0 v2 v1");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
}

// A field whose type is another candidate enum is kept in an array of that
// enum, which becomes an `Integer[]` once both enums are boxed.
//
//   enum Outer {
//     A(Bar.Y);
//     final Bar b;
//     Outer(Bar b) { this.b = b; }
//     static Bar read() { return A.b; }
//   }
TEST_F(OptimizeEnumsTest, storedFieldOfCandidateEnumType) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.b:LBar;", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ILBar;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-object v3 v0 "LOuter;.b:LBar;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((sget-object "LBar;.Y:LBar;")
       (move-result-pseudo-object v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;ILBar;)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()LBar;"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LOuter;.b:LBar;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(),
              ::testing::ElementsAre("[Ljava/lang/Integer;"));
  // `<clinit>` allocates the array as an `Integer[]` too, so storing a boxed
  // `Bar` in it cannot throw `ArrayStoreException`.
  std::vector<std::string> allocated;
  auto* clinit = type_class(DexType::get_type("LOuter;"))->get_clinit();
  for (const auto& mie : InstructionIterable(*clinit->get_code())) {
    if (mie.insn->opcode() == OPCODE_NEW_ARRAY) {
      allocated.push_back(show(mie.insn->get_type()));
    }
  }
  EXPECT_THAT(allocated, ::testing::Contains("[Ljava/lang/Integer;"));
  EXPECT_THAT(allocated, ::testing::Not(::testing::Contains("[LBar;")));
}

// Builds `LOuter;` with a stored field of type `field_type`, which its
// constructor sets from a parameter of type `value_type`, and a `read` method
// that returns the field of `A`. `<clinit>` gets the value from a call, so the
// field has no constant value; a `value_type` of `Object` is instead a new
// `int[]`, which is not null and implements no interface of the test. With
// `value_type` a supertype of `field_type`, this is synthetic bytecode that
// javac and kotlinc do not emit, since they cast the value first; ART's
// verifier accepts it when the field's type is an interface, as it treats
// interface types like `Object`.
void build_outer_storing(DexStore& store,
                         const std::string& field_type,
                         const std::string& value_type) {
  const std::string make = value_type == "Ljava/lang/Object;"
                               ? R"((const v0 1)
       (new-array v0 "[I")
       (move-result-pseudo-object v0))"
                               : R"((invoke-static () "LMaker;.make:()@VALUE@")
       (move-result-object v0))";
  auto replace = [&](const char* text) {
    return boost::replace_all_copy(
        boost::replace_all_copy(
            boost::replace_all_copy(std::string(text), "@MAKE@", make),
            "@FIELD@", field_type),
        "@VALUE@", value_type);
  };
  ClassCreator mc(DexType::make_type("LMaker;"));
  mc.set_super(type::java_lang_Object());
  mc.set_access(ACC_PUBLIC);
  mc.add_method(assembler::method_from_string(replace(R"(
    (method (public static) "LMaker;.make:()@VALUE@"
      ((const v0 0)
       (return-object v0)))
  )")));
  auto* maker = mc.create();
  for (auto* m : maker->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  store.add_classes({maker});
  build_outer(store, replace("LOuter;.f:@FIELD@"), replace(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;I@VALUE@)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-object v3 v0 "LOuter;.f:@FIELD@")
       (return-void)))
  )"),
              replace(R"(
    (method (public static) "LOuter;.<clinit>:()V"
      (@MAKE@
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;I@VALUE@)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )"),
              replace(R"(
    (method (public static) "LOuter;.read:()@FIELD@"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LOuter;.f:@FIELD@")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )"));
}

void add_interface(DexStore& store, const char* name) {
  ClassCreator ic(DexType::make_type(name));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  store.add_classes({ic.create()});
}

// A value in a field of interface type need not implement the interface, so it
// is kept in an `Object[]`, where `aput-object` cannot throw
// `ArrayStoreException`, and read back without a cast.
TEST_F(OptimizeEnumsTest, storedFieldOfInterfaceTypeIsKeptAsObject) {
  auto store = create_enum_store();
  add_interface(store, "LIface;");
  build_outer_storing(store, "LIface;", "Ljava/lang/Object;");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(),
              ::testing::ElementsAre("[Ljava/lang/Object;"));
  auto getter = outer_method_opcodes("redex$OE$get_f");
  EXPECT_THAT(getter, ::testing::Contains(OPCODE_AGET_OBJECT));
  EXPECT_THAT(getter, ::testing::Not(::testing::Contains(OPCODE_CHECK_CAST)));
}

// The verifier checks the components of an array type strictly, so a field of
// type `Iface[]` holds only arrays whose components implement `Iface`, and
// its values keep their exact type.
TEST_F(OptimizeEnumsTest, storedFieldOfInterfaceArrayTypeKeepsItsType) {
  auto store = create_enum_store();
  add_interface(store, "LIface;");
  build_outer_storing(store, "[LIface;", "[LIface;");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(), ::testing::ElementsAre("[[LIface;"));
}

// A class in another package that is not public cannot be the component of an
// array that `Outer` allocates, though `Outer` may declare and write a field of
// that type, so the enum is kept.
TEST_F(OptimizeEnumsTest, storedFieldOfInaccessibleClassKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator hc(DexType::make_type("Lother/Hidden;"));
  hc.set_super(type::java_lang_Object());
  store.add_classes({hc.create()});
  build_outer_storing(store, "Lother/Hidden;", "Lother/Hidden;");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
}

// A class of the SDK that the minimum SDK lacks may be missing at runtime,
// where allocating an array of it fails, so the enum is kept. Here no minimum
// SDK is known, so no external class counts as available, and the pass reports
// the missing file.
TEST_F(OptimizeEnumsTest, storedFieldOfUnavailableExternalClassKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator nc(DexType::make_type("Landroid/os/NewThing;"));
  nc.set_super(type::java_lang_Object());
  nc.set_access(ACC_PUBLIC);
  nc.set_external();
  nc.create();
  build_outer_storing(store, "Landroid/os/NewThing;", "Landroid/os/NewThing;");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
  EXPECT_EQ(metrics["min_sdk_no_file"], 1);
}

// Without the definition of a class, no array type is known to hold the
// field's values, so the enum is kept.
TEST_F(OptimizeEnumsTest, storedFieldOfUnknownClassKeepsEnum) {
  auto store = create_enum_store();
  build_outer_storing(store, "LUnknown;", "LUnknown;");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
}

// DEX allows array types of at most 255 dimensions, so a field whose type
// already has 255 cannot keep its values in an array, and the enum is kept;
// one with 254 can.
TEST_F(OptimizeEnumsTest, storedFieldOf255DimensionArrayKeepsEnum) {
  auto store = create_enum_store();
  const auto type = std::string(255, '[') + "I";
  build_outer_storing(store, type, type);
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
}

TEST_F(OptimizeEnumsTest, storedFieldOf254DimensionArrayIsBoxed) {
  auto store = create_enum_store();
  const auto type = std::string(254, '[') + "I";
  build_outer_storing(store, type, type);
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(),
              ::testing::ElementsAre(show(DexType::get_type("[" + type))));
}

// Builds `LOuter;` with the field `field`, which its only constant `A` gets
// from the constructor body `ctor_body` (run after `Enum.<init>`, with the
// instance in `v0`), and a `<clinit>` that passes nothing else.
void build_outer_setting(DexStore& store,
                         const std::string& field,
                         const std::string& ctor_body) {
  build_outer(store, field, std::string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
)") + ctor_body + R"(
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2) "LOuter;.<init>:(Ljava/lang/String;I)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()V"
      ((return-void)))
  )");
}

// A string constant that the constructor stores in a field of another type,
// as Kotlin does for `val label: CharSequence = "x"`, is no constructor
// argument that `<clinit>` could store, so the enum is kept.
TEST_F(OptimizeEnumsTest, storedFieldSetFromStringConstantKeepsEnum) {
  auto store = create_enum_store();
  build_outer_setting(store, "LOuter;.o:Ljava/lang/Object;", R"(
       (const-string "x")
       (move-result-pseudo-object v3)
       (iput-object v3 v0 "LOuter;.o:Ljava/lang/Object;")
)");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
}

// A field that holds the instance itself, `self = this`, cannot be kept once
// the instance is gone, so the enum is kept.
TEST_F(OptimizeEnumsTest, storedFieldHoldingTheInstanceKeepsEnum) {
  auto store = create_enum_store();
  build_outer_setting(store, "LOuter;.self:LOuter;", R"(
       (iput-object v0 v0 "LOuter;.self:LOuter;")
)");
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_object_fields", true));

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexField"], 0);
}

// A constructor that stores null, as Kotlin does for `val o: Any? = null`, or
// that never sets the field leaves the field null in every constant, and its
// array is never written:
//
//   enum Outer {
//     A;
//     Object o;
//     Outer() { this.o = null; }  // or Outer() {}
//   }
class StoredFieldWithoutArgumentTest
    : public OptimizeEnumsTest,
      public ::testing::WithParamInterface<const char*> {};

TEST_P(StoredFieldWithoutArgumentTest, isBoxed) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.o:Ljava/lang/Object;", std::string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
)") + GetParam() + R"(
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2) "LOuter;.<init>:(Ljava/lang/String;I)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()Ljava/lang/Object;"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LOuter;.o:Ljava/lang/Object;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )");
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  ASSERT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_sfield_types(),
              ::testing::ElementsAre("[Ljava/lang/Object;"));
  EXPECT_TRUE(stored_slots().empty());
}

INSTANTIATE_TEST_SUITE_P(
    StoredFieldsWithoutArgument,
    StoredFieldWithoutArgumentTest,
    ::testing::Values(
        R"((const v3 0) (iput-object v3 v0 "LOuter;.o:Ljava/lang/Object;"))",
        ""),
    [](const auto& info) {
      return std::string(info.param).empty() ? "neverSetsField" : "storesNull";
    });

// A field of the enum's own type may hold a constant that `<clinit>` copied
// before assigning it, as in this Java-like view of hand-written or
// transformed code:
//
//   enum Outer {
//     A(null),
//     S(a);  // a, a copy of A made before `A = a`
//     final Outer prev;
//     Outer(Outer prev) { this.prev = prev; }
//   }
//
// Once boxed, the copy holds `A`'s boxed constant, which `S.prev` then holds.
TEST_F(OptimizeEnumsTest, storedFieldHoldsConstantCopiedBeforeItsAssignment) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.prev:LOuter;", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ILOuter;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-object v3 v0 "LOuter;.prev:LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((const v0 0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;ILOuter;)V")
       (move-object v7 v3)
       (sput-object v3 "LOuter;.A:LOuter;")
       (const-string "S")
       (move-result-pseudo-object v8)
       (const v9 1)
       (new-instance "LOuter;")
       (move-result-pseudo-object v10)
       (invoke-direct (v10 v8 v9 v7) "LOuter;.<init>:(Ljava/lang/String;ILOuter;)V")
       (sput-object v10 "LOuter;.S:LOuter;")
       (const v4 2)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (aput-object v10 v4 v9)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()LOuter;"
      ((sget-object "LOuter;.S:LOuter;")
       (move-result-pseudo-object v0)
       (iget-object v0 "LOuter;.prev:LOuter;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )");
  type_class(DexType::get_type("LOuter;"))
      ->add_field(
          DexField::make_field("LOuter;.S:LOuter;")
              ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_object_fields", true));

  ASSERT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  EXPECT_THAT(outer_method_opcodes("<clinit>"),
              ::testing::Not(::testing::Contains(OPCODE_NEW_INSTANCE)));
}

// An enum whose instance field holds values of a class missing from the input
// is kept, because no array type is known to hold them.
TEST_F(OptimizeEnumsTest, enumWithUnstorableFieldIsKeptWithReason) {
  auto store = create_enum_store();
  build_outer_storing(store, "LUnknown;", "LUnknown;");
  const auto* outer = type_class(DexType::get_type("LOuter;"));
  build_cfgs(outer);
  optimize_enums::Config config(100);
  EXPECT_EQ(
      std::get<optimize_enums::UnsafeType>(optimize_enums::check_transformable(
          outer, config, TestReadSummaries().get())),
      optimize_enums::UnsafeType::kUnstorableInstanceFields);
}

// Like `enumUpcastByConstructorStoreStaysEnum`, through a delegating
// constructor:
//
//   enum Outer {
//     A(Bar.Y);
//     final Object o;
//     Outer(Object o) { this.o = o; }
//     Outer(Bar b) { this((Object) b); }
//   }
TEST_F(OptimizeEnumsTest, enumUpcastByDelegatingConstructorStaysEnum) {
  auto store = create_enum_store();
  add_outer_enum(store,
                 {outer_ctor_storing("Ljava/lang/Object;"), R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ILBar;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2 v3) "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Object;)V")
       (return-void)))
  )"},
                 "LOuter;.<init>:(Ljava/lang/String;ILBar;)V");
  auto options = pass_option("box_enums_with_delegating_ctors", true);
  options["box_enums_with_object_fields"] = true;
  run_optimize_enums(std::move(store), options);
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
}

// A delegating constructor that does not pass its name and ordinal parameters
// on keeps the enum, like a simple constructor that does not. Here `<clinit>`
// passes `Bar.Y` as argument 1, which the delegating constructor moves to the
// `Object` parameter of the simple one:
//
//   enum Outer {
//     A(Bar.Y, 0);
//     final Object o;
//     Outer(String name, int ordinal, Object o) {
//       super(name, ordinal);
//       this.o = o;
//     }
//     Outer(Object o, int ordinal) { this("A", ordinal, o); }
//   }
TEST_F(OptimizeEnumsTest, delegationWithoutNameParameterKeepsEnum) {
  auto store = create_enum_store();
  add_outer_enum(store, {outer_ctor_storing("Ljava/lang/Object;"), R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/Object;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (const-string "A")
       (move-result-pseudo-object v3)
       (invoke-direct (v0 v3 v2 v1) "LOuter;.<init>:(Ljava/lang/String;ILjava/lang/Object;)V")
       (return-void)))
  )"},
                 "LOuter;.<init>:(Ljava/lang/Object;I)V", "v3 v0 v2");
  auto options = pass_option("box_enums_with_delegating_ctors", true);
  options["box_enums_with_object_fields"] = true;
  auto metrics = run_optimize_enums(std::move(store), options);
  EXPECT_EQ(metrics["reason.ComplexCtor"], 1);
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
}

// Runs the pass over `cls` and the classes of create_enum_store(), and returns
// how many enums it rejected for a complex constructor.
int64_t run_and_count_complex_ctors(DexClass* cls) {
  auto store = create_enum_store();
  store.add_classes({cls});
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_delegating_ctors", true));
  auto it = metrics.find("reason.ComplexCtor");
  return it == metrics.end() ? 0 : it->second;
}

// A delegating constructor chain that repeats a constructor never reaches a
// simple constructor, so the enum has a complex constructor and is not boxed.
TEST_F(OptimizeEnumsTest, ctorDelegationCycleIsComplexCtor) {
  auto* cycle = create_ctor_cycle_enum("LCtorCycleUnused;");
  EXPECT_EQ(run_and_count_complex_ctors(cycle), 1);
  EXPECT_EQ(cycle->get_super_class(), type::java_lang_Enum());
}

// Analyzing a <clinit> that constructs a constant through such a chain would
// follow the cycle without end, so the enum must be rejected before that.
TEST_F(OptimizeEnumsTest, ctorDelegationCycleEnteredByClinitIsComplexCtor) {
  auto* cycle = create_ctor_cycle_enum("LCtorCycleEntered;",
                                       /* clinit_enters_cycle */ true);
  EXPECT_EQ(run_and_count_complex_ctors(cycle), 1);
  EXPECT_EQ(cycle->get_super_class(), type::java_lang_Enum());
}

// A delegating constructor that loops forever after its call, which is legal
// Java, never lets `<clinit>` finish; boxing would delete the constructor and
// let it finish, so the enum has a complex constructor and is not boxed:
//
//   enum Looping {
//     A;
//     Looping(int unused) {}
//     Looping() { this(0); while (true) {} }
//   }
TEST_F(OptimizeEnumsTest, loopingDelegatingCtorIsComplexCtor) {
  ClassCreator cc(DexType::make_type("LLooping;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LLooping;.A:LLooping;")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_ENUM));
  cc.add_field(DexField::make_field("LLooping;.$VALUES:[LLooping;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  for (const char* method : {R"(
    (method (private constructor) "LLooping;.<init>:(Ljava/lang/String;II)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )",
                             R"(
    (method (private constructor) "LLooping;.<init>:(Ljava/lang/String;I)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (const v3 0)
       (invoke-direct (v0 v1 v2 v3) "LLooping;.<init>:(Ljava/lang/String;II)V")
       (:loop)
       (goto :loop)))
  )",
                             R"(
    (method (public static) "LLooping;.<clinit>:()V"
      ((const-string "A")
       (move-result-pseudo-object v0)
       (const v1 0)
       (new-instance "LLooping;")
       (move-result-pseudo-object v2)
       (invoke-direct (v2 v0 v1) "LLooping;.<init>:(Ljava/lang/String;I)V")
       (sput-object v2 "LLooping;.A:LLooping;")
       (const v3 1)
       (new-array v3 "[LLooping;")
       (move-result-pseudo-object v4)
       (aput-object v2 v4 v1)
       (sput-object v4 "LLooping;.$VALUES:[LLooping;")
       (return-void)))
  )"}) {
    cc.add_method(assembler::method_from_string(method));
  }
  auto* looping = cc.create();
  for (auto* m : looping->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  EXPECT_EQ(run_and_count_complex_ctors(looping), 1);
  EXPECT_EQ(looping->get_super_class(), type::java_lang_Enum());
}

// An enum `type` with one constant whose constructors form a chain of `n`
// delegations, each with a Kotlin-default-style branch before its call,
// ending at the simple constructor `E(String, int)`:
//
//   E(String name, int ordinal, int x1, ..., int xk) {
//     if (xk == 0) x(k-1) = 0;
//     this(name, ordinal, x1, ..., x(k-1));
//   }
DexClass* make_delegation_chain_enum(const std::string& type, int n) {
  ClassCreator cc(DexType::make_type(type));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(
      DexField::make_field(type + ".A:" + type)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  cc.add_field(DexField::make_field(type + ".$VALUES:[" + type)
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  auto ctor_ref = [&](int k) {
    return "\"" + type + ".<init>:(Ljava/lang/String;I" + std::string(k, 'I') +
           ")V\"";
  };
  cc.add_method(assembler::method_from_string("(method (private constructor) " +
                                              ctor_ref(0) + R"(
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )"));
  for (int k = 1; k <= n; ++k) {
    std::string body =
        "((load-param-object v0) (load-param-object v1) (load-param v2)";
    for (int i = 1; i <= k; ++i) {
      body += " (load-param v" + std::to_string(2 + i) + ")";
    }
    if (k >= 2) {
      body += " (if-eqz v" + std::to_string(2 + k) + " :skip) (const v" +
              std::to_string(1 + k) + " 0) (:skip)";
    }
    body += " (invoke-direct (v0 v1 v2";
    for (int i = 1; i <= k - 1; ++i) {
      body += " v" + std::to_string(2 + i);
    }
    body += ") " + ctor_ref(k - 1) + ") (return-void))";
    cc.add_method(assembler::method_from_string(
        "(method (private constructor) " + ctor_ref(k) + " " + body + ")"));
  }
  std::string args = "v2 v0 v1";
  for (int i = 0; i < n; ++i) {
    args += " v1";
  }
  cc.add_method(assembler::method_from_string("(method (public static) \"" +
                                              type + ".<clinit>:()V\"" + R"(
      ((const-string "A")
       (move-result-pseudo-object v0)
       (const v1 0)
       (new-instance ")" + type + R"(")
       (move-result-pseudo-object v2)
       (invoke-direct ()" + args + ") " + ctor_ref(n) +
                                              R"()
       (sput-object v2 ")" + type + ".A:" + type +
                                              R"(")
       (const v3 1)
       (new-array v3 "[)" + type + R"(")
       (move-result-pseudo-object v4)
       (aput-object v2 v4 v1)
       (sput-object v4 ")" + type + ".$VALUES:[" +
                                              type + R"(")
       (return-void)))
  )"));
  auto* cls = cc.create();
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return cls;
}

// The analysis of `<clinit>` analyzes each constructor once per input, so a
// chain of 32 delegations is boxed like a short one.
TEST_F(OptimizeEnumsTest, longDelegationChainIsBoxed) {
  auto store = create_enum_store();
  auto* chain = make_delegation_chain_enum("LChain;", 32);
  store.add_classes({chain});
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_delegating_ctors", true));
  EXPECT_EQ(chain->get_super_class(), type::java_lang_Object());
  EXPECT_EQ(metrics["reason.ComplexCtor"], 0);
}

// Without `box_enums_with_delegating_ctors`, an enum whose constructor
// delegates, like the one Kotlin generates for default arguments, stays an
// enum for that reason alone.
TEST_F(OptimizeEnumsTest, enumWithDelegatingCtorStaysEnumWhenOptionIsOff) {
  auto store = create_enum_store();
  auto* chain = make_delegation_chain_enum("LChain;", 1);
  store.add_classes({chain});
  auto metrics = run_optimize_enums(
      std::move(store), pass_option("box_enums_with_delegating_ctors", false));

  EXPECT_EQ(chain->get_super_class(), type::java_lang_Enum());
  EXPECT_EQ(metrics["reason.ComplexCtor"], 1);
}

// Only one constructor of a delegation chain calls `Enum.<init>`, so boxing
// it, like an enum with Kotlin default arguments, does not need
// `box_enums_with_several_ctors`.
TEST_F(OptimizeEnumsTest, delegatingCtorNeedsNoSeveralCtorsOption) {
  auto store = create_enum_store();
  auto* chain = make_delegation_chain_enum("LChain;", 1);
  store.add_classes({chain});
  Json::Value options;
  options["box_enums_with_several_ctors"] = false;
  options["box_enums_with_delegating_ctors"] = true;
  run_optimize_enums(std::move(store), options);

  EXPECT_EQ(chain->get_super_class(), type::java_lang_Object());
}

// The analysis of `<clinit>` analyzes each of the n + 1 constructors of a
// chain of `n` delegations once. It analyzes each call again after its
// fixpoint, so without reusing their results it would analyze constructors
// 2^(n+2) - 2 times.
TEST_F(OptimizeEnumsTest, delegationChainCostGrowsLinearly) {
  auto store = create_enum_store();
  for (size_t n : {1, 2, 8}) {
    auto* chain = make_delegation_chain_enum("LChain" + std::to_string(n) + ";",
                                             static_cast<int>(n));
    store.add_classes({chain});
    EXPECT_EQ(analyze_clinit(chain, false).m_num_ctor_analyses, n + 1)
        << "n = " << n;
  }
}

// A switch-map class whose <clinit> fills a second table that it stores in no
// field, as after RemoveUnusedFieldsPass removed the field of a table nothing
// reads: no switch can read that table, so collecting the switch cases skips
// it, and a switch over the table that is stored is still unmapped.
TEST_F(OptimizeEnumsTest, switchMapArrayStoredInNoFieldIsSkipped) {
  DexStoresVector stores({create_enum_store()});
  // create_enum_store declares Enum.ordinal as a constructor; the switch-map
  // matcher resolves it as a virtual method, so declare a virtual one.
  auto* enum_cls = type_class(type::java_lang_Enum());
  auto* ordinal = dynamic_cast<DexMethod*>(
      DexMethod::get_method("Ljava/lang/Enum;.ordinal:()I"));
  enum_cls->remove_method(ordinal);
  ordinal->set_access(ACC_PUBLIC | ACC_FINAL);
  ordinal->set_virtual(true);
  enum_cls->add_method(ordinal);

  auto* mode = make_kotlin_enum("LMode;", "(return-void)");
  stores[0].add_classes({mode});

  ClassCreator gc(DexType::make_type("LFoo$1;"));
  gc.set_super(type::java_lang_Object());
  gc.set_access(ACC_FINAL | ACC_SYNTHETIC);
  auto* table = dynamic_cast<DexField*>(
      DexField::make_field("LFoo$1;.$SwitchMap$Mode:[I"));
  table->make_concrete(ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC);
  gc.add_field(table);
  gc.add_method(assembler::method_from_string(R"(
    (method (static constructor) "LFoo$1;.<clinit>:()V"
     (
      (const v0 2)
      (new-array v0 "[I")
      (move-result-pseudo-object v1)
      (sput-object v1 "LFoo$1;.$SwitchMap$Mode:[I")
      (sget-object "LMode;.A:LMode;")
      (move-result-pseudo-object v2)
      (invoke-virtual (v2) "Ljava/lang/Enum;.ordinal:()I")
      (move-result v3)
      (const v4 1)
      (aput v4 v1 v3)
      (const v0 2)
      (new-array v0 "[I")
      (move-result-pseudo-object v5)
      (sget-object "LMode;.A:LMode;")
      (move-result-pseudo-object v2)
      (invoke-virtual (v2) "Ljava/lang/Enum;.ordinal:()I")
      (move-result v3)
      (const v4 1)
      (aput v4 v5 v3)
      (return-void)
     )
    )
  )"));
  auto* generated = gc.create();
  generated->get_clinit()->get_code()->build_cfg();
  stores[0].add_classes({generated});

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  auto* pick = assembler::method_from_string(R"(
    (method (public static) "LUser;.pick:(LMode;)I"
      (
        (load-param-object v0)
        (sget-object "LFoo$1;.$SwitchMap$Mode:[I")
        (move-result-pseudo-object v1)
        (invoke-virtual (v0) "Ljava/lang/Enum;.ordinal:()I")
        (move-result v2)
        (aget v1 v2)
        (move-result-pseudo v3)
        (switch v3 (:case1))
        (const v4 30)
        (return v4)
        (:case1 1)
        (const v4 10)
        (return v4)
      )
    )
  )");
  uc.add_method(pick);
  pick->get_code()->build_cfg();
  stores[0].add_classes({uc.create()});

  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(mode->get_super_class(), type::java_lang_Object());
  // The switch map is unmapped: the case that was 1 is now A's ordinal, 0.
  cfg::ScopedCFG cfg(pick->get_code());
  std::set<int32_t> cases;
  for (auto* block : cfg->blocks()) {
    if (block->branchingness() != opcode::BRANCH_SWITCH) {
      continue;
    }
    for (auto* edge : block->succs()) {
      if (edge->case_key()) {
        cases.insert(*edge->case_key());
      }
    }
  }
  EXPECT_EQ(cases, std::set<int32_t>{0});
}

namespace {

void run_pass_on_stores(DexStoresVector& stores) {
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
}

bool refers_to_type(const DexMethod* method, const DexType* type) {
  for (const auto& mie : InstructionIterable(method->get_code())) {
    auto* insn = mie.insn;
    if (insn->has_method() && insn->get_method()->get_class() == type) {
      return true;
    }
    if (insn->has_type() && insn->get_type() == type) {
      return true;
    }
    if (insn->has_field() && insn->get_field()->get_class() == type) {
      return true;
    }
  }
  return false;
}

/* Root store:

  public class Base {
    public static void use(Bar state) { <code using state> }
  }

Feature store (a feature module): enum Bar, and

  class Feature { static void init() { Base.use(Bar.Y); } }

Code of the root store may name the feature's Bar in a signature, like a
listener that a feature calls, but no root-store code may refer to Bar's
class. Runs the pass with `code`, instructions that use `state` in `v0`, as the
body of `Base.use`, and returns whether `Base.use` then refers to Bar's class.
*/
bool base_store_refers_to_feature_enum(const std::string& code) {
  auto root = create_enum_store();
  auto* bar_type = DexType::make_type("LBar;");
  auto* bar = type_class(bar_type);
  auto& dex = root.get_dexen().at(0);
  dex.erase(std::remove(dex.begin(), dex.end(), bar), dex.end());

  ClassCreator bc(DexType::make_type("LBase;"));
  bc.set_super(type::java_lang_Object());
  bc.set_access(ACC_PUBLIC);
  auto* use = assembler::method_from_string(R"(
    (method (public static) "LBase;.use:(LBar;)V"
      (
        (load-param-object v0)
        )" + code + R"(
        (return-void)
      )
    )
  )");
  bc.add_method(use);
  auto* base = bc.create();
  root.add_classes({base});

  ClassCreator fc(DexType::make_type("LFeature;"));
  fc.set_super(type::java_lang_Object());
  fc.add_method(assembler::method_from_string(R"(
    (method (public static) "LFeature;.init:()V"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LBase;.use:(LBar;)V")
        (return-void)
      )
    )
  )"));
  auto* feature_cls = fc.create();
  DexStore feature("feature");
  feature.add_classes({bar, feature_cls});

  DexStoresVector stores({root, feature});
  EXPECT_TRUE(XStoreRefs(stores, /* normal_primary_dex */ false)
                  .illegal_ref(base->get_type(), bar_type));
  run_pass_on_stores(stores);
  return refers_to_type(use, bar_type);
}

} // namespace

// Replacing Bar's constants by Integers would turn each of these calls into a
// call of a helper on Bar's class.
TEST_F(OptimizeEnumsTest, toStringInBaseStoreKeepsAFeatureEnum) {
  EXPECT_FALSE(base_store_refers_to_feature_enum(
      R"((invoke-virtual (v0) "Ljava/lang/Enum;.toString:()Ljava/lang/String;"))"));
}

TEST_F(OptimizeEnumsTest, nameInBaseStoreKeepsAFeatureEnum) {
  EXPECT_FALSE(base_store_refers_to_feature_enum(
      R"((invoke-virtual (v0) "Ljava/lang/Enum;.name:()Ljava/lang/String;"))"));
}

TEST_F(OptimizeEnumsTest, hashCodeInBaseStoreKeepsAFeatureEnum) {
  EXPECT_FALSE(base_store_refers_to_feature_enum(
      R"((invoke-virtual (v0) "Ljava/lang/Enum;.hashCode:()I"))"));
}

TEST_F(OptimizeEnumsTest, valueOfInBaseStoreKeepsAFeatureEnum) {
  EXPECT_FALSE(base_store_refers_to_feature_enum(
      R"((invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;"))"));
}

TEST_F(OptimizeEnumsTest, appendInBaseStoreKeepsAFeatureEnum) {
  EXPECT_FALSE(base_store_refers_to_feature_enum(R"(
        (new-instance "Ljava/lang/StringBuilder;")
        (move-result-pseudo-object v1)
        (invoke-direct (v1) "Ljava/lang/StringBuilder;.<init>:()V")
        (invoke-virtual (v1 v0) "Ljava/lang/StringBuilder;.append:(Ljava/lang/Object;)Ljava/lang/StringBuilder;")
  )"));
}

// `<clinit>` also writes another static field, `static int n = 7;`, and its
// code is laid out with `return-void` before the code that runs first:
//
//   (goto :build) (:done) (return-void) (:build) ... (goto :done)
//
// Once the constants are boxed, `<clinit>` still writes `n`, so it is not
// empty and must stay.
TEST_F(OptimizeEnumsTest, clinitWithReturnInLowestBlockKeepsOtherWrites) {
  auto store = create_enum_store();
  build_outer(store, "LOuter;.i:I", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;II)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput v3 v0 "LOuter;.i:I")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((goto :build)
       (:done)
       (return-void)
       (:build)
       (const v8 7)
       (sput v8 "LOuter;.n:I")
       (const v0 5)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;II)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (goto :done)))
  )",
              R"(
    (method (public static) "LOuter;.read:()I"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget v0 "LOuter;.i:I")
       (move-result-pseudo v0)
       (return v0)))
  )");
  auto* outer = type_class(DexType::get_type("LOuter;"));
  outer->add_field(DexField::make_field("LOuter;.n:I")
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  {
    auto& cfg = outer->get_clinit()->get_code()->cfg();
    ASSERT_NE(cfg.blocks().front(), cfg.entry_block());
    ASSERT_TRUE(opcode::is_return_void(
        cfg::InstructionIterable(cfg).begin()->insn->opcode()));
  }

  run_optimize_enums(std::move(store));

  ASSERT_EQ(outer->get_super_class(), type::java_lang_Object());
  ASSERT_NE(outer->get_clinit(), nullptr);
  EXPECT_THAT(outer_method_opcodes("<clinit>"), Contains(OPCODE_SPUT));
}

namespace {

/* Run the pass on Bar with the keep `rules` applied, after adding

  enum Bar { ...; public int label() { return ordinal(); } }
  class Holder { static int take(Bar b) { return b.x; } }

Return whether Bar is boxed. */
bool bar_boxed_with_keep_rules(const std::string& rules) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->add_method(assembler::method_from_string(R"(
    (method (public) "LBar;.label:()I"
      (
        (load-param-object v0)
        (invoke-virtual (v0) "LBar;.ordinal:()I")
        (move-result v1)
        (return v1)
      )
    )
  )"));
  ClassCreator hc(DexType::make_type("LHolder;"));
  hc.set_super(type::java_lang_Object());
  hc.set_access(ACC_PUBLIC);
  hc.add_method(assembler::method_from_string(R"(
    (method (static) "LHolder;.take:(LBar;)I"
      (
        (load-param-object v0)
        (iget v0 "LBar;.x:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )"));
  store.add_classes({hc.create()});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  EXPECT_TRUE(RedexTest::process_and_get_proguard_config(
                  stores.front().get_dexen(), rules)
                  ->ok);

  run_optimize_enums_with_entries(stores);
  return bar->get_super_class() == type::java_lang_Object();
}

} // namespace

TEST_F(OptimizeEnumsTest, enumWithUnkeptMethodsIsBoxed) {
  EXPECT_TRUE(bar_boxed_with_keep_rules(""));
}

// A keep rule preserves a method's signature for code Redex does not see,
// such as reflection, even when `allowobfuscation` lets Redex rename the
// method. Boxing Bar would change `take` to take an `Integer`.
TEST_F(OptimizeEnumsTest, keptRenamableMethodTakingEnumKeepsEnum) {
  EXPECT_FALSE(bar_boxed_with_keep_rules(R"(
    -keepclassmembers,allowobfuscation class Holder {
      static int take(Bar);
    }
  )"));
}

// Boxing Bar would make its instance method `label` static.
TEST_F(OptimizeEnumsTest, keptRenamableInstanceMethodKeepsEnum) {
  EXPECT_FALSE(bar_boxed_with_keep_rules(R"(
    -keepclassmembers,allowobfuscation class Bar {
      public int label();
    }
  )"));
}

// Boxing Bar would delete its constructor.
TEST_F(OptimizeEnumsTest, keptConstructorKeepsEnum) {
  EXPECT_FALSE(bar_boxed_with_keep_rules(R"(
    -keepclassmembers class Bar {
      <init>(...);
    }
  )"));
}

namespace {

/* Run the pass with the keep `rules` applied, after adding an enum whose
constructor takes a Bar it ignores, and a use of its class that keeps it an
enum:

  enum Outer {
    A(Bar.Y);
    private Outer(Bar tag) {}
  }
  class User { static Class<?> use_as_class() { return Outer.class; } }

Return Outer's constructor after the pass, or nullptr if it is gone. */
DexMethod* outer_ctor_after_pass_with_keep_rules(const std::string& rules) {
  auto store = create_enum_store();
  ClassCreator cc(DexType::make_type("LOuter;"));
  cc.set_super(type::java_lang_Enum());
  cc.set_access(ACC_PUBLIC | ACC_FINAL | ACC_ENUM);
  cc.add_field(DexField::make_field("LOuter;.$VALUES:[LOuter;")
                   ->make_concrete(ACC_PRIVATE | ACC_STATIC | ACC_FINAL |
                                   ACC_SYNTHETIC));
  cc.add_field(
      DexField::make_field("LOuter;.A:LOuter;")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL | ACC_ENUM));
  cc.add_method(assembler::method_from_string(R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ILBar;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-object v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (return-void)))
  )"));
  cc.add_method(assembler::method_from_string(R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((sget-object "LBar;.Y:LBar;")
       (move-result-pseudo-object v0)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v0) "LOuter;.<init>:(Ljava/lang/String;ILBar;)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )"));
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use_as_class:()Ljava/lang/Class;"
      ((const-class "LOuter;")
       (move-result-pseudo-object v0)
       (return-object v0)))
  )"));
  store.add_classes({cc.create(), uc.create()});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  EXPECT_TRUE(RedexTest::process_and_get_proguard_config(
                  stores.front().get_dexen(), rules)
                  ->ok);

  run_optimize_enums_with_entries(stores);

  EXPECT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Enum());
  auto* ctor =
      DexMethod::get_method("LOuter;.<init>:(Ljava/lang/String;ILBar;)V");
  return ctor == nullptr ? nullptr : ctor->as_def();
}

bool bar_is_boxed() {
  return type_class(DexType::get_type("LBar;"))->get_super_class() ==
         type::java_lang_Object();
}

} // namespace

TEST_F(OptimizeEnumsTest, enumInUnkeptConstructorOfAnotherEnumIsBoxed) {
  outer_ctor_after_pass_with_keep_rules("");
  EXPECT_TRUE(bar_is_boxed());
}

// A keep rule keeps Outer's constructor, whose signature names Bar. Boxing Bar
// would retype it, which the type-reference update cannot do for a method it
// may not rename.
TEST_F(OptimizeEnumsTest, enumInKeptConstructorOfAnotherEnumStaysEnum) {
  auto* ctor = outer_ctor_after_pass_with_keep_rules(R"(
    -keepclassmembers class Outer {
      <init>(...);
    }
  )");
  EXPECT_NE(ctor, nullptr);
  EXPECT_FALSE(bar_is_boxed());
}

// `allowobfuscation` lets Redex rename the constructor but not change its
// parameter types.
TEST_F(OptimizeEnumsTest,
       enumInRenamableKeptConstructorOfAnotherEnumStaysEnum) {
  auto* ctor = outer_ctor_after_pass_with_keep_rules(R"(
    -keepclassmembers,allowobfuscation class Outer {
      <init>(...);
    }
  )");
  EXPECT_NE(ctor, nullptr);
  EXPECT_FALSE(bar_is_boxed());
}

namespace {
// Runs the pass on Bar, made package-private and given its own `toString()`,
// a public class Factory whose `make` returns `Bar.Y`, and a public class
// `show_class` whose `show` calls `make` and then runs the code `format` on the
// result, which ends by returning a String, for example the code javac and d8
// emit for
//
//   public static String show() { return String.valueOf(Factory.make()); }
//
// Returns `show` after the pass.
DexMethod* run_pass_on_formatter_of_package_private_enum(
    const std::string& show_class, const std::string& format) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->set_access(ACC_FINAL | ACC_ENUM);
  bar->add_method(assembler::method_from_string(R"(
    (method (public) "LBar;.toString:()Ljava/lang/String;"
      (
        (load-param-object v0)
        (const-string "bar")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )"));

  ClassCreator fc(DexType::make_type("LFactory;"));
  fc.set_super(type::java_lang_Object());
  fc.set_access(ACC_PUBLIC);
  fc.add_method(assembler::method_from_string(R"(
    (method (public static) "LFactory;.make:()LBar;"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"));

  ClassCreator sc(DexType::make_type(show_class));
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC);
  sc.add_method(assembler::method_from_string(
      "(method (public static) \"" + show_class +
      ".show:()Ljava/lang/String;\" ("
      "(invoke-static () \"LFactory;.make:()LBar;\")"
      "(move-result-object v0)" +
      format + "))"));
  auto* show_cls = sc.create();
  store.add_classes({fc.create(), show_cls});

  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);

  auto* show = only(show_cls->get_dmethods());
  show->get_code()->build_cfg();
  return show;
}

constexpr const char* kStringValueOf = R"(
  (invoke-static (v0) "Ljava/lang/String;.valueOf:(Ljava/lang/Object;)Ljava/lang/String;")
  (move-result-object v1)
  (return-object v1)
)";

constexpr const char* kStringConcatenation = R"(
  (new-instance "Ljava/lang/StringBuilder;")
  (move-result-pseudo-object v1)
  (invoke-direct (v1) "Ljava/lang/StringBuilder;.<init>:()V")
  (const-string "k=")
  (move-result-pseudo-object v2)
  (invoke-virtual (v1 v2) "Ljava/lang/StringBuilder;.append:(Ljava/lang/String;)Ljava/lang/StringBuilder;")
  (invoke-virtual (v1 v0) "Ljava/lang/StringBuilder;.append:(Ljava/lang/Object;)Ljava/lang/StringBuilder;")
  (invoke-virtual (v1) "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;")
  (move-result-object v1)
  (return-object v1)
)";

constexpr const char* kEnumToString = R"(
  (invoke-virtual (v0) "Ljava/lang/Enum;.toString:()Ljava/lang/String;")
  (move-result-object v1)
  (return-object v1)
)";

// The runtime lets a method call a method of a class only when the class is
// public or in the caller's own package; otherwise the call throws
// IllegalAccessError.
void expect_only_accessible_classes_called(const DexMethod* method) {
  for (const auto& mie :
       cfg::ConstInstructionIterable(method->get_code()->cfg())) {
    if (!mie.insn->has_method()) {
      continue;
    }
    const auto* cls = type_class(mie.insn->get_method()->get_class());
    if (cls == nullptr) {
      continue;
    }
    EXPECT_TRUE(is_public(cls) ||
                type::same_package(method->get_class(), cls->get_type()))
        << show(mie.insn) << "\n"
        << show(method->get_code()->cfg());
  }
}
} // namespace

// `String.valueOf(Factory.make())` in package `q` becomes a call to a helper
// on Bar once Bar is boxed, so Bar must become public for `q` to call it.
TEST_F(OptimizeEnumsTest, packagePrivateEnumFormattedInAnotherPackageIsPublic) {
  auto* show =
      run_pass_on_formatter_of_package_private_enum("Lq/Show;", kStringValueOf);
  auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_FALSE(is_enum(bar));
  EXPECT_TRUE(is_public(bar));
  expect_only_accessible_classes_called(show);
}

// `"k=" + Factory.make()` in package `q` appends the enum through
// `StringBuilder.append(Object)`, which becomes a call to the same helper.
TEST_F(OptimizeEnumsTest,
       packagePrivateEnumConcatenatedInAnotherPackageIsPublic) {
  auto* show = run_pass_on_formatter_of_package_private_enum(
      "Lq/Show;", kStringConcatenation);
  auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_FALSE(is_enum(bar));
  EXPECT_TRUE(is_public(bar));
  expect_only_accessible_classes_called(show);
}

// `Enum<?> e = Factory.make(); return e.toString();` in package `q` calls
// Bar's own `toString()`, which the pass makes static, so Bar must become
// public for `q` to call it.
TEST_F(OptimizeEnumsTest,
       packagePrivateEnumOwnToStringCalledFromAnotherPackageIsPublic) {
  auto* show =
      run_pass_on_formatter_of_package_private_enum("Lq/Show;", kEnumToString);
  auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_FALSE(is_enum(bar));
  EXPECT_TRUE(is_public(bar));
  expect_only_accessible_classes_called(show);
}

// In Bar's own package, `show` may call Bar's helpers, so Bar keeps its
// access.
TEST_F(OptimizeEnumsTest,
       packagePrivateEnumFormattedInItsPackageStaysPackagePrivate) {
  auto* show =
      run_pass_on_formatter_of_package_private_enum("LShow;", kStringValueOf);
  auto* bar = type_class(DexType::get_type("LBar;"));
  EXPECT_FALSE(is_enum(bar));
  EXPECT_FALSE(is_public(bar));
  expect_only_accessible_classes_called(show);
}

namespace {

// Runs OptimizeEnumsPass with `options` on the Bar store plus
// `class Side { static int mark; }` and `LUser;` with `user`. When
// `clinit_writes_side` is set, Bar's <clinit> also ends with `Side.mark = 1;`,
// an effect outside Bar:
//
//   enum Bar { Y, Z; static { Side.mark = 1; } }
//
// Returns the pass's metrics.
UnorderedMap<std::string, int64_t> run_pass_with_bar_user(
    DexMethod* user,
    bool clinit_writes_side,
    const Json::Value& options = Json::objectValue) {
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  add_generated_methods(bar);
  ClassCreator sc(DexType::make_type("LSide;"));
  sc.set_super(type::java_lang_Object());
  sc.set_access(ACC_PUBLIC);
  auto* mark = DexField::make_field("LSide;.mark:I")
                   ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  sc.add_field(mark);
  store.add_classes({sc.create()});
  if (clinit_writes_side) {
    auto& cfg = bar->get_clinit()->get_code()->cfg();
    auto tmp = cfg.allocate_temp();
    for (auto* block : cfg.blocks()) {
      auto last = block->get_last_insn();
      if (last != block->end() &&
          opcode::is_return_void(last->insn->opcode())) {
        auto* one = (new IRInstruction(OPCODE_CONST))->set_literal(1);
        one->set_dest(tmp);
        auto* put = (new IRInstruction(OPCODE_SPUT))->set_field(mark);
        put->set_src(0, tmp);
        cfg.insert_before(block->to_cfg_instruction_iterator(last), {one, put});
      }
    }
  }
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(user);
  store.add_classes({uc.create()});
  for (auto* m : bar->get_all_methods()) {
    if (!m->get_code()->cfg_built()) {
      m->get_code()->build_cfg();
    }
  }
  user->get_code()->build_cfg();
  return run_optimize_enums(std::move(store), options);
}

// The types that the init-class instructions of `method` initialize.
std::vector<const DexType*> init_class_types(const DexMethod* method) {
  std::vector<const DexType*> types;
  for (const auto& mie : InstructionIterable(*method->get_code())) {
    if (mie.insn->opcode() == IOPCODE_INIT_CLASS) {
      types.push_back(mie.insn->get_type());
    }
  }
  return types;
}

// The opcodes of `method`, in order.
std::vector<IROpcode> method_opcodes(const DexMethod* method) {
  std::vector<IROpcode> opcodes;
  for (const auto& mie : InstructionIterable(*method->get_code())) {
    opcodes.push_back(mie.insn->opcode());
  }
  return opcodes;
}

// `static int read() { return Bar.<constant> != null ? Side.mark : -1; }`
DexMethod* make_read_of_bar(const std::string& constant) {
  return assembler::method_from_string(R"(
    (method (public static) "LUser;.read:()I"
      (
        (sget-object "LBar;.)" + constant +
                                       R"(:LBar;")
        (move-result-pseudo-object v0)
        (if-eqz v0 :absent)
        (sget "LSide;.mark:I")
        (move-result-pseudo v1)
        (return v1)
        (:absent)
        (const v1 -1)
        (return v1)
      )
    )
  )");
}

} // namespace

// `static int read() { return Bar.Y != null ? Side.mark : -1; }` returns 1:
// the read of `Bar.Y` initializes Bar, whose <clinit> sets `Side.mark`. The
// boxed read initializes only the holder of the boxed values, so it must
// initialize Bar first, or `read()` returns 0.
TEST_F(OptimizeEnumsTest, clinitEffectOutsideClassRunsAtConstantRead) {
  auto* read = make_read_of_bar("Y");
  auto metrics = run_pass_with_bar_user(read, /* clinit_writes_side */ true);
  ASSERT_TRUE(bar_is_boxed());
  EXPECT_THAT(init_class_types(read),
              ::testing::ElementsAre(DexType::get_type("LBar;")));
  EXPECT_THAT(method_opcodes(read),
              ::testing::ElementsAre(IOPCODE_INIT_CLASS, OPCODE_SGET_OBJECT,
                                     IOPCODE_MOVE_RESULT_PSEUDO_OBJECT,
                                     OPCODE_IF_EQZ, OPCODE_SGET,
                                     IOPCODE_MOVE_RESULT_PSEUDO, OPCODE_RETURN,
                                     OPCODE_CONST, OPCODE_RETURN));
  EXPECT_EQ(metrics["num_boxed_enums_with_clinit_side_effects"], 1);
  EXPECT_GE(metrics["num_init_class_insns"], 1);
  auto* clinit = type_class(DexType::get_type("LBar;"))->get_clinit();
  ASSERT_NE(clinit, nullptr);
  std::vector<const DexFieldRef*> clinit_stores;
  for (const auto& mie : InstructionIterable(*clinit->get_code())) {
    if (mie.insn->opcode() == OPCODE_SPUT) {
      clinit_stores.push_back(mie.insn->get_field());
    }
  }
  EXPECT_THAT(clinit_stores,
              ::testing::ElementsAre(DexField::get_field("LSide;.mark:I")));
}

// A read of `Bar.Z`, ordinal 1, which is not below `max_enum_size`, so the
// allowlisted Bar boxes it with `Integer.valueOf(1)`, initializes Bar too.
TEST_F(OptimizeEnumsTest, clinitEffectOutsideClassRunsAtValueOfConstantRead) {
  auto* read = make_read_of_bar("Z");
  Json::Value options;
  options["max_enum_size"] = 1;
  options["break_reference_equality_allowlist"].append("LBar;");
  run_pass_with_bar_user(read, /* clinit_writes_side */ true, options);
  ASSERT_TRUE(bar_is_boxed());
  EXPECT_THAT(init_class_types(read),
              ::testing::ElementsAre(DexType::get_type("LBar;")));
  auto opcodes = method_opcodes(read);
  ASSERT_GE(opcodes.size(), 3u);
  EXPECT_THAT(std::vector<IROpcode>(opcodes.begin(), opcodes.begin() + 3),
              ::testing::ElementsAre(IOPCODE_INIT_CLASS, OPCODE_CONST,
                                     OPCODE_INVOKE_STATIC));
  std::vector<const DexMethodRef*> callees;
  for (const auto& mie : InstructionIterable(*read->get_code())) {
    if (mie.insn->has_method()) {
      callees.push_back(mie.insn->get_method());
    }
  }
  EXPECT_THAT(callees,
              ::testing::ElementsAre(method::java_lang_Integer_valueOf()));
}

// `static int count() { return Bar.values().length; }` initializes Bar
// through `values()`, which the boxed call to the holder's `values(int)`
// must keep.
TEST_F(OptimizeEnumsTest, clinitEffectOutsideClassRunsAtValuesCall) {
  auto* count = assembler::method_from_string(R"(
    (method (public static) "LUser;.count:()I"
      (
        (invoke-static () "LBar;.values:()[LBar;")
        (move-result-object v0)
        (array-length v0)
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  run_pass_with_bar_user(count, /* clinit_writes_side */ true);
  ASSERT_TRUE(bar_is_boxed());
  EXPECT_THAT(init_class_types(count),
              ::testing::ElementsAre(DexType::get_type("LBar;")));
  auto opcodes = method_opcodes(count);
  ASSERT_GE(opcodes.size(), 3u);
  EXPECT_THAT(std::vector<IROpcode>(opcodes.begin(), opcodes.begin() + 3),
              ::testing::ElementsAre(IOPCODE_INIT_CLASS, OPCODE_CONST,
                                     OPCODE_INVOKE_STATIC));
}

// Exercises L02: without an effect outside Bar, Bar's initialization is
// skipped; the boxed read initializes nothing else.
TEST_F(OptimizeEnumsTest, clinitWithoutEffectOutsideClassAddsNoInitClass) {
  auto* read = make_read_of_bar("Y");
  auto metrics = run_pass_with_bar_user(read, /* clinit_writes_side */ false);
  ASSERT_TRUE(bar_is_boxed());
  EXPECT_THAT(init_class_types(read), ::testing::IsEmpty());
  EXPECT_EQ(metrics["num_boxed_enums_with_clinit_side_effects"], 0);
  EXPECT_EQ(metrics["num_init_class_insns"], 0);
}

namespace transitive_summaries {

bool is_safe(const optimize_enums::SummaryMap& summaries,
             const char* method,
             uint16_t param) {
  const auto* summary = summaries.get(DexMethod::get_method(method));
  return summary != nullptr && summary->safe_params.contains(param);
}

constexpr const char* kPass = R"(
  (method (public static) "LFoo;.pass:(Ljava/lang/Object;)V"
    (
      (load-param-object v0)
      (invoke-static (v0) "LFoo;.inner:(Ljava/lang/Object;)V")
      (return-void)
    )
  )
)";

std::string inner_with(const std::string& use) {
  return R"(
    (method (public static) "LFoo;.inner:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
)" + use +
         R"(
        (return-void)
      )
    )
  )";
}

} // namespace transitive_summaries

// static void pass(Object o) { inner(o); }
// static void inner(Object o) { if (o == null) throw ...; }
// `pass` keeps its argument as safe as `inner` does.
TEST_F(OptimizeEnumsTest, paramPassedToNullTestingHelperIsSafe) {
  using namespace transitive_summaries;
  auto summaries = foo_summaries({kPass, inner_with(R"(
        (if-nez v0 :ok)
        (new-instance "Ljava/lang/NullPointerException;")
        (move-result-pseudo-object v1)
        (throw v1)
        (:ok)
  )")});
  EXPECT_TRUE(is_safe(summaries, "LFoo;.inner:(Ljava/lang/Object;)V", 0));
  EXPECT_TRUE(is_safe(summaries, "LFoo;.pass:(Ljava/lang/Object;)V", 0));
}

// Letting the argument escape, or checking its type, identity or lock, one call
// away is as unsafe as doing it in the method itself.
TEST_F(OptimizeEnumsTest, paramObservedByHelperIsUnsafe) {
  using namespace transitive_summaries;
  int i = 0;
  for (const auto* use : {
           R"((instance-of v0 "Ljava/lang/Integer;")
              (move-result-pseudo v1))",
           R"((check-cast v0 "Ljava/lang/Integer;")
              (move-result-pseudo-object v1))",
           R"((monitor-enter v0)
              (monitor-exit v0))",
           R"((sget-object "LFoo;.other:Ljava/lang/Object;")
              (move-result-pseudo-object v1)
              (if-eq v0 v1 :same)
              (:same))",
           R"((sput-object v0 "LFoo;.other:Ljava/lang/Object;"))",
       }) {
    const auto suffix = std::to_string(i++);
    auto summaries = foo_summaries({kPass, inner_with(use)}, {}, suffix);
    EXPECT_FALSE(
        is_safe(summaries,
                ("LFoo" + suffix + ";.pass:(Ljava/lang/Object;)V").c_str(),
                0))
        << use;
  }
}

// static void loop(Object o, int n) { if (n > 0) loop(o, n - 1); }
TEST_F(OptimizeEnumsTest, paramPassedToItselfIsSafe) {
  using namespace transitive_summaries;
  auto summaries = foo_summaries({R"(
    (method (public static) "LFoo;.loop:(Ljava/lang/Object;I)V"
      (
        (load-param-object v0)
        (load-param v1)
        (if-lez v1 :done)
        (add-int/lit v1 v1 -1)
        (invoke-static (v0 v1) "LFoo;.loop:(Ljava/lang/Object;I)V")
        (:done)
        (return-void)
      )
    )
  )"});
  EXPECT_TRUE(is_safe(summaries, "LFoo;.loop:(Ljava/lang/Object;I)V", 0));
}

// Nothing is known about a native method, or about a method marked
// `no_optimizations`, whose code may not be what runs.
TEST_F(OptimizeEnumsTest, paramPassedToUnknownCodeIsUnsafe) {
  using namespace transitive_summaries;
  auto native =
      foo_summaries({kPass, inner_with("(const v1 0)")}, [](DexMethod* method) {
        if (method->get_name()->str() == "inner") {
          method->set_code(nullptr);
          method->set_access(method->get_access() | ACC_NATIVE);
        }
      });
  EXPECT_FALSE(is_safe(native, "LFoo;.pass:(Ljava/lang/Object;)V", 0));

  auto no_optimizations = foo_summaries(
      {kPass, inner_with("")},
      [](DexMethod* method) {
        if (method->get_name()->str() == "inner") {
          method->rstate.set_no_optimizations();
        }
      },
      "NoOpt");
  EXPECT_FALSE(
      is_safe(no_optimizations, "LFooNoOpt;.pass:(Ljava/lang/Object;)V", 0));
}

namespace {

// The parameter summaries of `Relay.relay`, which calls `Sink.sawEnum`, over
// Sink, its implementation Noop, whose `sawEnum` does nothing, and an
// implementation Adapter that extends `adapter_super` and has the given
// methods:
//
//   interface Sink { void sawEnum(Object o); }
//   class Noop implements Sink { public void sawEnum(Object o) {} }
//   class Adapter extends <adapter_super> implements Sink { <methods> }
//   static void relay(Sink s, Object o) { s.sawEnum(o); }
optimize_enums::SummaryMap relay_summaries(const std::string& suffix,
                                           const std::string& adapter_super,
                                           const std::string& adapter_methods) {
  auto with_suffix = [&](std::string s) {
    for (const auto* name : {"Sink", "Noop", "Adapter", "Relay"}) {
      boost::replace_all(s, std::string("L") + name + ";",
                         std::string("L") + name + suffix + ";");
    }
    return s;
  };
  ClassCreator sink_creator(DexType::make_type(with_suffix("LSink;")));
  sink_creator.set_super(type::java_lang_Object());
  sink_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  sink_creator.add_method(
      DexMethod::make_method(
          with_suffix("LSink;.sawEnum:(Ljava/lang/Object;)V"))
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  auto* sink = sink_creator.create();
  auto* noop = assembler::class_from_string(with_suffix(R"(
    (class (public final) "LNoop;" extends "Ljava/lang/Object;"
      (method (public) "LNoop;.sawEnum:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (return-void)))
    )
  )"));
  auto* adapter = assembler::class_from_string(
      with_suffix(R"((class (public final) "LAdapter;" extends ")" +
                  adapter_super + "\"\n" + adapter_methods + ")"));
  auto* relay = assembler::class_from_string(with_suffix(R"(
    (class (public) "LRelay;" extends "Ljava/lang/Object;"
      (method (public static) "LRelay;.relay:(LSink;Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (invoke-interface (v0 v1) "LSink;.sawEnum:(Ljava/lang/Object;)V")
         (return-void)))
    )
  )"));
  for (auto* cls : {noop, adapter}) {
    cls->set_interfaces(DexTypeList::make_type_list({sink->get_type()}));
  }
  Scope scope{sink, noop, adapter, relay};
  for (auto* cls : scope) {
    for (auto* method : cls->get_all_methods()) {
      if (method->get_code() != nullptr) {
        method->get_code()->build_cfg();
      }
    }
  }
  auto override_graph = method_override_graph::build_graph(scope);
  optimize_enums::SummaryMap summaries;
  optimize_enums::calculate_param_summaries(scope, *override_graph, &summaries);
  return summaries;
}

} // namespace

// The `sawEnum` an Adapter runs comes from VendorRoot, which is missing from
// the input and may do anything with its argument, so `relay` lets `o` escape.
// With an Adapter whose own `sawEnum` does nothing, `relay` keeps `o` safe.
TEST_F(OptimizeEnumsTest,
       paramPassedToMethodInheritedFromMissingClassIsUnsafe) {
  using namespace transitive_summaries;
  auto inherited = relay_summaries("Missing", "LVendorRoot;", "");
  EXPECT_FALSE(is_safe(
      inherited, "LRelayMissing;.relay:(LSinkMissing;Ljava/lang/Object;)V", 1));

  auto own = relay_summaries("Own", "Ljava/lang/Object;", R"(
    (method (public) "LAdapter;.sawEnum:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (return-void)))
  )");
  EXPECT_TRUE(
      is_safe(own, "LRelayOwn;.relay:(LSinkOwn;Ljava/lang/Object;)V", 1));
}

// static Object pass(Object o) { return inner(o); }
// static Object inner(Object o) { return o; }
TEST_F(OptimizeEnumsTest, paramReturnedByHelperIsReturned) {
  using namespace transitive_summaries;
  auto summaries = foo_summaries({R"(
    (method (public static) "LFoo;.pass:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (invoke-static (v0) "LFoo;.inner:(Ljava/lang/Object;)Ljava/lang/Object;")
        (move-result-object v1)
        (return-object v1)
      )
    )
  )",
                                  R"(
    (method (public static) "LFoo;.inner:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )"});
  const auto* summary = summaries.get(DexMethod::get_method(
      "LFoo;.pass:(Ljava/lang/Object;)Ljava/lang/Object;"));
  ASSERT_NE(summary, nullptr);
  EXPECT_EQ(summary->returned_param, std::optional<uint16_t>(0));
  EXPECT_TRUE(summary->safe_params.contains(0));
}

// interface Reader { int read(); }  // Bar implements it
// static int probe(Object o) { return ((Reader) o).read(); }  // cast removed
// `probe(Bar.Y)` runs `Bar.read()`; on the boxed Integer the call would throw
// IncompatibleClassChangeError, so the enum is kept.
TEST_F(OptimizeEnumsTest, objectParameterDispatchedOnKeepsEnum) {
  auto store = create_enum_store();
  ClassCreator rc(DexType::make_type("LReader;"));
  rc.set_super(type::java_lang_Object());
  rc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* read =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LReader;.read:()I"));
  read->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true);
  rc.add_method(read);
  auto* reader = rc.create();
  auto* bar = type_class(DexType::get_type("LBar;"));
  bar->set_interfaces(DexTypeList::make_type_list({reader->get_type()}));
  bar->add_method(assembler::method_from_string(R"(
    (method (public) "LBar;.read:()I"
      (
        (load-param-object v0)
        (const v1 7)
        (return v1)
      )
    )
  )"));
  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.probe:(Ljava/lang/Object;)I"
      (
        (load-param-object v0)
        (invoke-interface (v0) "LReader;.read:()I")
        (move-result v1)
        (return v1)
      )
    )
  )"));
  uc.add_method(assembler::method_from_string(R"(
    (method (public static) "LUser;.use:()I"
      (
        (sget-object "LBar;.Y:LBar;")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LUser;.probe:(Ljava/lang/Object;)I")
        (move-result v1)
        (return v1)
      )
    )
  )"));
  store.add_classes({reader, uc.create()});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  optimize_enums::OptimizeEnumsPass pass;
  Json::Value conf_obj;
  conf_obj["OptimizeEnumsPass"]["box_enums_with_interfaces"] = true;
  ConfigFiles conf(conf_obj);
  conf.parse_global_config();
  PassManager manager({&pass}, conf, RedexOptions{});
  manager.run_passes(stores, conf);
  EXPECT_EQ(bar->get_super_class(), type::java_lang_Enum());
}

// -keep,allowobfuscation interface Listener { *; }
// interface Listener { void onEvent(Object event); }
// class Noop implements Listener { public void onEvent(Object event) {} }
// static void pass(Listener l, Object o) { l.onEvent(o); }
// pass(listener, Bar.Y): a `java.lang.reflect.Proxy` may implement the kept
// interface, though its methods may be renamed, and see the boxed constant,
// so Bar is kept.
TEST_F(OptimizeEnumsTest, enumPassedOnToRenamableKeptInterfaceMethodIsKept) {
  auto store = create_enum_store();
  ClassCreator ic(DexType::make_type("LListener;"));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* on_event = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LListener;.onEvent:(Ljava/lang/Object;)V"));
  on_event->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true);
  ic.add_method(on_event);
  auto* listener = ic.create();
  keep_rules::impl::KeepState::set_has_keep(listener, keep_reason::UNKNOWN);
  keep_rules::impl::KeepState::set_allowobfuscation(listener);
  keep_rules::impl::KeepState::set_has_keep(on_event, keep_reason::UNKNOWN);
  keep_rules::impl::KeepState::set_allowobfuscation(on_event);
  auto* noop = assembler::class_from_string(R"(
    (class (public final) "LNoop;" extends "Ljava/lang/Object;"
      (method (public) "LNoop;.onEvent:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (return-void)))
    )
  )");
  noop->set_interfaces(DexTypeList::make_type_list({listener->get_type()}));
  auto* user = assembler::class_from_string(R"(
    (class (public) "LUser;" extends "Ljava/lang/Object;"
      (method (public static) "LUser;.pass:(LListener;Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (invoke-interface (v0 v1) "LListener;.onEvent:(Ljava/lang/Object;)V")
         (return-void)))
      (method (public static) "LUser;.use:(LListener;)V"
        ((load-param-object v0)
         (sget-object "LBar;.Y:LBar;")
         (move-result-pseudo-object v1)
         (invoke-static (v0 v1) "LUser;.pass:(LListener;Ljava/lang/Object;)V")
         (return-void)))
    )
  )");
  DexMethod::get_method("LUser;.use:(LListener;)V")
      ->as_def()
      ->rstate.set_root();
  store.add_classes({listener, noop, user});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
}

// -keep interface Listener
// interface Listener { void onEvent(Object event); }
// class Noop implements Listener { public void onEvent(Object event) {} }
// static void pass(Listener l, Object o) { l.onEvent(o); }
// pass(listener, Bar.Y): a `java.lang.reflect.Proxy` may implement the kept
// interface, though no rule keeps its methods, and see the boxed constant, so
// Bar is kept.
TEST_F(OptimizeEnumsTest, enumPassedOnToMethodOfKeptInterfaceIsKept) {
  auto store = create_enum_store();
  ClassCreator ic(DexType::make_type("LKeptListener;"));
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* on_event = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LKeptListener;.onEvent:(Ljava/lang/Object;)V"));
  on_event->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, true);
  ic.add_method(on_event);
  auto* listener = ic.create();
  keep_rules::impl::KeepState::set_has_keep(listener, keep_reason::UNKNOWN);
  auto* noop = assembler::class_from_string(R"(
    (class (public final) "LKeptNoop;" extends "Ljava/lang/Object;"
      (method (public) "LKeptNoop;.onEvent:(Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (return-void)))
    )
  )");
  noop->set_interfaces(DexTypeList::make_type_list({listener->get_type()}));
  auto* user = assembler::class_from_string(R"(
    (class (public) "LKeptUser;" extends "Ljava/lang/Object;"
      (method (public static) "LKeptUser;.pass:(LKeptListener;Ljava/lang/Object;)V"
        ((load-param-object v0)
         (load-param-object v1)
         (invoke-interface (v0 v1) "LKeptListener;.onEvent:(Ljava/lang/Object;)V")
         (return-void)))
      (method (public static) "LKeptUser;.use:(LKeptListener;)V"
        ((load-param-object v0)
         (sget-object "LBar;.Y:LBar;")
         (move-result-pseudo-object v1)
         (invoke-static (v0 v1) "LKeptUser;.pass:(LKeptListener;Ljava/lang/Object;)V")
         (return-void)))
    )
  )");
  DexMethod::get_method("LKeptUser;.use:(LKeptListener;)V")
      ->as_def()
      ->rstate.set_root();
  store.add_classes({listener, noop, user});
  DexStoresVector stores({std::move(store)});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });
  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  EXPECT_EQ(type_class(DexType::get_type("LBar;"))->get_super_class(),
            type::java_lang_Enum());
}

// static void pass(Object o) { if (o == id(null)) { ... } }
// static Object id(Object o) { return o; }
// In the first round, pass sees no summary for id yet, so id(null) holds no
// object; with id's summary it holds only null. Either way the comparison
// cannot tell what o is, so pass's summary never has to shrink, which
// analyze_scope asserts.
TEST_F(OptimizeEnumsTest, paramComparedWithNullFromHelperIsSafe) {
  using namespace transitive_summaries;
  auto summaries = foo_summaries({R"(
    (method (public static) "LFoo;.pass:(Ljava/lang/Object;)V"
      (
        (load-param-object v0)
        (const v1 0)
        (invoke-static (v1) "LFoo;.id:(Ljava/lang/Object;)Ljava/lang/Object;")
        (move-result-object v2)
        (if-eq v0 v2 :same)
        (:same)
        (return-void)
      )
    )
  )",
                                  R"(
    (method (public static) "LFoo;.id:(Ljava/lang/Object;)Ljava/lang/Object;"
      (
        (load-param-object v0)
        (return-object v0)
      )
    )
  )"});
  EXPECT_TRUE(is_safe(summaries, "LFoo;.pass:(Ljava/lang/Object;)V", 0));
}

class OptimizeEnumsAllocationSourceBlocksTest
    : public OptimizeEnumsTest,
      public ::testing::WithParamInterface<bool> {};

INSTANTIATE_TEST_SUITE_P(SourceBlockFixes,
                         OptimizeEnumsAllocationSourceBlocksTest,
                         ::testing::Bool(),
                         [](const ::testing::TestParamInfo<bool>& info) {
                           return info.param ? "Disabled" : "Enabled";
                         });

// Boxing `Outer`, whose field `d` gets a computed value, keeps `d` in an array
// that a new entry block of `<clinit>` allocates. That block runs exactly when
// the old entry block starts, so it gets that block's counts.
//
//   enum Outer {
//     A(Helper.compute());
//     final double d;
//     Outer(double d) { this.d = d; }
//   }
TEST_P(OptimizeEnumsAllocationSourceBlocksTest,
       storedFieldArraysAllocationGetsClinitEntryCounts) {
  const auto previous = g_redex->disable_violation_fixes;
  ScopeGuard restore{
      [previous]() { g_redex->disable_violation_fixes = previous; }};
  g_redex->disable_violation_fixes = GetParam();
  auto store = create_enum_store();
  add_helper(store, "D", "(const-wide v0 1) (return-wide v0)");
  build_outer(store, "LOuter;.d:D", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ID)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-wide v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-wide v3 v0 "LOuter;.d:D")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((.src_block "LOuter;.<clinit>:()V" 0 (1.0 100.0))
       (invoke-static () "LHelper;.compute:()D")
       (move-result-wide v6)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v6) "LOuter;.<init>:(Ljava/lang/String;ID)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()D"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-wide v0 "LOuter;.d:D")
       (move-result-pseudo-wide v0)
       (return-wide v0)))
  )");
  auto* outer = type_class(DexType::get_type("LOuter;"));
  bool inspected = false;
  run_optimize_enums(
      std::move(store), pass_option("box_enums_with_computed_fields", true),
      [&]() {
        inspected = true;
        ASSERT_EQ(outer->get_super_class(), type::java_lang_Object());
        ASSERT_NE(outer->get_clinit(), nullptr);
        auto& cfg = outer->get_clinit()->get_code()->cfg();
        ASSERT_THAT(outer_sfield_types(), Contains("[D"));
        ASSERT_GT(cfg.blocks().size(), 1u);
        for (auto* block : cfg.blocks()) {
          auto* sb = source_blocks::get_first_source_block(block);
          if (block == cfg.entry_block() && GetParam()) {
            EXPECT_EQ(sb, nullptr) << show(cfg);
            continue;
          }
          ASSERT_NE(sb, nullptr)
              << "B" << block->id() << " has no source block:\n"
              << show(cfg);
          ASSERT_EQ(sb->vals_size, 1u);
          EXPECT_EQ(sb->get_at(0), SourceBlock::Val(1, 100)) << show(cfg);
        }
      });
  EXPECT_TRUE(inspected);
}

// Adds at the start of `block` the source block that profiling would put
// there, with the one value `val`.
void add_source_block(const DexMethod* method,
                      cfg::Block* block,
                      SourceBlock::Val val) {
  block->insert_before(
      block->get_first_insn(),
      std::make_unique<SourceBlock>(DexString::make_string(show(method)), 0,
                                    std::vector<SourceBlock::Val>{val}));
}

enum class ValuesCallSiteProfile { LargeFirst, LargeLast, Absent };

class OptimizeEnumsUtilsSourceBlocksTest
    : public OptimizeEnumsTest,
      public ::testing::WithParamInterface<
          std::tuple<bool, ValuesCallSiteProfile>> {};

INSTANTIATE_TEST_SUITE_P(
    SourceBlockFixes,
    OptimizeEnumsUtilsSourceBlocksTest,
    ::testing::Combine(::testing::Bool(),
                       ::testing::Values(ValuesCallSiteProfile::LargeFirst,
                                         ValuesCallSiteProfile::LargeLast,
                                         ValuesCallSiteProfile::Absent)),
    [](const auto& info) {
      const auto profile = std::get<1>(info.param);
      const char* suffix =
          profile == ValuesCallSiteProfile::Absent       ? "NoCallSiteProfile"
          : profile == ValuesCallSiteProfile::LargeFirst ? "LargeFirst"
                                                         : "LargeLast";
      return std::string(std::get<0>(info.param) ? "Disabled" : "Enabled") +
             suffix;
    });

// `$EnumUtils.values(I)` replaces every call of a boxed enum's `values()` and
// runs once for each time one of those calls runs: each of its blocks adds up
// the calls' counts and takes the largest of their appearance percentages. A
// holder's `<clinit>` runs at most once, when code first reads one of its
// values: it gets the largest counts among the first source blocks of the
// `<clinit>`s of the boxed enums that use them.
//
// Three calls exercise a count of 2^24 plus two counts of 1. Adding the large
// count first can round away both small counts; the result must be the same
// regardless of which call site has the large count. Without source blocks
// at any call site, values(I) gets none even when the app has profile data.
TEST_P(OptimizeEnumsUtilsSourceBlocksTest, enumUtilsMethodsGetSourceBlocks) {
  const auto [disable_violation_fixes, profile] = GetParam();
  const auto previous = g_redex->disable_violation_fixes;
  ScopeGuard restore{
      [previous]() { g_redex->disable_violation_fixes = previous; }};
  g_redex->disable_violation_fixes = disable_violation_fixes;
  g_redex->set_sb_interaction_index({{"ColdStart", 0}});
  const bool has_profile = profile != ValuesCallSiteProfile::Absent;
  const bool large_first = profile == ValuesCallSiteProfile::LargeFirst;
  auto store = create_enum_store();
  auto* bar = type_class(DexType::get_type("LBar;"));
  auto* values = assembler::method_from_string(R"(
    (method (public static) "LBar;.values:()[LBar;"
      (
        (sget-object "LBar;.$VALUES:[LBar;")
        (move-result-pseudo-object v0)
        (invoke-virtual (v0) "[LBar;.clone:()Ljava/lang/Object;")
        (move-result-object v0)
        (check-cast v0 "[LBar;")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )");
  bar->add_method(values);
  values->get_code()->build_cfg();
  auto* bar_clinit = bar->get_clinit();
  add_source_block(bar_clinit, bar_clinit->get_code()->cfg().entry_block(),
                   SourceBlock::Val(1, 100));

  ClassCreator uc(DexType::make_type("LUser;"));
  uc.set_super(type::java_lang_Object());
  uc.set_access(ACC_PUBLIC);
  constexpr float large_count = 16'777'216.0f;
  for (const auto& [name, val] : {
           std::pair{"a", SourceBlock::Val(large_first ? large_count : 1, 50)},
           std::pair{"b", SourceBlock::Val(1, 40)},
           std::pair{"c", SourceBlock::Val(large_first ? 1 : large_count, 30)},
       }) {
    auto* method = assembler::method_from_string(
        std::string("(method (public static) \"LUser;.") + name + R"(:()I"
      (
        (invoke-static () "LBar;.values:()[LBar;")
        (move-result-object v0)
        (array-length v0)
        (move-result-pseudo v1)
        (return v1)
      )
    ))");
    uc.add_method(method);
    method->get_code()->build_cfg();
    if (has_profile) {
      add_source_block(method, method->get_code()->cfg().entry_block(), val);
    }
  }
  auto* user = uc.create();
  store.add_classes({user});

  run_optimize_enums(std::move(store));

  ASSERT_EQ(bar->get_super_class(), type::java_lang_Object());
  auto* holder = type_class(DexType::get_type("Lredex/$EnumUtils;"));
  ASSERT_NE(holder, nullptr);
  auto* utils_values =
      holder->find_method_from_simple_deobfuscated_name("values");
  ASSERT_NE(utils_values, nullptr);
  ASSERT_NE(holder->get_clinit(), nullptr);
  ASSERT_EQ(user->get_dmethods().size(), 3u);
  for (auto* caller : user->get_dmethods()) {
    bool calls_utils_values = false;
    for (const auto& mie : InstructionIterable(caller->get_code())) {
      calls_utils_values |= mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
                            mie.insn->get_method() == utils_values;
    }
    EXPECT_TRUE(calls_utils_values) << show(caller);
  }
  for (const auto& [method, expected] :
       {std::pair{utils_values, SourceBlock::Val(large_count + 2, 50)},
        std::pair{holder->get_clinit(), SourceBlock::Val(1, 100)}}) {
    cfg::ScopedCFG cfg(method->get_code());
    for (auto* block : cfg->blocks()) {
      auto* sb = source_blocks::get_first_source_block(block);
      if (disable_violation_fixes || (method == utils_values && !has_profile)) {
        EXPECT_EQ(sb, nullptr) << show(method) << '\n' << show(*cfg);
        continue;
      }
      ASSERT_NE(sb, nullptr) << "B" << block->id() << " of " << show(method)
                             << " has no source block:\n"
                             << show(*cfg);
      EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
      ASSERT_EQ(sb->vals_size, 1u);
      EXPECT_EQ(sb->get_at(0), expected) << show(*cfg);
    }
  }
}

// A boxed enum whose field values OptimizeEnums keeps in arrays gets a new
// first block in its `<clinit>`; the holder's `<clinit>` still takes the counts
// the enum's `<clinit>` had before the pass added that block.
TEST_F(OptimizeEnumsTest, holderClinitGetsCountsOfEnumWithStoredFields) {
  auto store = create_enum_store();
  add_helper(store, "D", "(const-wide v0 1) (return-wide v0)");
  build_outer(store, "LOuter;.d:D", R"(
    (method (private constructor) "LOuter;.<init>:(Ljava/lang/String;ID)V"
      ((load-param-object v0)
       (load-param-object v1)
       (load-param v2)
       (load-param-wide v3)
       (invoke-direct (v0 v1 v2) "Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V")
       (iput-wide v3 v0 "LOuter;.d:D")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.<clinit>:()V"
      ((.src_block "LOuter;.<clinit>:()V" 0 (1.0 100.0))
       (invoke-static () "LHelper;.compute:()D")
       (move-result-wide v6)
       (const-string "A")
       (move-result-pseudo-object v1)
       (const v2 0)
       (new-instance "LOuter;")
       (move-result-pseudo-object v3)
       (invoke-direct (v3 v1 v2 v6) "LOuter;.<init>:(Ljava/lang/String;ID)V")
       (sput-object v3 "LOuter;.A:LOuter;")
       (const v4 1)
       (new-array v4 "[LOuter;")
       (move-result-pseudo-object v4)
       (aput-object v3 v4 v2)
       (sput-object v4 "LOuter;.$VALUES:[LOuter;")
       (return-void)))
  )",
              R"(
    (method (public static) "LOuter;.read:()D"
      ((sget-object "LOuter;.A:LOuter;")
       (move-result-pseudo-object v0)
       (iget-wide v0 "LOuter;.d:D")
       (move-result-pseudo-wide v0)
       (return-wide v0)))
  )");

  run_optimize_enums(std::move(store),
                     pass_option("box_enums_with_computed_fields", true));

  ASSERT_EQ(type_class(DexType::get_type("LOuter;"))->get_super_class(),
            type::java_lang_Object());
  auto* holder = type_class(DexType::get_type("Lredex/$EnumUtils;"));
  ASSERT_NE(holder, nullptr);
  ASSERT_NE(holder->get_clinit(), nullptr);
  cfg::ScopedCFG cfg(holder->get_clinit()->get_code());
  for (auto* block : cfg->blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << " has no source block:\n"
                           << show(*cfg);
    ASSERT_EQ(sb->vals_size, 1u);
    EXPECT_EQ(sb->get_at(0), SourceBlock::Val(1, 100)) << show(*cfg);
  }
}
