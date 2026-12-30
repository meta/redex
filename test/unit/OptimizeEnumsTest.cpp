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

#include <algorithm>
#include <mutex>
#include <set>
#include <string>
#include <tuple>
#include <vector>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "DexCallSite.h"
#include "EnumClinitAnalysis.h"
#include "EnumConfig.h"
#include "EnumUpcastAnalysis.h"
#include "IRAssembler.h"
#include "KotlinNullCheckMethods.h"
#include "OptimizeEnums.h"
#include "OptimizeEnumsUnsafeType.h"
#include "PassManager.h"
#include "RedexOptions.h"
#include "RedexTest.h"
#include "RemoveNullcheckStringArg.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "TypeUtil.h"
#include "Walkers.h"

using namespace testing;

class OptimizeEnumsTest : public RedexTest {};

optimize_enums::ParamSummary get_summary(const std::string& s_expr) {
  auto* method = assembler::method_from_string(s_expr);
  method->get_code()->build_cfg();
  return optimize_enums::calculate_param_summary(method,
                                                 type::java_lang_Object());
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
DexStore create_enum_store() {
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
  ec.set_super(type::java_lang_Object());
  ec.set_access(ACC_PUBLIC);
  auto* enums = ec.create();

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
  ic.set_super(type::java_lang_Object());
  ic.set_access(ACC_PUBLIC);
  auto* ints = ic.create();

  ClassCreator oc(type::java_lang_Object());
  oc.add_method(assembler::method_from_string(R"(
    (method (public) "Ljava/lang/Object;.getClass:()Ljava/lang/Class;"
      (
        (load-param-object v0)
        (const v1 0)
        (return v1)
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
  auto* VALUES =
      dynamic_cast<DexField*>(DexField::make_field("LBar;.$VALUES:[LBar;"));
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
  cc.add_method(assembler::method_from_string(R"(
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
  )"));
  auto* bar = cc.create();

  for (auto* m : bar->get_all_methods()) {
    m->get_code()->build_cfg();
  }

  auto store = DexStore("classes");
  store.add_classes({bar, ints, enums, objs});
  return store;
}

TEST_F(OptimizeEnumsTest, analyzeRConstMembers) {
  DexStoresVector stores({create_enum_store()});
  auto scope = build_class_scope(stores);
  auto* bar = scope[0];

  optimize_enums::OptimizeEnumsPass pass;
  PassManager manager({&pass});
  optimize_enums::Config config(100, false, false, {});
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
    optimize_enums::Config config(100, false, false, {});
    config.candidate_enums.insert(bar_type);

    std::mutex reasons_mutex;
    std::set<optimize_enums::UnsafeType> bar_reasons;
    auto reject_fn = [&](const DexType* type, optimize_enums::UnsafeType u) {
      if (type != bar_type) {
        return;
      }
      std::lock_guard<std::mutex> lock(reasons_mutex);
      bar_reasons.insert(u);
    };

    optimize_enums::reject_unsafe_enums(scope, &config, reject_fn);

    EXPECT_EQ(bar_reasons, kExpectedReasons) << "iteration " << iteration;
    // The enum is rejected -- outcome is unchanged by the determinism fix.
    EXPECT_EQ(config.candidate_enums.count_unsafe(bar_type), 0u)
        << "iteration " << iteration;
  }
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

  DexStoresVector stores({std::move(store)});
  run_optimize_enums(stores);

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
  for (auto* m : cls->get_all_methods()) {
    m->get_code()->build_cfg();
  }
  return cls;
}

// Ordinals of an enum with N constants must be exactly 0..N-1. An ordinal of
// N is out of range and must reject the enum.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsOrdinalEqualToConstantCount) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LOrdinalTooLarge;", 2);
  auto attributes =
      optimize_enums::analyze_enum_clinit(cls, /*support_kt_19_enum_entries*/
                                          false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// A negative ordinal is out of range too and must reject the enum rather than
// abort Redex.
TEST_F(OptimizeEnumsTest, clinitAnalysisRejectsNegativeOrdinal) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LNegativeOrdinal;", -1);
  auto attributes =
      optimize_enums::analyze_enum_clinit(cls, /*support_kt_19_enum_entries*/
                                          false);
  EXPECT_TRUE(attributes.m_constants_map.empty());
}

// The same clinit with in-range ordinals is accepted, so the rejections above
// come from the ordinals alone.
TEST_F(OptimizeEnumsTest, clinitAnalysisAcceptsConsecutiveOrdinals) {
  auto store = create_enum_store();
  auto* cls = create_two_constant_enum("LConsecutiveOrdinals;", 1);
  auto attributes =
      optimize_enums::analyze_enum_clinit(cls, /*support_kt_19_enum_entries*/
                                          false);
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
  auto attributes =
      optimize_enums::analyze_enum_clinit(cls, /*support_kt_19_enum_entries*/
                                          false);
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
  auto attributes =
      optimize_enums::analyze_enum_clinit(cls, /*support_kt_19_enum_entries*/
                                          false);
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
    const auto attributes = optimize_enums::analyze_enum_clinit(cls, false);
    EXPECT_TRUE(attributes.m_constants_map.empty());
    EXPECT_EQ(show(ctor->get_code()->cfg()), before);
  }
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

} // namespace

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

// The code of an in-APK Kotlin null check marked `no_optimizations` may not be
// what runs, so it gets no summary at all.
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
// argument on to the original check. Kotlin specifies what both do, so their
// code in the APK does not decide whether the argument escapes.
TEST_F(OptimizeEnumsTest, inApkNullCheckBehindRedexWrapperLetsEnumBeBoxed) {
  EXPECT_TRUE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ false, kCheckNotNullParameter,
      /* wrap_null_checks */ true));
}

// A wrapper does what the null check it calls does, so it is no more trusted
// than one marked `no_optimizations`.
TEST_F(OptimizeEnumsTest,
       noOptimizationsInApkNullCheckBehindRedexWrapperKeepsEnum) {
  EXPECT_FALSE(bar_boxed_through_in_apk_null_check(
      kNullCheckBody, /* no_optimizations */ true, kCheckNotNullParameter,
      /* wrap_null_checks */ true));
}

// An unknown helper of the same shape is summarized from its code alone, so
// one that lets its argument escape keeps the enum.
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
