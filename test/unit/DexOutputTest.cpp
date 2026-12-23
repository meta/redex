/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexOutput.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "IODIPlan.h"
#include "IRAssembler.h"
#include "InstructionLowering.h"
#include "MethodProfiles.h"
#include "ProguardMap.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "TypeUtil.h"
#include <algorithm>
#include <fstream>
#include <gtest/gtest.h>
#include <json/reader.h>
#include <json/value.h>
#include <limits>
#include <optional>
#include <sstream>

TEST(DexOutput, checkMethodInstructionSizeLimit) {

  Json::Value json_cfg;
  std::istringstream temp_json(
      "{\"redex\":{\"passes\":[]}, \"instruction_size_bitwidth_limit\": 0}");

  temp_json >> json_cfg;
  json_cfg["instruction_size_bitwidth_limit"] = 16;
  ConfigFiles conf(json_cfg);
  bool described = false;
  EXPECT_NO_THROW(DexOutput::check_method_instruction_size_limit(
      conf, 65536, [&described]() {
        described = true;
        return std::string("method");
      }));
  EXPECT_FALSE(described);
  EXPECT_THROW(DexOutput::check_method_instruction_size_limit(
                   conf,
                   65537,
                   [&described]() {
                     described = true;
                     return std::string("method");
                   }),
               RedexException);
  EXPECT_TRUE(described);
}

TEST(DexOutput, rejectsNegativeSizeWithoutConfiguredLimit) {
  Json::Value json_cfg;
  std::istringstream temp_json(
      "{\"redex\":{\"passes\":[]}, \"instruction_size_bitwidth_limit\": 0}");
  temp_json >> json_cfg;
  ConfigFiles conf(json_cfg);

  bool described = false;
  EXPECT_THROW(DexOutput::check_method_instruction_size_limit(
                   conf,
                   -1,
                   [&described]() {
                     described = true;
                     return std::string("method");
                   }),
               RedexException);
  EXPECT_TRUE(described);
}

namespace {

// With no parameters and a zero start line a program encodes as two uleb128
// header bytes, one byte per line entry, and DBG_END_SEQUENCE.
constexpr size_t kProgramOverhead = 3;

iodi::Plan plan_for(
    const std::vector<uint32_t>& method_sizes,
    const std::vector<uint64_t>& normal_debug_sizes,
    size_t max_inflated_size = iodi::kMaxInflatedSize,
    double program_byte_weight = iodi::kDefaultProgramByteWeight) {
  return iodi::plan_programs(method_sizes, normal_debug_sizes,
                             /*param_size=*/0,
                             /*line_start=*/0,
                             /*requires_iodi_programs=*/true, max_inflated_size,
                             program_byte_weight);
}

// Checks invariants required by the emitter.
void verify_plan(const iodi::Plan& plan,
                 const std::vector<uint32_t>& method_sizes,
                 size_t max_inflated_size = iodi::kMaxInflatedSize) {
  ASSERT_EQ(plan.program_of_method.size(), method_sizes.size());
  ASSERT_LE(plan.first_iodi_index, method_sizes.size());

  std::vector<size_t> users(plan.programs.size(), 0);
  for (size_t i = 0; i < method_sizes.size(); ++i) {
    const auto program_index = plan.program_of_method[i];
    if (i < plan.first_iodi_index || plan.programs.empty()) {
      EXPECT_EQ(program_index, iodi::Plan::kNoProgram) << "method " << i;
      continue;
    }
    ASSERT_LT(program_index, plan.programs.size());
    // A program maps the instruction offsets [0, size) to lines, so it has to
    // be at least as long as every method it serves.
    EXPECT_GE(plan.programs[program_index].size, method_sizes[i])
        << "method " << i;
    users[program_index]++;
  }

  size_t footprint = 0;
  for (size_t i = 0; i < plan.programs.size(); ++i) {
    const auto& program = plan.programs[i];
    // A program nothing points at is dead weight in the dex.
    EXPECT_GT(users[i], 0u) << "program " << i;
    // Inflation is accounted against the methods actually assigned.
    EXPECT_EQ(users[i], program.user_count) << "program " << i;
    const size_t program_footprint = size_t{program.size} * program.user_count;
    // A method above the per-program bound cannot be made to fit, so it gets
    // a program to itself.
    EXPECT_TRUE(program_footprint <= iodi::kMaxBucketInflatedSize ||
                program.user_count == 1)
        << "program " << i;
    footprint += program_footprint;
  }
  EXPECT_EQ(footprint, plan.total_inflated_footprint);
  EXPECT_LE(footprint, max_inflated_size);
}

} // namespace

TEST(IODIPlan, SplitsMethodsThatDoNotShareAProgram) {
  // 5000 * 2 exceeds the per-program bound, so the smaller method cannot be
  // served by the larger method's program.
  const std::vector<uint32_t> method_sizes{5000, 4000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 5000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 4000);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  EXPECT_EQ(plan.program_of_method[0], 0);
  EXPECT_EQ(plan.program_of_method[1], 1);
  EXPECT_EQ(plan.total_inflated_footprint, 9000);
  EXPECT_EQ(plan.total_debug_size, 9000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsEqualSizedProgramsIndependentlyAddressable) {
  // 4000 * 3 exceeds the per-program bound, so two programs of equal size are
  // needed. Each serves its own methods.
  const std::vector<uint32_t> method_sizes{4000, 4000, 4000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 4000);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.programs[1].size, 4000);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  EXPECT_EQ(plan.program_of_method[0], 0);
  EXPECT_EQ(plan.program_of_method[1], 0);
  EXPECT_EQ(plan.program_of_method[2], 1);
  EXPECT_EQ(plan.total_inflated_footprint, 12000);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, GivesAnOversizedMethodItsOwnProgram) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1,
      static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{100000, 100000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].user_count, 1);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, HandsEqualSizedTrailingUsersToTheNextProgram) {
  // Greedy packing gives the 3000-byte program two users, one of which is a
  // 2000-byte method that the 2000-byte program serves just as well. Both
  // groupings emit the same two program sizes, so they cost the same bytes,
  // but the greedy one inflates that method against 3000 instead of 2000.
  const std::vector<uint32_t> method_sizes{3000, 2000, 2000};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000, 20000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 3000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 2000);
  EXPECT_EQ(plan.programs[1].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 7000);
  // Greedy packing would have cost the same bytes for 8000 entries.
  EXPECT_EQ(plan.total_debug_size, 3000 + 2000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsAMethodItCanServeWithinTheAggregateLimit) {
  // 255 oversized methods leave 7,937 entries of aggregate budget. Greedy
  // grouping uses 8,000 for the tail; rebalancing uses 7,000 at the same
  // encoded size, so no method needs exclusion.
  std::vector<uint32_t> method_sizes(
      255, static_cast<uint32_t>(iodi::kMaxBucketInflatedSize) + 1);
  method_sizes.insert(method_sizes.end(), {3000, 2000, 2000});
  const std::vector<uint64_t> normal_debug_sizes(method_sizes.size(), 100000);

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 257);
  EXPECT_EQ(plan.programs[255].size, 3000);
  EXPECT_EQ(plan.programs[255].user_count, 1);
  EXPECT_EQ(plan.programs[256].size, 2000);
  EXPECT_EQ(plan.programs[256].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 255 * 8193 + 7000);
  EXPECT_EQ(
      plan.total_debug_size,
      255 * (8193 + kProgramOverhead) + 3000 + 2000 + 2 * kProgramOverhead);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, RejectsSuffixesThatExceedTheAggregateLimit) {
  // Dropping the first method lets the second absorb both remaining methods,
  // which raises the footprint from 6544 to 7362. The cheaper suffix is
  // therefore the unsafe one, and the plan has to keep the full range.
  const std::vector<uint32_t> method_sizes{2863, 2454, 409, 409};
  const std::vector<uint64_t> normal_debug_sizes{1, 9000, 9000, 9000};
  constexpr size_t kMaxInflatedSize = 7000;

  auto plan = plan_for(method_sizes, normal_debug_sizes, kMaxInflatedSize);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 2863);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.programs[1].size, 409);
  EXPECT_EQ(plan.programs[1].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 6544);
  verify_plan(plan, method_sizes, kMaxInflatedSize);
}

TEST(IODIPlan, ExcludesMethodsThatCostMoreThanTheirDebugInfo) {
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 1);
  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].size, 100);
  EXPECT_EQ(plan.programs[0].user_count, 3);
  EXPECT_EQ(plan.total_inflated_footprint, 300);
  EXPECT_EQ(plan.total_debug_size, 5 + 100 + kProgramOverhead);
  // At the default weight the planner's cost is the bytes it writes.
  EXPECT_DOUBLE_EQ(plan.cost, plan.total_debug_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, KeepsALargeMethodOnIODIWhenProgramBytesWeighLess) {
  // The 8000-unit method needs a program of its own: 8003 bytes against 5
  // bytes of normal debug info. Weighed at 0.0005, those 8003 bytes cost
  // about 4, less than the 5 they replace, so the method stays on IODI.
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};
  constexpr double kWeight = 0.0005;

  auto plan = plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize,
                       kWeight);

  EXPECT_EQ(plan.first_iodi_index, 0);
  ASSERT_EQ(plan.programs.size(), 2);
  EXPECT_EQ(plan.programs[0].size, 8000);
  EXPECT_EQ(plan.programs[0].user_count, 1);
  EXPECT_EQ(plan.programs[1].size, 100);
  EXPECT_EQ(plan.programs[1].user_count, 3);
  EXPECT_EQ(plan.total_debug_size,
            8000 + kProgramOverhead + 100 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(plan.cost, kWeight * plan.total_debug_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, StillExcludesAMethodWhoseWeighedProgramCostsMore) {
  // At 0.001 the same program costs about 8, more than the 5 bytes of normal
  // debug info, so the method keeps its normal debug info.
  const std::vector<uint32_t> method_sizes{8000, 100, 100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5000, 5000, 5000};
  constexpr double kWeight = 0.001;

  auto plan = plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize,
                       kWeight);

  EXPECT_EQ(plan.first_iodi_index, 1);
  EXPECT_EQ(plan.total_debug_size, 5 + 100 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(plan.cost, 5 + kWeight * (100 + kProgramOverhead));
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, LowerWeightsMoveMoreLargeMethodsOntoIODI) {
  // Mid-sized methods whose programs serve few users, as in apps whose large
  // methods cannot share. Plans that keep the first k methods on normal debug
  // info cost, for weight w:
  //   k = 2: 300 + 400 + 203 w    k = 1: 300 + 1503 w    k = 0: 3206 w
  // (the 3000-unit program also serves the 1500-unit method at k = 0).
  const std::vector<uint32_t> method_sizes{3000, 1500, 200, 200};
  const std::vector<uint64_t> normal_debug_sizes{300, 400, 500, 500};

  auto as_written = plan_for(method_sizes, normal_debug_sizes);
  EXPECT_EQ(as_written.first_iodi_index, 2);
  EXPECT_EQ(as_written.total_debug_size, 300 + 400 + 200 + kProgramOverhead);
  EXPECT_DOUBLE_EQ(as_written.cost, as_written.total_debug_size);
  verify_plan(as_written, method_sizes);

  auto quarter =
      plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize, 0.25);
  EXPECT_EQ(quarter.first_iodi_index, 1);
  ASSERT_EQ(quarter.programs.size(), 1);
  EXPECT_EQ(quarter.programs[0].size, 1500);
  EXPECT_EQ(quarter.programs[0].user_count, 3);
  EXPECT_DOUBLE_EQ(quarter.cost, 300 + 0.25 * (1500 + kProgramOverhead));
  verify_plan(quarter, method_sizes);

  auto tenth =
      plan_for(method_sizes, normal_debug_sizes, iodi::kMaxInflatedSize, 0.1);
  EXPECT_EQ(tenth.first_iodi_index, 0);
  EXPECT_EQ(tenth.total_debug_size,
            3000 + kProgramOverhead + 200 + kProgramOverhead);
  verify_plan(tenth, method_sizes);
}

TEST(IODIPlan, KeepsTheAggregateLimitWhenProgramsAreFree) {
  // Programs cost nothing at weight 0, yet the full range inflates past the
  // limit, so the largest method still falls back to normal debug info.
  const std::vector<uint32_t> method_sizes{6000, 2000, 2000};
  const std::vector<uint64_t> normal_debug_sizes{9000, 9000, 9000};
  constexpr size_t kMaxInflatedSize = 7000;

  auto plan = plan_for(method_sizes, normal_debug_sizes, kMaxInflatedSize,
                       /*program_byte_weight=*/0);

  EXPECT_EQ(plan.first_iodi_index, 1);
  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].user_count, 2);
  EXPECT_EQ(plan.total_inflated_footprint, 4000);
  EXPECT_DOUBLE_EQ(plan.cost, 9000);
  verify_plan(plan, method_sizes, kMaxInflatedSize);
}

TEST(IODIPlan, RejectsNegativeOrNonFiniteWeights) {
  const std::vector<uint32_t> method_sizes{100};
  const std::vector<uint64_t> normal_debug_sizes{50};

  for (double weight : {-0.5, std::numeric_limits<double>::infinity(),
                        std::numeric_limits<double>::quiet_NaN()}) {
    EXPECT_THROW(plan_for(method_sizes, normal_debug_sizes,
                          iodi::kMaxInflatedSize, weight),
                 RedexException)
        << weight;
  }
}

TEST(IODIPlan, OptsOutWhenProgramsCostMoreThanNormalDebugInfo) {
  const std::vector<uint32_t> method_sizes{100, 100};
  const std::vector<uint64_t> normal_debug_sizes{5, 5};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 2);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_inflated_footprint, 0);
  EXPECT_EQ(plan.total_debug_size, 10);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, CostsTheEncodedProgramHeader) {
  // A layered program starts at line 1 << 28, whose uleb128 takes 5 bytes, and
  // carries one byte for each of the two absent parameter names.
  const std::vector<uint32_t> method_sizes{100, 100};
  const std::vector<uint64_t> normal_debug_sizes{20000, 20000};

  auto plan = iodi::plan_programs(method_sizes, normal_debug_sizes,
                                  /*param_size=*/2,
                                  /*line_start=*/1u << 28,
                                  /*requires_iodi_programs=*/true);

  ASSERT_EQ(plan.programs.size(), 1);
  EXPECT_EQ(plan.programs[0].encoded_size, 5 + 1 + 2 + 100 + 1);
  EXPECT_EQ(plan.total_debug_size, plan.programs[0].encoded_size);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, DoesNotFilterWhenNoProgramIsEmitted) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{7};

  auto plan = iodi::plan_programs(method_sizes, normal_debug_sizes,
                                  /*param_size=*/0,
                                  /*line_start=*/0,
                                  /*requires_iodi_programs=*/false);

  EXPECT_EQ(plan.first_iodi_index, 0);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_inflated_footprint, 0);
  EXPECT_EQ(plan.total_debug_size, 0);
  verify_plan(plan, method_sizes);
}

TEST(IODIPlan, ExhaustedCandidatesFallBackToNormalDebugInfo) {
  const std::vector<uint32_t> method_sizes{
      static_cast<uint32_t>(iodi::kMaxInflatedSize) + 1};
  const std::vector<uint64_t> normal_debug_sizes{7};

  auto plan = plan_for(method_sizes, normal_debug_sizes);

  EXPECT_EQ(plan.first_iodi_index, 1);
  EXPECT_TRUE(plan.programs.empty());
  EXPECT_EQ(plan.total_debug_size, 7);
  verify_plan(plan, method_sizes);
}

class ClassRenameMapTest : public RedexTest {
 protected:
  // Applies the names from the optional input map `map_text`, as
  // `redex-all` does, then returns the class rename map of `classes`. A
  // stale entry is on disk beforehand, so the comparison catches a writer
  // that appends instead of replacing.
  static std::string write_map(const Scope& classes,
                               const std::optional<std::string>& map_text,
                               bool use_new_rename_map = false) {
    auto temp = redex::make_tmp_dir("class-rename-map-%%%%-%%%%");
    redex::create_directories(temp.path + "/meta");
    Json::Value json(Json::objectValue);
    if (map_text) {
      const auto map_path = temp.path + "/mapping.txt";
      std::ofstream(map_path) << *map_text;
      json["proguard_map"] = map_path;
      json["use_new_rename_map"] = use_new_rename_map;
    }
    ConfigFiles config(json, temp.path);
    const auto filename = config.metafile("redex-class-rename-map.txt");
    std::ofstream(filename) << "com.foo.Stale -> com.foo.Stale:\n";
    apply_deobfuscated_names({classes}, config.get_proguard_map());
    write_class_rename_map(config, classes);
    std::ifstream input(filename, std::ios::binary);
    std::ostringstream bytes;
    bytes << input.rdbuf();
    return bytes.str();
  }

  // A class with an `int x` field and a `void run()` method.
  static DexClass* make_class(const std::string& name) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_field(
        DexField::make_field(name + ".x:I")->make_concrete(ACC_PUBLIC));
    auto* method = DexMethod::make_method(name + ".run:()V")
                       ->make_concrete(ACC_PUBLIC, true);
    method->set_code(assembler::ircode_from_string(
        "((load-param-object v0) (return-void))"));
    creator.add_method(method);
    return creator.create();
  }
};

// The stale map is gone, and the classes appear in the given order. The class
// that the ProGuard map names (`p.a`) gets that map's entry, with its `14:14`
// line range. The other class keeps its dex name on both sides, and its
// generated `run()` line has no range.
TEST_F(ClassRenameMapTest, CopiesProguardEntriesAndWritesTheOthers) {
  auto* unmapped = make_class("Lcom/foo/Synthetic;");
  auto* mapped = make_class("Lp/a;");
  const std::string entry =
      "com.foo.Greeter -> p.a:\n"
      "    int count -> x\n"
      "    14:14:void run() -> run\n";

  EXPECT_EQ(write_map({unmapped, mapped}, "# compiler: R8\n" + entry),
            "com.foo.Synthetic -> com.foo.Synthetic:\n"
            "    int x -> x\n"
            "    void run() -> run\n" +
                entry);
}

// Without a ProGuard map file there is no entry to copy. A map in Redex's own
// format still gives `com.foo.Orig -> p.b:`; with no input map, the entry is
// `p.b -> p.b:`.
TEST_F(ClassRenameMapTest, WritesEveryClassWithoutAProguardMapFile) {
  auto* cls = make_class("Lp/b;");

  EXPECT_EQ(write_map({cls}, std::nullopt),
            "p.b -> p.b:\n"
            "    int x -> x\n"
            "    void run() -> run\n");
  EXPECT_EQ(write_map({cls}, "type Lcom/foo/Orig; -> Lp/b;\n",
                      /* use_new_rename_map */ true),
            "com.foo.Orig -> p.b:\n"
            "    int x -> x\n"
            "    void run() -> run\n");
}

class ColdstartStringsTest : public RedexTest {
 public:
  void SetUp() override {
    g_redex->set_sb_interaction_index({{"Other", 0}, {"ColdStart", 1}});
  }
};

// `blocks` is not in the method profile, so only its blocks count: the one
// whose ColdStart value is positive and appears in at least the default 10% of
// the samples, not the one below that cut-off nor the one that is hot only in
// another interaction. `profiled` meets the cut-off and `rare` does not.
// Methods are visited in class order, so `blocks` comes first. The literals of
// cold-start code come before the type name `profiled` references first. A
// field or method ref brings its class, its type or proto types, and its name.
TEST_F(ColdstartStringsTest, PutsColdStartStringsFirstInReferenceOrder) {
  ClassCreator creator(DexType::make_type("LColdStrings;"));
  creator.set_super(type::java_lang_Object());
  auto make = [&](const std::string& name, const std::string& body) {
    auto* method = DexMethod::make_method("LColdStrings;." + name)
                       ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(assembler::ircode_from_string(body));
    creator.add_method(method);
    return method;
  };
  make("blocks:(Z)V", R"(
    (
      (load-param v1)
      (.src_block "LColdStrings;.blocks:(Z)V" 0 (1.0 50.0) (1.0 50.0))
      (if-eqz v1 :rare)
      (.src_block "LColdStrings;.blocks:(Z)V" 1 (0.0 0.0) (1.0 50.0))
      (const-string "b_hot")
      (move-result-pseudo-object v0)
      (return-void)
      (:rare)
      (.src_block "LColdStrings;.blocks:(Z)V" 2 (1.0 50.0) (1.0 5.0))
      (const-string "b_rare")
      (move-result-pseudo-object v0)
      (if-eqz v1 :cold)
      (.src_block "LColdStrings;.blocks:(Z)V" 3 (0.0 0.0) (0.0 0.0))
      (return-void)
      (:cold)
      (.src_block "LColdStrings;.blocks:(Z)V" 4 (1.0 50.0) (0.0 0.0))
      (const-string "b_cold")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  auto* profiled = make("profiled:()V", R"(
    (
      (new-instance "LColdName;")
      (move-result-pseudo-object v1)
      (const-string "p_second")
      (move-result-pseudo-object v0)
      (const-string "p_first")
      (move-result-pseudo-object v0)
      (sget-object "LColdCallee;.field:Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (invoke-static () "LColdCallee;.callee:()I")
      (return-void)
    )
  )");
  auto* rare = make("rare:()V", R"(
    (
      (const-string "rare")
      (move-result-pseudo-object v0)
      (return-void)
    )
  )");
  DexClasses classes{creator.create()};

  ConfigFiles config{Json::Value(Json::objectValue)};
  config.parse_global_config();
  method_profiles::Stats profiled_stats;
  profiled_stats.appear_percent = 50;
  method_profiles::Stats rare_stats;
  rare_stats.appear_percent = 5;
  config.get_method_profiles() = method_profiles::MethodProfiles::initialize(
      method_profiles::COLD_START,
      {{profiled, profiled_stats}, {rare, rare_stats}});

  // Dex output sees the code lowered to dex instructions.
  for (auto* m : classes[0]->get_dmethods()) {
    instruction_lowering::lower(m);
  }
  GatheredTypes gtypes(&classes);
  gtypes.set_config(&config);
  auto order = gtypes.get_coldstart_strings_first_emitlist();

  std::vector<const DexString*> expected_prefix{
      DexString::get_string("b_hot"),
      DexString::get_string("p_second"),
      DexString::get_string("p_first"),
      DexString::get_string("LColdName;"),
      DexString::get_string("LColdCallee;"),
      DexString::get_string("Ljava/lang/String;"),
      DexString::get_string("field"),
      DexString::get_string("I"),
      DexString::get_string("callee")};
  ASSERT_GE(order.size(), expected_prefix.size());
  EXPECT_EQ(std::vector<const DexString*>(
                order.begin(), order.begin() + expected_prefix.size()),
            expected_prefix);
  EXPECT_TRUE(std::is_sorted(order.begin() + expected_prefix.size(),
                             order.end(), compare_dexstrings));
  for (const auto* s : {"b_rare", "b_cold", "rare"}) {
    EXPECT_NE(std::find(order.begin() + expected_prefix.size(), order.end(),
                        DexString::get_string(s)),
              order.end())
        << s;
  }
}
