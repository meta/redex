/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "SourceBlocks.h"
#include "Debug.h"
#include "SourceBlocksViolations.h"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <regex>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include <gtest/gtest.h>

#include "ControlFlow.h"
#include "CppUtil.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexStore.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "Inliner.h"
#include "MetricsSink.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlockConsistencyCheck.h"

using namespace cfg;
using namespace source_blocks;

class SourceBlocksTest : public RedexTest {
 public:
  void SetUp() override { g_redex->set_sb_interaction_index({{"Fake", 0}}); }

  static DexMethod* create_method(const std::string& class_name = "LFoo",
                                  const std::string& code = "((return-void))") {
    // Create a totally new class.
    size_t c = s_counter.fetch_add(1);
    std::string name = class_name + std::to_string(c) + ";";
    ClassCreator cc{DexType::make_type(name)};
    cc.set_super(type::java_lang_Object());

    // Empty code isn't really legal. But it does not matter for us.
    auto* m = DexMethod::make_method(name + ".bar:()V")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                  assembler::ircode_from_string(code), false);
    m->set_deobfuscated_name(show(m));
    cc.add_method(m);

    cc.create();

    return m;
  }

  static std::string get_blocks_as_txt(const std::vector<Block*>& l) {
    std::ostringstream oss;
    bool first = true;
    for (auto* block : l) {
      if (first) {
        first = false;
      } else {
        oss << "\n";
      }
      oss << "B" << block->id() << ":";
      auto vec = gather_source_blocks(block);
      for (auto* sb : vec) {
        oss << " " << show(sb->src) << "@" << sb->id;
        if (sb->vals_size > 0) {
          oss << "(";
          bool first_val = true;
          for (size_t i = 0; i < sb->vals_size; i++) {
            const auto& val = sb->get_at(i);
            if (!first_val) {
              oss << "|";
            }
            first_val = false;
            if (val) {
              oss << val->val << ":" << val->appear100;
            } else {
              oss << "x";
            }
          }
          oss << ")";
        }
      }
    }
    return remove_count(oss.str());
  }

  static std::string remove_count(const std::string& str) {
    // NOLINTNEXTLINE
    std::regex re("L[A-Z][a-z]*\\([0-9][0-9]*\\);", std::regex::basic);
    std::string res = str;
    for (size_t i = 0; i != 100; ++i) {
      std::smatch match;
      // NOLINTNEXTLINE
      if (!std::regex_search(res, match, re)) {
        break;
      }
      size_t pos = match.position(1);
      size_t length = match.length(1);
      res.replace(pos, length, "");
    }
    return res;
  }

  static void strip_source_blocks(ControlFlowGraph& cfg) {
    for (auto* b : cfg.blocks()) {
      auto it = b->begin();
      while (it != b->end()) {
        if (it->type == MFLOW_SOURCE_BLOCK) {
          it = b->remove_mie(it);
          continue;
        }
        ++it;
      }
    }
  }

  static std::string replace_all(std::string in,
                                 const std::string& txt_in,
                                 const std::string& txt_out) {
    for (;;) {
      size_t pos = in.find(txt_in);
      if (pos == std::string::npos) {
        break;
      }
      in.replace(pos, txt_in.size(), txt_out);
    }
    return in;
  }

  static std::vector<source_blocks::ProfileData> single_profile(
      const std::string& p) {
    return std::vector<ProfileData>{std::make_pair(p, std::nullopt)};
  }

  // Returns the caller's source blocks as text after inlining `bar` once with
  // the supplied profiles. The copy still contains the callee's recursive call.
  static std::string inline_bar_into_foo(
      const std::vector<ProfileData>& foo_profile,
      const std::vector<ProfileData>& bar_profile) {
    auto* foo_method = create_method("LFoo");
    auto* bar_method = create_method("LBar");

    constexpr const char* kCode = R"(
      (
        (const v0 0)
        (if-eqz v0 :true)
        (goto :end)

        (:true)
        (invoke-static () "LBarX;.bar:()V")

        (:end)
        (return-void)
      )
    )";

    foo_method->set_code(assembler::ircode_from_string(
        replace_all(kCode, "LBarX;", show(bar_method->get_class()))));
    foo_method->get_code()->build_cfg();
    auto& foo_cfg = foo_method->get_code()->cfg();
    EXPECT_TRUE(insert_source_blocks(foo_method, &foo_cfg, foo_profile,
                                     /*serialize=*/true)
                    .profile_success);

    bar_method->set_code(assembler::ircode_from_string(
        replace_all(kCode, "LBarX;", show(bar_method->get_class()))));
    bar_method->get_code()->build_cfg();
    auto& bar_cfg = bar_method->get_code()->cfg();
    EXPECT_TRUE(insert_source_blocks(bar_method, &bar_cfg, bar_profile,
                                     /*serialize=*/true)
                    .profile_success);

    IRInstruction* invoke_insn = nullptr;
    for (auto& mie : cfg::InstructionIterable(foo_cfg)) {
      if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
        invoke_insn = mie.insn;
        break;
      }
    }
    EXPECT_NE(invoke_insn, nullptr);
    if (invoke_insn == nullptr) {
      return "";
    }
    EXPECT_TRUE(inliner::inline_with_cfg(foo_method, bar_method, invoke_insn,
                                         /* needs_receiver_cast */ nullptr,
                                         /* needs_init_class */ nullptr, 1));
    return get_blocks_as_txt(foo_cfg.blocks());
  }

 private:
  static std::atomic<size_t> s_counter;
};
std::atomic<size_t> SourceBlocksTest::s_counter{0};

// The shared count-cutoff helpers underpin both the inliner's hot-callsite
// lever and the ArtProfileWriter NeverInline veto (rank), and the outliner's
// block_count_hot_coverage (mass); these tests pin their numeric core.
TEST_F(SourceBlocksTest, rank_cutoff_for_percentile) {
  const float kInf = std::numeric_limits<float>::infinity();
  // percentile >= 100 selects nothing (+inf); <= 0 selects all (-inf); empty ->
  // +inf.
  {
    std::vector<float> v{1, 2, 3, 4};
    EXPECT_EQ(rank_cutoff_for_percentile(v, 100), kInf);
  }
  {
    std::vector<float> v{1, 2, 3, 4};
    EXPECT_EQ(rank_cutoff_for_percentile(v, 0), -kInf);
  }
  {
    std::vector<float> v;
    EXPECT_EQ(rank_cutoff_for_percentile(v, 50), kInf);
  }
  // p95 = hottest 5%... here p75 = hottest 25% of {1,2,3,4}: idx =
  // floor(0.75*4) = 3 -> sorted[3] = 4.
  {
    std::vector<float> v{4, 1, 3, 2};
    EXPECT_FLOAT_EQ(rank_cutoff_for_percentile(v, 75), 4.0f);
  }
  // p50 = hottest 50%: idx = floor(0.5*4) = 2 -> sorted[2] = 3.
  {
    std::vector<float> v{4, 1, 3, 2};
    EXPECT_FLOAT_EQ(rank_cutoff_for_percentile(v, 50), 3.0f);
  }
  // Single element: any in-range percentile -> that element (idx clamps to 0).
  {
    std::vector<float> v{7};
    EXPECT_FLOAT_EQ(rank_cutoff_for_percentile(v, 50), 7.0f);
  }
}

TEST_F(SourceBlocksTest, mass_coverage_cutoff) {
  // vals 100,10,1,1,1 (mass 113). At 0.9 the target is 101.7: 100 alone is
  // short, +10 reaches 110 -> gate 10 (only val > 10 stays protected).
  {
    std::vector<float> v{1, 100, 1, 10, 1};
    EXPECT_FLOAT_EQ(mass_coverage_cutoff(v, 0.9f), 10.0f);
  }
  // coverage >= 1 -> protect every covered block -> gate 0.
  {
    std::vector<float> v{1, 10, 100};
    EXPECT_FLOAT_EQ(mass_coverage_cutoff(v, 1.0f), 0.0f);
  }
  // coverage <= 0 -> protect nothing -> gate = max val.
  {
    std::vector<float> v{1, 10, 100};
    EXPECT_FLOAT_EQ(mass_coverage_cutoff(v, 0.0f), 100.0f);
  }
  // empty distribution -> gate 0.
  {
    std::vector<float> v;
    EXPECT_FLOAT_EQ(mass_coverage_cutoff(v, 0.5f), 0.0f);
  }
}

TEST_F(SourceBlocksTest, max_val_over_interactions) {
  // No source block -> nullopt.
  EXPECT_FALSE(max_val_over_interactions(nullptr).has_value());
  // Max over ALL interaction slots, not just slot 0.
  using Val = SourceBlock::Val;
  SourceBlock sb(nullptr, 0, {Val(1, 1), Val(5, 1), Val(3, 1)});
  auto m = max_val_over_interactions(&sb);
  ASSERT_TRUE(m.has_value());
  EXPECT_FLOAT_EQ(*m, 5.0f);
}

TEST_F(SourceBlocksTest, fill_source_block_entry_values_sets_primary_values) {
  ClassCreator cc{DexType::make_type("LFillSourceBlocksTest;")};
  cc.set_super(type::java_lang_Object());
  auto* method = DexMethod::make_method("LFillSourceBlocksTest;.bar:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                     assembler::ircode_from_string(
                                         R"((
                    (.src_block "LFillSourceBlocksTest;.bar:()V" 0 (0.7 60))
                    (return-void)
                  ))"),
                                     false);
  method->set_deobfuscated_name(show(method));
  cc.add_method(method);
  cc.create();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  auto* sb = get_first_source_block(cfg.entry_block());
  ASSERT_NE(sb, nullptr);
  sb->next = std::make_unique<SourceBlock>(
      sb->src, 1, std::vector<SourceBlock::Val>{SourceBlock::Val(5, 50)});

  fill_source_block_entry_values(cfg, SourceBlock::Val(0, 0));

  sb->foreach_val([](auto& val) {
    ASSERT_TRUE(static_cast<bool>(val));
    EXPECT_FLOAT_EQ(val->val, 0.0f);
    EXPECT_FLOAT_EQ(val->appear100, 0.0f);
  });
  ASSERT_NE(sb->next, nullptr);
  sb->next->foreach_val([](auto& val) {
    ASSERT_TRUE(static_cast<bool>(val));
    EXPECT_FLOAT_EQ(val->val, 5.0f);
    EXPECT_FLOAT_EQ(val->appear100, 50.0f);
  });
}

TEST_F(SourceBlocksTest, minimal_serialize) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);

  auto res = insert_source_blocks(method, &cfg, {},
                                  /*serialize=*/true);

  EXPECT_EQ(res.block_count, 1u);
  EXPECT_EQ(res.serialized, "(0)");
}

TEST_F(SourceBlocksTest, visit_in_order_rec_vs_iter) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  struct Recorder {
    struct Event {
      const Block* block_start{nullptr};
      const Block* block_end{nullptr};
      const Block* const edge_src{nullptr};
      const Edge* edge{nullptr};
      Event(const Block* block_start,
            const Block* block_end,
            const Block* edge_src,
            const Edge* edge)
          : block_start(block_start),
            block_end(block_end),
            edge_src(edge_src),
            edge(edge) {}

      bool operator==(const Event& other) const {
        return block_start == other.block_start &&
               block_end == other.block_end && edge_src == other.edge_src &&
               edge == other.edge;
      }

      std::string to_string() const {
        if (block_start != nullptr) {
          return "S" + std::to_string(block_start->id());
        }
        if (block_end != nullptr) {
          return "E" + std::to_string(block_end->id());
        }
        redex_assert(edge_src != nullptr && edge != nullptr);
        return "e" + std::to_string(edge_src->id()) + "-" +
               std::to_string(edge->type()) + "-" +
               std::to_string(edge->target()->id());
      }
    };

    std::vector<Event> events;

    void block_start(const Block* b) {
      events.emplace_back(b, nullptr, nullptr, nullptr);
    }
    void block_end(const Block* b) {
      events.emplace_back(nullptr, b, nullptr, nullptr);
    }
    void edge(const Block* src, const Edge* e) {
      events.emplace_back(nullptr, nullptr, src, e);
    }

    bool operator==(const Recorder& other) const {
      return events == other.events;
    }

    std::string to_string() const {
      return "[" + [&]() {
        std::string tmp;
        for (const auto& e : events) {
          tmp += e.to_string() + ",";
        }
        return tmp;
      }() + "]";
    }
  };

  Recorder recursive;
  impl::visit_in_order_rec(
      &cfg, [&recursive](auto b) { recursive.block_start(b); },
      [&recursive](auto b, auto e) { recursive.edge(b, e); },
      [&recursive](auto b) { recursive.block_end(b); });

  Recorder iterative;
  impl::visit_in_order(
      &cfg, [&iterative](auto b) { iterative.block_start(b); },
      [&iterative](auto b, auto e) { iterative.edge(b, e); },
      [&iterative](auto b) { iterative.block_end(b); });

  EXPECT_EQ(recursive, iterative)
      << "Recursive: "
      << recursive.to_string() + "\nIterative: " + iterative.to_string();
}

TEST_F(SourceBlocksTest, complex_serialize) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto res = insert_source_blocks(method, &cfg, {},
                                  /*serialize=*/true);

  EXPECT_EQ(res.block_count, 5u);
  EXPECT_EQ(res.serialized, "(0 g(1 g(2) t(3 g)) b(4 g))");
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), R"(B0: LFoo;.bar:()V@0
B1: LFoo;.bar:()V@1
B2: LFoo;.bar:()V@4
B3: LFoo;.bar:()V@2
B4: LFoo;.bar:()V@3)");
}

TEST_F(SourceBlocksTest, complex_deserialize) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto profile = single_profile(
      "(0.1:0.5 g(0.2:0.4 g(0.3:0.3) t(0.4:0.2 g)) b(0.5:0.1 g))");

  auto res = insert_source_blocks(method, &cfg, profile,
                                  /*serialize=*/true);

  EXPECT_EQ(res.block_count, 5u);
  EXPECT_EQ(res.serialized, "(0 g(1 g(2) t(3 g)) b(4 g))");
  EXPECT_TRUE(res.profile_success);
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}),
            R"(B0: LFoo;.bar:()V@0(0.1:0.5)
B1: LFoo;.bar:()V@1(0.2:0.4)
B2: LFoo;.bar:()V@4(0.5:0.1)
B3: LFoo;.bar:()V@2(0.3:0.3)
B4: LFoo;.bar:()V@3(0.4:0.2))");
}

TEST_F(SourceBlocksTest, complex_deserialize_global_default) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto profile = single_profile(
      "(0.1:0.5 g(0.2:0.4 g(0.3:0.3) t(0.4:0.2 g)) b(0.5:0.1 g))");

  auto res = insert_custom_source_blocks(&method->get_deobfuscated_name(), &cfg,
                                         profile,
                                         /*serialize=*/true,
                                         /*insert_after_excs=*/false,
                                         /*enable_fuzzing=*/false);

  EXPECT_EQ(res.block_count, 5u);
  EXPECT_EQ(res.serialized, "(0 g(1 g(2) t(3 g)) b(4 g))");
  EXPECT_TRUE(res.profile_success);
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}),
            R"(B0: LFoo;.bar:()V@0(1:100)
B1: LFoo;.bar:()V@1(1:100)
B2: LFoo;.bar:()V@4(1:100)
B3: LFoo;.bar:()V@2(1:100)
B4: LFoo;.bar:()V@3(1:100))");
}

// `appear100` is a percentage of runs, so the global default must read as hot
// under every `block_appear100_threshold` (0-100), not only those up to 1.
TEST_F(SourceBlocksTest, global_default_is_hot_under_any_appear100_threshold) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);

  auto profile = single_profile("(0:0 g(0:0 g(0:0)) b(0:0 g))");
  insert_custom_source_blocks(&method->get_deobfuscated_name(), &cfg, profile,
                              /*serialize=*/false,
                              /*insert_after_excs=*/false,
                              /*enable_fuzzing=*/false);
  adjust_block_hits_with_appear100_threshold(&cfg, 100);

  for (auto* block : {b, b1, b2, b3}) {
    EXPECT_TRUE(is_hot(block, 100)) << get_blocks_as_txt({block});
  }
}

// With `disable_violation_fixes` set, the global default keeps `appear100` 1,
// so a `block_appear100_threshold` of 50 zeroes every block, as before the fix.
TEST_F(SourceBlocksTest, global_default_with_disable_violation_fixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];
  auto* b1 = cfg.create_block();
  cfg.add_edge(b, b1, EDGE_GOTO);

  auto profile = single_profile("(0:0 g(0:0))");
  insert_custom_source_blocks(&method->get_deobfuscated_name(), &cfg, profile,
                              /*serialize=*/false,
                              /*insert_after_excs=*/false,
                              /*enable_fuzzing=*/false);
  EXPECT_EQ(get_blocks_as_txt({b, b1}), R"(B0: LFoo;.bar:()V@0(1:1)
B1: LFoo;.bar:()V@1(1:1))");
  adjust_block_hits_with_appear100_threshold(&cfg, 50);
  EXPECT_EQ(get_blocks_as_txt({b, b1}), R"(B0: LFoo;.bar:()V@0(0:1)
B1: LFoo;.bar:()V@1(0:1))");
}

// Fuzzing visits every block of the method and gives each one a value.
TEST_F(SourceBlocksTest, fuzzing_fills_every_block) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  auto* b = cfg.blocks()[0];
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);

  insert_custom_source_blocks(&method->get_deobfuscated_name(), &cfg,
                              {SourceBlock::Val::none()},
                              /*serialize=*/false,
                              /*insert_after_excs=*/false,
                              /*enable_fuzzing=*/true);

  for (auto* block : {b, b1, b2, b3}) {
    auto* sb = get_first_source_block(block);
    ASSERT_NE(sb, nullptr);
    auto val = sb->get_val(0);
    ASSERT_TRUE(val);
    EXPECT_TRUE(*val == 0.0f || *val == 1.0f) << "B" << block->id();
  }
}

// Fuzzed hot methods get an appear100 drawn from the whole percentage range
// [0, 100], so an appear100 threshold such as InsertSourceBlocks'
// `block_appear100_threshold` keeps some of them hot.
TEST_F(SourceBlocksTest, fuzzing_appear100_is_a_percentage) {
  constexpr size_t kMethods = 50;
  constexpr int32_t kThreshold = 50;
  size_t hot_methods = 0;
  size_t hot_at_threshold = 0;
  for (size_t i = 0; i < kMethods; ++i) {
    auto* method = create_method();
    method->get_code()->build_cfg();
    auto& cfg = method->get_code()->cfg();

    insert_custom_source_blocks(&method->get_deobfuscated_name(), &cfg,
                                {SourceBlock::Val::none()},
                                /*serialize=*/false,
                                /*insert_after_excs=*/false,
                                /*enable_fuzzing=*/true);

    auto* sb = get_first_source_block(cfg.entry_block());
    ASSERT_NE(sb, nullptr);
    auto appear100 = sb->get_appear100(0);
    ASSERT_TRUE(appear100);
    EXPECT_GE(*appear100, 0.0f);
    EXPECT_LE(*appear100, 100.0f);
    if (!is_hot(cfg.entry_block())) {
      continue;
    }
    ++hot_methods;

    adjust_block_hits_with_appear100_threshold(&cfg, kThreshold);
    if (is_hot(cfg.entry_block())) {
      EXPECT_GE(*appear100, static_cast<float>(kThreshold));
      ++hot_at_threshold;
    }
  }
  ASSERT_GT(hot_methods, 0u);
  EXPECT_GT(hot_at_threshold, 0u);
  EXPECT_LT(hot_at_threshold, hot_methods);
}

TEST_F(SourceBlocksTest, complex_deserialize_default) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto profile = std::vector<ProfileData>{SourceBlock::Val(123, 456)};

  auto res = insert_source_blocks(method, &cfg, profile,
                                  /*serialize=*/true);

  EXPECT_EQ(res.block_count, 5u);
  EXPECT_EQ(res.serialized, "(0 g(1 g(2) t(3 g)) b(4 g))");
  EXPECT_TRUE(res.profile_success);
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}),
            R"(B0: LFoo;.bar:()V@0(123:456)
B1: LFoo;.bar:()V@1(123:456)
B2: LFoo;.bar:()V@4(123:456)
B3: LFoo;.bar:()V@2(123:456)
B4: LFoo;.bar:()V@3(123:456))");
}

TEST_F(SourceBlocksTest, complex_deserialize_failure) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  const std::string kSerializedExp = R"(B0: LFoo;.bar:()V@0(x)
B1: LFoo;.bar:()V@1(x)
B2: LFoo;.bar:()V@4(x)
B3: LFoo;.bar:()V@2(x)
B4: LFoo;.bar:()V@3(x))";

  // Change the profiles a bit so they should not match.
  {
    auto profile = single_profile(
        "(0.1:0.0 b(0.2:0.0 g(0.3:0.0) t(0.4:0.0 g)) b(0.5:0.0 g))");
    auto res = insert_source_blocks(method, &cfg, profile,
                                    /*serialize=*/true);
    EXPECT_FALSE(res.profile_success);
    EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), kSerializedExp);
    strip_source_blocks(cfg);
  }

  {
    auto profile = single_profile(
        "(0.1:0.0 g(0.2:0.0 t(0.3:0.0) t(0.4:0.0 g)) b(0.5:0.0 g))");
    auto res = insert_source_blocks(method, &cfg, profile,
                                    /*serialize=*/true);
    EXPECT_FALSE(res.profile_success);
    EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), kSerializedExp);
    strip_source_blocks(cfg);
  }

  {
    auto profile =
        single_profile("(0.1:0.0 g(0.2:0.0 g(0.3:0.0)) b(0.5:0.0 g))");
    auto res = insert_source_blocks(method, &cfg, profile,
                                    /*serialize=*/true);
    EXPECT_FALSE(res.profile_success);
    EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), kSerializedExp);
    strip_source_blocks(cfg);
  }

  {
    auto profile =
        single_profile("(0.1:0.0 g(0.2:0.0 g(0.3:0.0) t(0.4:0.0 g)))");
    auto res = insert_source_blocks(method, &cfg, profile,
                                    /*serialize=*/true);
    EXPECT_FALSE(res.profile_success);
    EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), kSerializedExp);
    strip_source_blocks(cfg);
  }

  // We want the exception message, not the abort line.
  auto extract_exc_msg = [](const std::exception& e) {
    std::string s(e.what());
    auto idx = s.find('\n');
    if (idx == std::string::npos) {
      return s;
    }
    return s.substr(idx + 1);
  };

  // Nothing parseable as float (and not 'x').
  {
    auto profile = single_profile("(hello:world g(0.2 g(0.3) t(0.4 g)))");
    try {
      insert_source_blocks(method, &cfg, profile, /*serialize=*/true);
      ADD_FAILURE() << "Expected exception.";
    } catch (const std::exception&) {
      // This is not ours, but from std::stof. Message is not well-specified, I
      // think.
    }
  }
  // Not fully parseable as float (and not 'x').
  {
    auto profile = single_profile("(0hello:world g(0.2 g(0.3) t(0.4 g)))");
    try {
      insert_source_blocks(method, &cfg, profile, /*serialize=*/true);
      ADD_FAILURE() << "Expected exception.";
    } catch (const std::exception& e) {
      EXPECT_EQ(extract_exc_msg(e),
                "Did not find separating ':' in 0hello:world");
    }
  }
  // Missing appear100.
  {
    auto profile = single_profile("(0.1 g(0.2 g(0.3) t(0.4 g)))");
    try {
      insert_source_blocks(method, &cfg, profile, /*serialize=*/true);
      ADD_FAILURE() << "Expected exception.";
    } catch (const std::exception& e) {
      EXPECT_EQ(extract_exc_msg(e), "Could not find separator of 0.1");
    }
  }
  // Wrong character.
  {
    auto profile = single_profile("(0.1/0.0 g(0.2/0 g(0.3/0) t(0.4/0 g)))");
    try {
      insert_source_blocks(method, &cfg, profile, /*serialize=*/true);
      ADD_FAILURE() << "Expected exception.";
    } catch (const std::exception& e) {
      EXPECT_EQ(extract_exc_msg(e), "Did not find separating ':' in 0.1/0.0");
    }
  }
  // Not a float in appear.
  {
    auto profile = single_profile("(0:0world g(0.2 g(0.3) t(0.4 g)))");
    try {
      insert_source_blocks(method, &cfg, profile, /*serialize=*/true);
      ADD_FAILURE() << "Expected exception.";
    } catch (const std::exception& e) {
      EXPECT_EQ(extract_exc_msg(e),
                "Could not parse second part of 0:0world as float");
    }
  }
}

TEST_F(SourceBlocksTest, complex_deserialize_failure_error_val) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  const std::string kSerializedExp = R"(B0: LFoo;.bar:()V@0(123:456)
B1: LFoo;.bar:()V@1(123:456)
B2: LFoo;.bar:()V@4(123:456)
B3: LFoo;.bar:()V@2(123:456)
B4: LFoo;.bar:()V@3(123:456))";

  auto profile = std::vector<ProfileData>{std::make_pair(
      std::string("(0.1:0.0 b(0.2:0.0 g(0.3:0.0) t(0.4:0.0 g)) b(0.5:0.0 g))"),
      SourceBlock::Val(123, 456))};
  auto res = insert_source_blocks(method, &cfg, profile,
                                  /*serialize=*/true);
  EXPECT_FALSE(res.profile_success);
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}), kSerializedExp);
}

TEST_F(SourceBlocksTest, inline_normalization) {
  // Values of LBar; should be halved.
  EXPECT_EQ(
      inline_bar_into_foo(single_profile("(1.0:0.1 g(0.6:0.2) b(0.5:0.3 g))"),
                          single_profile("(1:0.1 g(0.4:0.2) b(0.2:0.3 g))")),
      R"(B0: LFoo;.bar:()V@0(1:0.1)
B2: LFoo;.bar:()V@2(0.5:0.3)
B3: LFoo;.bar:()V@1(0.6:0.2)
B4: LBar;.bar:()V@0(0.5:0.1)
B5: LBar;.bar:()V@2(0.1:0.3)
B6: LBar;.bar:()V@1(0.2:0.2))");
}

// The kChainAndDom magnitude check compares a block against its immediate
// dominator, guarded on the block's sole inflow BEING that dominator. The
// guard reads `state.dom_block`, which the walk must set to whichever
// dominator supplied the SourceBlock it compares against.
//
// The existing integ fixture (IDomBlockCounting.idom) is a single top-level
// if/else, so its arms' immediate dominator IS the entry block -- the one case
// the walk always handled. This pins the ordinary case: an inner `if` whose
// branch block is NOT the entry. B3 below has exactly one predecessor, the
// inner branch block that dominates it, and runs twice as often, which cannot
// happen and must be reported.
TEST_F(SourceBlocksTest, chain_and_dom_magnitude_fires_below_entry_block) {
  auto* method = create_method("LChainDom");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LChainDom;.bar:()V" 0 (1.0 1.0))
      (if-eqz v0 :end)

      (.src_block "LChainDom;.bar:()V" 1 (1.0 1.0))
      (if-eqz v0 :end)

      (.src_block "LChainDom;.bar:()V" 2 (2.0 1.0))
      (const v1 0)

      (:end)
      (.src_block "LChainDom;.bar:()V" 3 (1.0 1.0))
      (return-void)
    )
  )"));
  method->get_code()->build_cfg();

  auto violations = source_blocks::compute(
      source_blocks::ViolationsHelper::Violation::kChainAndDom,
      method->get_code()->cfg());
  EXPECT_EQ(violations, 1u);
}

// Counts are floats, so two source blocks of one block that both say "ran 3
// times" can differ in the last bit: 3.0000002f is the float right above 3.0f.
// Within a block, that is no violation in either order. A real difference is
// one.
TEST_F(SourceBlocksTest, chain_and_dom_ignores_float_noise_within_block) {
  auto count = [&](const std::string& first, const std::string& second) {
    auto* method = create_method("LChainNoise");
    method->set_code(assembler::ircode_from_string(R"(
      (
        (load-param v0)
        (.src_block "LChainNoise;.bar:()V" 0 ()" + first +
                                                   R"( 1.0))
        (const v1 0)
        (.src_block "LChainNoise;.bar:()V" 1 ()" + second +
                                                   R"( 1.0))
        (return-void)
      )
    )"));
    method->get_code()->build_cfg();
    return source_blocks::compute(
        source_blocks::ViolationsHelper::Violation::kChainAndDom,
        method->get_code()->cfg());
  };
  EXPECT_EQ(count("3.0", "3.0000002"), 0u);
  EXPECT_EQ(count("3.0000002", "3.0"), 0u);
  EXPECT_EQ(count("3.0", "3.1"), 1u);
  EXPECT_EQ(count("3.1", "3.0"), 1u);
  EXPECT_EQ(count("0.0", "3.0"), 1u);
}

// The successors of a block that ran 3 times ran 1 + 2 times in exact
// arithmetic, but the block's count can come out a float ulp above their sum.
// That is no violation. Successors that ran fewer times than the block are
// one.
TEST_F(SourceBlocksTest, hot_all_children_cold_ignores_float_noise) {
  auto count = [&](const std::string& head, const std::string& second) {
    auto* method = create_method("LChildrenNoise");
    method->set_code(assembler::ircode_from_string(R"(
      (
        (load-param v0)
        (.src_block "LChildrenNoise;.bar:()V" 0 ()" +
                                                   head + R"( 1.0))
        (if-eqz v0 :second)

        (.src_block "LChildrenNoise;.bar:()V" 1 (1.0 1.0))
        (return-void)

        (:second)
        (.src_block "LChildrenNoise;.bar:()V" 2 ()" +
                                                   second + R"( 1.0))
        (return-void)
      )
    )"));
    method->get_code()->build_cfg();
    return source_blocks::compute(
        source_blocks::ViolationsHelper::Violation::KHotAllChildrenCold,
        method->get_code()->cfg());
  };
  EXPECT_EQ(count("3.0000002", "2.0"), 0u);
  EXPECT_EQ(count("3.0", "2.0"), 0u);
  EXPECT_EQ(count("3.0", "1.5"), 1u);
}

// The call can throw, so the source block before it does not cover the
// `return-void` after it. A source block between the two covers it.
TEST_F(SourceBlocksTest, uncovered_throw_delineated_blocks_counts_segments) {
  auto count = [](const std::string& code) {
    auto* method = create_method("LThrowSegments");
    method->set_code(assembler::ircode_from_string(code));
    method->get_code()->build_cfg();
    return source_blocks::compute(
        ViolationsHelper::Violation::kUncoveredThrowDelineatedBlocks,
        method->get_code()->cfg());
  };
  EXPECT_EQ(count(R"(
    (
      (.src_block "LThrowSegments;.bar:()V" 0 (1.0 1.0))
      (invoke-static () "LThrowSegments;.baz:()V")
      (return-void)
    )
  )"),
            1u);
  EXPECT_EQ(count(R"(
    (
      (.src_block "LThrowSegments;.bar:()V" 0 (1.0 1.0))
      (invoke-static () "LThrowSegments;.baz:()V")
      (.src_block "LThrowSegments;.bar:()V" 1 (1.0 1.0))
      (return-void)
    )
  )"),
            0u);
  // In a try region the call ends its block, so the `return-void` after it is
  // in the next block, which has its own source block, and the end of the
  // call's block has no code to cover. Neither does a move-result, which
  // belongs to the instruction before it.
  EXPECT_EQ(count(R"(
    (
      (.src_block "LThrowSegments;.bar:()V" 0 (1.0 1.0))
      (.try_start a)
      (invoke-static () "LThrowSegments;.baz:()V")
      (.src_block "LThrowSegments;.bar:()V" 3 (1.0 1.0))
      (const-class "LThrowSegments;")
      (move-result-pseudo-object v0)
      (.try_end a)
      (.src_block "LThrowSegments;.bar:()V" 1 (1.0 1.0))
      (return-void)
      (.catch (a))
      (.src_block "LThrowSegments;.bar:()V" 2 (1.0 1.0))
      (return-void)
    )
  )"),
            0u);
}

// Instrumented builds chain consecutive source blocks. The invoke may throw,
// so SB1 may run less often than SB0, but nothing separates SB2 from SB1: hot
// SB1 followed by cold SB2 is a violation inside the chain, and the only one
// here. The violation printout must mark what the counter counts.
TEST_F(SourceBlocksTest, chain_and_dom_printout_marks_chain_after_throw) {
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);

  auto* method = create_method("LChainThrow");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (.src_block "LChainThrow;.bar:()V" 0 (2.0 1.0))
      (invoke-static () "LChainThrow;.callee:()V")
      (.src_block "LChainThrow;.bar:()V" 1 (1.0 1.0))
      (.src_block "LChainThrow;.bar:()V" 2 (0.0 1.0))
      (return-void)
    )
  )"));
  auto* code = method->get_code();
  code->build_cfg();

  const SourceBlock* chain_head = nullptr;
  for (const auto& mie : *code->cfg().entry_block()) {
    if (mie.type == MFLOW_SOURCE_BLOCK && mie.src_block->id == 1) {
      chain_head = mie.src_block.get();
    }
  }
  ASSERT_NE(chain_head, nullptr);
  ASSERT_NE(chain_head->next, nullptr);
  EXPECT_EQ(compute(ViolationsHelper::Violation::kChainAndDom, code->cfg()),
            1u);
  code->clear_cfg();

  ::Scope scope{type_class(method->get_class())};
  ViolationsHelper::Params params;
  params.kinds = {ViolationsHelper::Violation::kChainAndDom};
  params.to_vis = {show(method)};
  ViolationsHelper vh(params, scope);

  testing::internal::CaptureStderr();
  vh.process(nullptr);
  auto printout = testing::internal::GetCapturedStderr();
  EXPECT_NE(printout.find(" !!! IN_CHAIN 1\n"), std::string::npos) << printout;
}

// The whole-CFG scale is a SHARE of the dominated block's executions, so it is
// at most 1. A dominating value larger than the dominated one -- incomplete
// tracking, or a denominator pinned to a positive-magnitude floor -- must not
// inflate the scaled body.
TEST_F(SourceBlocksTest, normalize_cfg_clamps_factor_at_one) {
  auto* bar_method = create_method("LBar");

  constexpr const char* kCode = R"(
    (
      (const v0 0)
      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return-void)
    )
  )";

  bar_method->set_code(assembler::ircode_from_string(kCode));
  bar_method->get_code()->build_cfg();
  auto& bar_cfg = bar_method->get_code()->cfg();
  auto bar_profile = single_profile("(1:0.1 g(0.4:0.2) b(0.2:0.3 g))");
  auto res = insert_source_blocks(bar_method, &bar_cfg, bar_profile,
                                  /*serialize=*/true);
  EXPECT_TRUE(res.profile_success);

  const auto before = get_blocks_as_txt(bar_cfg.blocks());

  // Entry reads 1.0, so an unclamped factor would be 1000 and every block in
  // the CFG would be multiplied by it. No callee percentage exceeds the 0.3%
  // ceiling, so the cap leaves all percentages unchanged.
  const auto* s = DexString::make_string("dominating");
  SourceBlock dominating(
      s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(1000, 0.3)});
  source_blocks::normalize::normalize(bar_cfg, &dominating,
                                      /*interactions=*/1);

  EXPECT_EQ(get_blocks_as_txt(bar_cfg.blocks()), before);
}

// With counts, a callee whose entry count is below the callsite's is raised by
// the factor, but no block above the callsite's count. Here the entry reads
// 0.001 against a callsite of 5, a factor of 5000: the block at 1.0 stops at 5
TEST_F(SourceBlocksTest, normalize_cfg_raises_to_the_callsite_with_counts) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto* bar_method = create_method("LBar");
  bar_method->set_code(assembler::ircode_from_string(R"(
    (
      (.src_block "LBar;.bar:()V" 0 (0.001 1.0))
      (const v0 0)
      (if-eqz v0 :true)
      (.src_block "LBar;.bar:()V" 1 (0.0005 1.0))
      (const v1 2)
      (goto :end)

      (:true)
      (.src_block "LBar;.bar:()V" 2 (1.0 1.0))
      (const v1 1)

      (:end)
      (.src_block "LBar;.bar:()V" 3 (0.001 1.0))
      (return-void)
    )
  )"));
  bar_method->get_code()->build_cfg();
  auto& bar_cfg = bar_method->get_code()->cfg();

  const auto* s = DexString::make_string("dominating");
  SourceBlock dominating(s, 0,
                         std::vector<SourceBlock::Val>{SourceBlock::Val(5, 1)});
  source_blocks::normalize::normalize(bar_cfg, &dominating,
                                      /*interactions=*/1);

  std::map<uint32_t, float> vals;
  for (auto* b : bar_cfg.blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(b)) {
      vals[sb->id] = sb->get_val(0).value_or(-1.0f);
    }
  }
  EXPECT_FLOAT_EQ(vals.at(0), 5.0f);
  EXPECT_FLOAT_EQ(vals.at(1), 2.5f);
  EXPECT_FLOAT_EQ(vals.at(2), 5.0f);
  EXPECT_FLOAT_EQ(vals.at(3), 5.0f);
}

// The percentage cap still applies when `preserve_count_integrity` raises a
// positive count toward the call site's count. Here the entry count rises from
// 0.001 to 5, a factor of 5000. The call site's 30% cap applies even to the
// block whose count stays 0: that block's percentage drops from 70% to 30%. The
// block at 20% keeps its appear100 while its count rises to 5.
TEST_F(SourceBlocksTest,
       normalize_cfg_bounds_appear100_when_raising_with_counts) {
  g_redex->preserve_count_integrity = true;
  ScopeGuard restore{[]() { g_redex->preserve_count_integrity = false; }};
  auto* bar_method = create_method("LBar");
  bar_method->set_code(assembler::ircode_from_string(R"(
    (
      (.src_block "LBar;.bar:()V" 0 (0.001 90))
      (const v0 0)
      (if-eqz v0 :true)
      (.src_block "LBar;.bar:()V" 1 (0.0005 50))
      (const v1 2)
      (goto :end)

      (:true)
      (.src_block "LBar;.bar:()V" 2 (0 70))
      (const v1 1)

      (:end)
      (.src_block "LBar;.bar:()V" 3 (0.001 20))
      (return-void)
    )
  )"));
  bar_method->get_code()->build_cfg();
  auto& bar_cfg = bar_method->get_code()->cfg();

  const auto* s = DexString::make_string("dominating");
  SourceBlock dominating(
      s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(5, 30)});
  source_blocks::normalize::normalize(bar_cfg, &dominating,
                                      /*interactions=*/1);

  std::map<uint32_t, SourceBlock::Val> vals;
  for (auto* b : bar_cfg.blocks()) {
    for (auto* sb : source_blocks::gather_source_blocks(b)) {
      vals.emplace(sb->id, sb->get_at(0));
    }
  }
  ASSERT_EQ(vals.size(), 4u);
  EXPECT_FLOAT_EQ(vals.at(0)->val, 5.0f);
  EXPECT_EQ(vals.at(0)->appear100, 30.0f);
  EXPECT_FLOAT_EQ(vals.at(1)->val, 2.5f);
  EXPECT_EQ(vals.at(1)->appear100, 30.0f);
  EXPECT_EQ(vals.at(2)->val, 0.0f);
  EXPECT_EQ(vals.at(2)->appear100, 30.0f);
  EXPECT_FLOAT_EQ(vals.at(3)->val, 5.0f);
  EXPECT_EQ(vals.at(3)->appear100, 20.0f);
}

// A bound of 0 sets a positive count to 0 even when the block's appear100 is
// already 0 (interaction 4). Without a bound, the helper changes nothing. An
// unknown value stays unknown.
TEST_F(SourceBlocksTest, bound_appear100_lowers_appear100_to_the_bound) {
  using Val = SourceBlock::Val;
  const auto* s = DexString::make_string("bounded");
  SourceBlock sb(s, 0,
                 std::vector<Val>{Val(3, 80), Val(3, 20), Val(3, 40),
                                  Val(3, 80), Val(3, 0), Val(3, 80),
                                  Val::none()});
  source_blocks::bound_appear100(&sb, 0, 40.0f);
  source_blocks::bound_appear100(&sb, 1, 40.0f);
  source_blocks::bound_appear100(&sb, 2, 40.0f);
  source_blocks::bound_appear100(&sb, 3, 0.0f);
  source_blocks::bound_appear100(&sb, 4, 0.0f);
  source_blocks::bound_appear100(&sb, 5, std::nullopt);
  source_blocks::bound_appear100(&sb, 6, 40.0f);
  source_blocks::bound_appear100(&sb, 7, 40.0f);

  ASSERT_EQ(sb.vals_size, 7u);
  std::vector<Val> vals;
  for (size_t i = 0; i != sb.vals_size; ++i) {
    vals.push_back(sb.get_at(i));
  }
  EXPECT_EQ(vals,
            (std::vector<Val>{Val(3, 40), Val(3, 20), Val(3, 40), Val(0, 0),
                              Val(0, 0), Val(3, 80), Val::none()}));
}

// The call site records `(1 0)`. Despite the positive call-site count, the 0%
// ceiling makes every known copied pair `(0 0)`. The copied entry drops from
// 100% to 0%. Even the branch already at 0% loses its count of 0.5.
TEST_F(SourceBlocksTest, inline_normalization_behind_a_callsite_in_no_run) {
  EXPECT_EQ(inline_bar_into_foo(single_profile("(1.0:100 g(0.1:60) b(1:0 g))"),
                                single_profile("(1:100 g(0.5:0) b(0.5:40 g))")),
            R"(B0: LFoo;.bar:()V@0(1:100)
B2: LFoo;.bar:()V@2(1:0)
B3: LFoo;.bar:()V@1(0.1:60)
B4: LBar;.bar:()V@0(0:0)
B5: LBar;.bar:()V@2(0:0)
B6: LBar;.bar:()V@1(0:0))");
}

namespace {

// The value of a join at (4 80) after `scale_source_blocks`, when its four
// predecessors ran once each, with the given appearances, in this order.
SourceBlock::Val scaled_join_after_arms(
    const std::vector<std::string>& appearances) {
  std::string arms;
  for (size_t i = 0; i < appearances.size(); ++i) {
    arms += "(:arm" + std::to_string(i) + " " + std::to_string(i) + ")\n" +
            "(.src_block \"LFoo;.bar:(I)V\" " + std::to_string(i + 2) + " (1 " +
            appearances[i] + "))\n" +
            "(invoke-static () \"LFoo;.f:()V\")\n(goto :join)\n";
  }
  auto code = assembler::ircode_from_string(
      R"((
        (load-param v0)
        (.src_block "LFoo;.bar:(I)V" 0 (4 100))
        (switch v0 (:arm0 :arm1 :arm2 :arm3))
        (.src_block "LFoo;.bar:(I)V" 1 (0 0))
        (return-void)
      )" +
      arms + R"(
        (:join)
        (.src_block "LFoo;.bar:(I)V" 6 (4 80))
        (return-void)
      ))");
  code->build_cfg();
  auto& cfg = code->cfg();
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb != nullptr && sb->id == 6) {
      always_assert(b->preds().size() == appearances.size());
      source_blocks::scale_source_blocks(b);
      return sb->get_at(0);
    }
  }
  not_reached();
}

} // namespace

// A join's appearance bound is the sum of its predecessors' appearances,
// summed in ascending order, so it does not depend on the order of the
// predecessors. Summed in their order in float, 79.5 + 0.1 + 0.2 + 0.2 reads
// 79.999992 when 79.5 comes first and 80 otherwise, and 80 is a hotness
// threshold. The second set sums, in ascending order in double, to the float
// just below 80, whichever order its predecessors come in.
TEST_F(SourceBlocksTest, scale_source_blocks_sum_ignores_predecessor_order) {
  auto value = scaled_join_after_arms({"79.5", "0.1", "0.2", "0.2"});
  ASSERT_TRUE(value);
  EXPECT_EQ(value->val, 4);
  EXPECT_EQ(value->appear100, 80);
  auto reversed = scaled_join_after_arms({"0.2", "0.2", "0.1", "79.5"});
  ASSERT_TRUE(reversed);
  EXPECT_EQ(reversed->appear100, 80);

  const std::vector<std::string> tiny{"79.999992370605", "3.6954879760742e-6",
                                      "5.9604637669963e-8",
                                      "5.9604637669963e-8"};
  auto forward = scaled_join_after_arms(tiny);
  auto backward = scaled_join_after_arms({tiny.rbegin(), tiny.rend()});
  ASSERT_TRUE(forward);
  ASSERT_TRUE(backward);
  EXPECT_EQ(forward->appear100, std::nextafter(80.0f, 0.0f));
  EXPECT_EQ(backward->appear100, forward->appear100);
}

namespace {

// The values of a join's source block, initially `join`, after
// `scale_source_blocks`, when it is reached from two arms whose source blocks
// have the values `arm1` and `arm2`. A non-empty `arm1_tail` gives the first
// arm a second source block, after its call, with those values.
std::vector<SourceBlock::Val> scaled_join_after_two_arms(
    const std::string& arm1,
    const std::string& arm2,
    const std::string& join,
    const std::string& arm1_tail = "") {
  const std::string tail =
      arm1_tail.empty()
          ? ""
          : R"((.src_block "LFoo;.bar:(I)V" 4 )" + arm1_tail + ")";
  auto code = assembler::ircode_from_string(
      R"((
        (load-param v0)
        (.src_block "LFoo;.bar:(I)V" 0 (1 100) (1 100))
        (if-eqz v0 :arm2)
        (.src_block "LFoo;.bar:(I)V" 1 )" +
      arm1 + R"()
        (invoke-static () "LFoo;.f:()V")
        )" +
      tail + R"(
        (goto :join)
        (:arm2)
        (.src_block "LFoo;.bar:(I)V" 2 )" +
      arm2 + R"()
        (invoke-static () "LFoo;.g:()V")
        (goto :join)
        (:join)
        (.src_block "LFoo;.bar:(I)V" 3 )" +
      join + R"()
        (return-void)
      ))");
  code->build_cfg();
  auto& cfg = code->cfg();
  for (auto* b : cfg.blocks()) {
    auto* sb = source_blocks::get_first_source_block(b);
    if (sb != nullptr && sb->id == 3) {
      always_assert_log(b->preds().size() == 2, "%s", SHOW(cfg));
      source_blocks::scale_source_blocks(b);
      std::vector<SourceBlock::Val> vals;
      for (size_t i = 0; i != sb->vals_size; ++i) {
        vals.push_back(sb->get_at(i));
      }
      return vals;
    }
  }
  not_reached();
}

} // namespace

// Known values bound a join by the sum of its predecessors, per interaction.
TEST_F(SourceBlocksTest, scale_source_blocks_bounds_by_known_preds) {
  auto vals = scaled_join_after_two_arms("(1 30) (0 0)", "(2 20) (0 0)",
                                         "(5 100) (5 100)");
  ASSERT_EQ(vals.size(), 2u);
  EXPECT_EQ(vals[0], SourceBlock::Val(3, 50));
  EXPECT_EQ(vals[1], SourceBlock::Val(0, 0));
}

// A predecessor whose value is unknown in an interaction may hand control to
// the join any number of times there, so that interaction keeps its value
// rather than becoming cold. The other interaction is still bounded.
TEST_F(SourceBlocksTest,
       scale_source_blocks_keeps_interaction_with_unknown_pred) {
  auto vals =
      scaled_join_after_two_arms("(0 0) (0 0)", "(0 0) ()", "(5 100) (5 100)");
  ASSERT_EQ(vals.size(), 2u);
  EXPECT_EQ(vals[0], SourceBlock::Val(0, 0));
  EXPECT_EQ(vals[1], SourceBlock::Val(5, 100));
}

// A predecessor's source block after its call is unknown in both
// interactions. In the first, the predecessor's entry is known cold, so it
// hands control to the join at most 0 times there: the join is bounded by the
// other arm alone. In the second, the other arm is unknown, so the join keeps
// its value.
TEST_F(SourceBlocksTest, scale_source_blocks_bounds_by_last_known_value) {
  auto vals = scaled_join_after_two_arms("(0 0) (1 10)", "(1 20) ()",
                                         "(5 100) (5 100)", "() ()");
  ASSERT_EQ(vals.size(), 2u);
  EXPECT_EQ(vals[0], SourceBlock::Val(1, 20));
  EXPECT_EQ(vals[1], SourceBlock::Val(5, 100));
}

// A predecessor's last known value is its bound, not a larger earlier one.
TEST_F(SourceBlocksTest, scale_source_blocks_reads_last_source_block_first) {
  auto vals =
      scaled_join_after_two_arms("(3 30)", "(1 20)", "(5 100)", "(1 10)");
  ASSERT_EQ(vals.size(), 1u);
  EXPECT_EQ(vals[0], SourceBlock::Val(2, 30));
}

// A predecessor with fewer values than the join has no value for the
// interactions past its end, as if they were unknown.
TEST_F(SourceBlocksTest,
       scale_source_blocks_keeps_interaction_past_short_pred) {
  auto vals =
      scaled_join_after_two_arms("(0 0) (0 0)", "(0 0)", "(5 100) (5 100)");
  ASSERT_EQ(vals.size(), 2u);
  EXPECT_EQ(vals[0], SourceBlock::Val(0, 0));
  EXPECT_EQ(vals[1], SourceBlock::Val(5, 100));
}

// A bound is no estimate of a value that is unknown: it stays unknown.
TEST_F(SourceBlocksTest, scale_source_blocks_keeps_unknown_value_unknown) {
  auto vals =
      scaled_join_after_two_arms("(0 0) (1 10)", "(0 0) (1 10)", "() (5 100)");
  ASSERT_EQ(vals.size(), 2u);
  EXPECT_EQ(vals[0], SourceBlock::Val::none());
  EXPECT_EQ(vals[1], SourceBlock::Val(2, 20));
}

// With `disable_violation_fixes` set, the whole-CFG scale is not clamped, as
// before the clamp was added: the entry's 1.0 becomes the dominating 1000.
TEST_F(SourceBlocksTest, normalize_cfg_does_not_clamp_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto* bar_method = create_method("LBar");
  bar_method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return-void)
    )
  )"));
  bar_method->get_code()->build_cfg();
  auto& bar_cfg = bar_method->get_code()->cfg();
  auto bar_profile = single_profile("(1:0.1 g(0.4:0.2) b(0.2:0.3 g))");
  auto res = insert_source_blocks(bar_method, &bar_cfg, bar_profile,
                                  /*serialize=*/true);
  EXPECT_TRUE(res.profile_success);

  const auto* s = DexString::make_string("dominating");
  SourceBlock dominating(
      s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(1000, 0.1)});
  source_blocks::normalize::normalize(bar_cfg, &dominating,
                                      /*interactions=*/1);

  auto* entry_sb = source_blocks::get_first_source_block(bar_cfg.entry_block());
  ASSERT_NE(entry_sb, nullptr);
  EXPECT_FLOAT_EQ(entry_sb->get_val(0).value_or(-1.0f), 1000.0f);
}

TEST_F(SourceBlocksTest, normalize_cfg_keeps_appear100_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto* bar_method = create_method("LBar");
  bar_method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (const v1 1)

      (:end)
      (return-void)
    )
  )"));
  bar_method->get_code()->build_cfg();
  auto& bar_cfg = bar_method->get_code()->cfg();
  auto bar_profile = single_profile("(1:100 g(0.6:85.5) b(0.4:40 g))");
  auto res = insert_source_blocks(bar_method, &bar_cfg, bar_profile,
                                  /*serialize=*/true);
  EXPECT_TRUE(res.profile_success);

  const auto* s = DexString::make_string("dominating");
  SourceBlock dominating(
      s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(0.5, 10)});
  source_blocks::normalize::normalize(bar_cfg, &dominating,
                                      /*interactions=*/1);

  std::vector<float> appear100s;
  for (auto* b : bar_cfg.blocks()) {
    source_blocks::foreach_source_block(b, [&](auto* sb) {
      appear100s.push_back(sb->get_appear100(0).value_or(-1.0f));
    });
  }
  std::sort(appear100s.begin(), appear100s.end());
  EXPECT_EQ(appear100s, (std::vector<float>{40.0f, 85.5f, 100.0f}));
}

// Inlining at a zero-count call site must set known copied counts to zero.
// `kMinPositiveCount` protects a positive count from underflow only when the
// factor is positive.
TEST_F(SourceBlocksTest, inline_normalization_cold_caller_stays_cold) {
  // Every inlined LBar; block has count 0, not kMinPositiveCount. The call
  // site's 0.3% cap leaves the copies at 0.1%, 0.2% and 0.3%.
  EXPECT_EQ(
      inline_bar_into_foo(single_profile("(1.0:0.1 g(0.6:0.2) b(0:0.3 g))"),
                          single_profile("(1:0.1 g(0.4:0.2) b(0.2:0.3 g))")),
      R"(B0: LFoo;.bar:()V@0(1:0.1)
B2: LFoo;.bar:()V@2(0:0.3)
B3: LFoo;.bar:()V@1(0.6:0.2)
B4: LBar;.bar:()V@0(0:0.1)
B5: LBar;.bar:()V@2(0:0.3)
B6: LBar;.bar:()V@1(0:0.2))");
}

// An inlined body runs only when its call site runs, so no inlined block may
// appear in more profiled runs than the call site. Each interaction uses its
// own call-site ceiling. In the first check, interaction 0 caps the 100% entry
// and the 85.5% branch at 45.5%. The 40% branch keeps its percentage while its
// count falls from 0.4 to 0.36. In interaction 1, the call site has count 0 but
// a 0.3% ceiling, so all three copies record (0, 0.3).
TEST_F(SourceBlocksTest, inline_normalization_bounds_appear100_by_callsite) {
  g_redex->set_sb_interaction_index({{"Fake", 0}, {"Fake2", 1}});
  auto inline_bar = [](const std::vector<std::string>& foo_profiles,
                       const std::string& bar_entry = "1:100") {
    std::vector<ProfileData> foo_profile;
    std::vector<ProfileData> bar_profile;
    for (const auto& p : foo_profiles) {
      foo_profile.emplace_back(std::make_pair(p, std::nullopt));
      bar_profile.emplace_back(std::make_pair(
          "(" + bar_entry + " g(0.6:85.5) b(0.4:40 g))", std::nullopt));
    }
    return inline_bar_into_foo(foo_profile, bar_profile);
  };

  EXPECT_EQ(inline_bar({"(1.0:100 g(0.1:60) b(0.9:45.5 g))",
                        "(1.0:100 g(1:100) b(0:0.3 g))"}),
            R"(B0: LFoo;.bar:()V@0(1:100|1:100)
B2: LFoo;.bar:()V@2(0.9:45.5|0:0.3)
B3: LFoo;.bar:()V@1(0.1:60|1:100)
B4: LBar;.bar:()V@0(0.9:45.5|0:0.3)
B5: LBar;.bar:()V@2(0.36:40|0:0.3)
B6: LBar;.bar:()V@1(0.54:45.5|0:0.3))");

  // In interaction 1 the call site records `(0 0)`, so each of the three known
  // copied values becomes `(0 0)`, not an unknown value.
  EXPECT_EQ(inline_bar({"(1.0:100 g(0.1:60) b(0.9:45.5 g))",
                        "(1.0:100 g(1:100) b(0:0 g))"}),
            R"(B0: LFoo;.bar:()V@0(1:100|1:100)
B2: LFoo;.bar:()V@2(0.9:45.5|0:0)
B3: LFoo;.bar:()V@1(0.1:60|1:100)
B4: LBar;.bar:()V@0(0.9:45.5|0:0)
B5: LBar;.bar:()V@2(0.36:40|0:0)
B6: LBar;.bar:()V@1(0.54:45.5|0:0))");

  // In interaction 0 the call site's value is unknown, so scaling makes the
  // inlined values unknown and there is nothing to cap. In interaction 1 the
  // call site's 45.5% still caps the inlined body.
  EXPECT_EQ(inline_bar({"(1.0:100 g(0.1:60) b(x g))",
                        "(1.0:100 g(0.1:60) b(0.9:45.5 g))"}),
            R"(B0: LFoo;.bar:()V@0(1:100|1:100)
B2: LFoo;.bar:()V@2(x|0.9:45.5)
B3: LFoo;.bar:()V@1(0.1:60|0.1:60)
B4: LBar;.bar:()V@0(x|0.9:45.5)
B5: LBar;.bar:()V@2(x|0.36:40)
B6: LBar;.bar:()V@1(x|0.54:45.5))");

  // When the call-site count is positive, scaling needs the callee entry count.
  // If the callee entry count is unknown, the copied values become unknown
  // before the cap runs.
  EXPECT_EQ(inline_bar({"(1.0:100 g(0.1:60) b(0.9:45.5 g))",
                        "(1.0:100 g(0.1:60) b(0.9:45.5 g))"},
                       "x"),
            R"(B0: LFoo;.bar:()V@0(1:100|1:100)
B2: LFoo;.bar:()V@2(0.9:45.5|0.9:45.5)
B3: LFoo;.bar:()V@1(0.1:60|0.1:60)
B4: LBar;.bar:()V@0(x|x)
B5: LBar;.bar:()V@2(x|x)
B6: LBar;.bar:()V@1(x|x))");
}

// The post-scaling guard exists only to stop an underflow from turning a hot
// block cold; it must NOT distort the magnitude. A factor small enough to
// underflow the product to 0.0f leaves a strictly-positive val, and one far
// below the old 1e-3 floor.
TEST_F(SourceBlocksTest,
       normalize_guard_prevents_underflow_without_distorting) {
  const auto* s = DexString::make_string("x");

  // 1e-30 * 1e-20 == 1e-50, which is not representable and flushes to 0.0f.
  SourceBlock sb(s, 0,
                 std::vector<SourceBlock::Val>{SourceBlock::Val(1e-30f, 50)});
  source_blocks::normalize::normalize(&sb, 0, 1e-20f);
  ASSERT_TRUE(sb.get_val(0).has_value());
  EXPECT_GT(*sb.get_val(0), 0.0f); // guarded: still hot
  EXPECT_LT(*sb.get_val(0), 1e-3f); // not pinned to the old floor
  EXPECT_FLOAT_EQ(*sb.get_appear100(0), 50.0f); // appear100 is never scaled

  // An ordinary small factor is left exactly alone -- no floor, no rounding.
  SourceBlock sb2(s, 0,
                  std::vector<SourceBlock::Val>{SourceBlock::Val(1.0f, 50)});
  source_blocks::normalize::normalize(&sb2, 0, 1e-6f);
  ASSERT_TRUE(sb2.get_val(0).has_value());
  EXPECT_FLOAT_EQ(*sb2.get_val(0), 1e-6f);
}

// A float factor misses: 13 * float(7 / 13) is 7.0000005, a float ulp above 7,
// and 23 * float(7 / 23) is 6.9999995, one below. Scaling gives the dominated
// source block, and an inlined callee's entry, exactly the dominating count.
TEST_F(SourceBlocksTest, normalize_gives_exactly_the_dominating_count) {
  const auto* s = DexString::make_string("x");
  SourceBlock dominating(
      s, 0,
      std::vector<SourceBlock::Val>{SourceBlock::Val(7.0f, 50),
                                    SourceBlock::Val(7.0f, 50)});
  SourceBlock dominated(
      s, 1,
      std::vector<SourceBlock::Val>{SourceBlock::Val(13.0f, 50),
                                    SourceBlock::Val(23.0f, 50)});
  source_blocks::normalize::normalize(&dominating, &dominated,
                                      /*interactions=*/2);
  EXPECT_EQ(*dominated.get_val(0), 7.0f);
  EXPECT_EQ(*dominated.get_val(1), 7.0f);

  auto code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCallee;.f:()V" 0 (13.0 1.0) (23.0 1.0))
      (return-void)
    )
  )");
  code->build_cfg();
  source_blocks::normalize::normalize(code->cfg(), &dominating,
                                      /*interactions=*/2);
  auto* entry_sb =
      source_blocks::get_first_source_block(code->cfg().entry_block());
  EXPECT_EQ(*entry_sb->get_val(0), 7.0f);
  EXPECT_EQ(*entry_sb->get_val(1), 7.0f);
}

// The callsite reads 7.0000005, a float ulp above the callee entry's 7: the
// two count the same executions, rounded apart, so the inlined entry gets the
// callsite's count. A callsite well above the callee entry still leaves the
// callee's counts alone.
TEST_F(SourceBlocksTest, normalize_cfg_scales_by_a_factor_rounded_above_one) {
  const auto* s = DexString::make_string("x");
  SourceBlock dominating(
      s, 0,
      std::vector<SourceBlock::Val>{SourceBlock::Val(7.0000005f, 50),
                                    SourceBlock::Val(8.0f, 50)});
  auto code = assembler::ircode_from_string(R"(
    (
      (.src_block "LCallee;.f:()V" 0 (7.0 1.0) (7.0 1.0))
      (return-void)
    )
  )");
  code->build_cfg();
  source_blocks::normalize::normalize(code->cfg(), &dominating,
                                      /*interactions=*/2);
  auto* entry_sb =
      source_blocks::get_first_source_block(code->cfg().entry_block());
  EXPECT_EQ(*entry_sb->get_val(0), 7.0000005f);
  EXPECT_EQ(*entry_sb->get_val(1), 7.0f);
}

TEST_F(SourceBlocksTest, serialize_exc_injected) {
  auto* foo_method = create_method("LFoo");

  constexpr const char* kCode = R"(
    (
      (const v0 0)
      (invoke-static () "LFooX;.bar:()V")
      (invoke-static () "LFooX;.bar2:()I")
      (move-result v1)
      (invoke-static () "LFooX;.bar:()V")

      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (invoke-static () "LBarX;.bar:()I")

      (:end)

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();
  auto& foo_cfg = foo_method->get_code()->cfg();
  auto res =
      insert_source_blocks(foo_method, &foo_cfg, {},
                           /*serialize=*/true, /*insert_after_excs=*/true);
  EXPECT_EQ(res.serialized, "(0(1)(2)(3) g(4) b(5 g))");
  EXPECT_EQ(
      get_blocks_as_txt(foo_cfg.blocks()),
      R"(B0: LFoo;.bar:()V@0 LFoo;.bar:()V@1 LFoo;.bar:()V@2 LFoo;.bar:()V@3
B2: LFoo;.bar:()V@5
B3: LFoo;.bar:()V@4)");
}

TEST_F(SourceBlocksTest, deserialize_exc_injected) {
  auto* foo_method = create_method("LFoo");

  constexpr const char* kCode = R"(
    (
      (const v0 0)
      (invoke-static () "LFooX;.bar:()V")
      (invoke-static () "LFooX;.bar2:()I")
      (move-result v1)
      (invoke-static () "LFooX;.bar:()V")

      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (invoke-static () "LBarX;.bar:()I")

      (:end)

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();
  auto& foo_cfg = foo_method->get_code()->cfg();
  auto profile = single_profile("(1:0(2:0)(3:0)(4:0) g(5:0) b(6:0 g))");
  auto res =
      insert_source_blocks(foo_method, &foo_cfg, profile,
                           /*serialize=*/true, /*insert_after_excs=*/true);
  EXPECT_TRUE(res.profile_success);
  EXPECT_EQ(res.serialized, "(0(1)(2)(3) g(4) b(5 g))");
  EXPECT_EQ(
      get_blocks_as_txt(foo_cfg.blocks()),
      R"(B0: LFoo;.bar:()V@0(1:0) LFoo;.bar:()V@1(2:0) LFoo;.bar:()V@2(3:0) LFoo;.bar:()V@3(4:0)
B2: LFoo;.bar:()V@5(6:0)
B3: LFoo;.bar:()V@4(5:0))");
}

TEST_F(SourceBlocksTest, deserialize_x) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  // We're gonna just focus on blocks and edges, no instruction constraints.
  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto profile = single_profile("(0.1:0.1 g(x g(x) t(0.4:0.2 g)) b(x g))");

  auto res = insert_source_blocks(method, &cfg, profile,
                                  /*serialize=*/true);

  EXPECT_EQ(res.block_count, 5u);
  EXPECT_EQ(res.serialized, "(0 g(1 g(2) t(3 g)) b(4 g))");
  EXPECT_TRUE(res.profile_success);
  EXPECT_EQ(get_blocks_as_txt({b, b1, b2, b3, b4}),
            R"(B0: LFoo;.bar:()V@0(0.1:0.1)
B1: LFoo;.bar:()V@1(x)
B2: LFoo;.bar:()V@4(x)
B3: LFoo;.bar:()V@2(x)
B4: LFoo;.bar:()V@3(0.4:0.2))");
}

TEST_F(SourceBlocksTest, coalesce) {
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);

  auto* foo_method = create_method("LFoo");

  constexpr const char* kCode = R"(
    (
      (const v0 0)
      (invoke-static () "LFooX;.bar:()V")
      (invoke-static () "LFooX;.bar2:()I")
      (move-result v1)
      (invoke-static () "LFooX;.bar:()V")

      (if-eqz v0 :true)
      (goto :end)

      (:true)
      (invoke-static () "LBarX;.bar:()I")

      (:end)

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();
  {
    auto& foo_cfg = foo_method->get_code()->cfg();
    auto profile = single_profile("(1:0(2:0)(3:0)(4:0) g(5:0) b(6:0 g))");
    auto res =
        insert_source_blocks(foo_method, &foo_cfg, profile,
                             /*serialize=*/true, /*insert_after_excs=*/true);
    EXPECT_TRUE(res.profile_success);
    EXPECT_EQ(res.serialized, "(0(1)(2)(3) g(4) b(5 g))");

    EXPECT_EQ(
        get_blocks_as_txt(foo_cfg.blocks()),
        R"(B0: LFoo;.bar:()V@0(1:0) LFoo;.bar:()V@1(2:0) LFoo;.bar:()V@2(3:0) LFoo;.bar:()V@3(4:0)
B2: LFoo;.bar:()V@5(6:0)
B3: LFoo;.bar:()V@4(5:0))");
  }

  auto count_coalesced = [](auto* b) {
    size_t cnt{0};
    size_t sum{0};
    for (const auto& mie : *b) {
      if (mie.type != MFLOW_SOURCE_BLOCK) {
        continue;
      }
      size_t sb_cnt{0};
      for (auto* sb = mie.src_block.get(); sb != nullptr; sb = sb->next.get()) {
        ++sb_cnt;
      }
      sum += sb_cnt;
      if (sb_cnt > 1) {
        ++cnt;
      }
    }
    return std::make_pair(cnt, sum);
  };

  // Should not have coalesced.
  foo_method->get_code()->clear_cfg();
  foo_method->get_code()->build_cfg();
  {
    auto& foo_cfg = foo_method->get_code()->cfg();
    auto no_coalesced = count_coalesced(foo_cfg.entry_block());
    EXPECT_EQ(no_coalesced.first, 0);
    EXPECT_EQ(no_coalesced.second, 4);
  }

  // Delete the invokes.
  {
    auto& foo_cfg = foo_method->get_code()->cfg();
    auto* entry = foo_cfg.entry_block();
    std::vector<IRInstruction*> to_delete;
    for (auto& mie : ir_list::InstructionIterable(entry)) {
      if (mie.insn->opcode() == OPCODE_INVOKE_STATIC) {
        to_delete.push_back(mie.insn);
      }
    }
    ASSERT_FALSE(to_delete.empty());
    for (auto* insn : to_delete) {
      entry->remove_insn(foo_cfg.find_insn(insn, entry));
    }
  }
  // Clear & rebuild.
  foo_method->get_code()->clear_cfg();
  foo_method->get_code()->build_cfg();
  auto& foo_cfg = foo_method->get_code()->cfg();
  // Should have coalesced.
  auto coalesced = count_coalesced(foo_cfg.entry_block());
  EXPECT_EQ(coalesced.first, 1);
  EXPECT_EQ(coalesced.second, 4);
}

TEST_F(SourceBlocksTest, get_last_source_block_before) {
  auto* foo_method = create_method("LFoo");

  constexpr const char* kCode = R"(
    (
      (.src_block "LFoo;.bar:()V" 0)
      (const v0 0)
      (.src_block "LFoo;.bar:()V" 1)
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 2)
      (const v2 2)
      (.src_block "LFoo;.bar:()V" 3)
      (const v3 3)

      (.src_block "LFoo;.bar:()V" 4)

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(kCode));

  foo_method->get_code()->build_cfg();

  auto* b = foo_method->get_code()->cfg().entry_block();

  for (auto it = b->begin(); it != b->end(); ++it) {
    if (it->type != MFLOW_OPCODE) {
      continue;
    }
    if (it->insn->opcode() == OPCODE_CONST) {
      auto num = static_cast<uint32_t>(it->insn->get_literal());
      auto* sb = source_blocks::get_last_source_block_before(b, it);
      EXPECT_NE(sb, nullptr);
      if (sb != nullptr) {
        EXPECT_EQ(sb->id, num);
      }
    }
  }
}

TEST_F(SourceBlocksTest, get_last_source_block_before_non_entry) {
  auto* foo_method = create_method("LFoo");

  constexpr const char* kCode = R"(
    (
      (const v0 0)
      (.src_block "LFoo;.bar:()V" 1)
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 2)
      (const v2 2)
      (.src_block "LFoo;.bar:()V" 3)
      (const v3 3)

      (.src_block "LFoo;.bar:()V" 4)

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(kCode));

  foo_method->get_code()->build_cfg();

  auto* b = foo_method->get_code()->cfg().entry_block();

  for (auto it = b->begin(); it != b->end(); ++it) {
    if (it->type != MFLOW_OPCODE) {
      continue;
    }
    if (it->insn->opcode() == OPCODE_CONST) {
      auto num = static_cast<uint32_t>(it->insn->get_literal());
      auto* sb = source_blocks::get_last_source_block_before(b, it);
      if (num == 0) {
        EXPECT_EQ(sb, nullptr);
      } else {
        EXPECT_NE(sb, nullptr);
        if (sb != nullptr) {
          EXPECT_EQ(sb->id, num);
        }
      }
    }
  }
}

// The code of a block from a position on needs a source block in front of its
// first instruction that is not a move-result, unless a source block comes
// first.
TEST_F(SourceBlocksTest, first_uncovered_insn) {
  auto* foo_method = create_method("LFoo");
  foo_method->set_code(assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (invoke-static () "LFoo;.baz:()I")
      (move-result v1)
      (.src_block "LFoo;.bar:()V" 1)
      (const v2 2)
      (invoke-static () "LFoo;.baz:()I")
      (move-result v3)
      (const v4 4)
      (return-void)
    )
  )"));
  foo_method->get_code()->build_cfg();
  auto* b = foo_method->get_code()->cfg().entry_block();
  auto find = [b](IROpcode op, size_t n) {
    for (auto it = b->begin(); it != b->end(); ++it) {
      if (it->type == MFLOW_OPCODE && it->insn->opcode() == op && n-- == 0) {
        return it;
      }
    }
    return b->end();
  };
  auto first_invoke = find(OPCODE_INVOKE_STATIC, 0);
  auto first_move_result = find(OPCODE_MOVE_RESULT, 0);
  auto second_move_result = find(OPCODE_MOVE_RESULT, 1);

  EXPECT_EQ(source_blocks::first_uncovered_insn(b, b->begin()),
            std::optional(find(OPCODE_CONST, 0)));
  // A move-result belongs to the instruction before it: the source block after
  // it covers the code from it on.
  EXPECT_EQ(source_blocks::first_uncovered_insn(b, first_move_result),
            std::nullopt);
  EXPECT_EQ(
      source_blocks::first_uncovered_insn(b, first_invoke, first_invoke->insn),
      std::nullopt);
  EXPECT_EQ(source_blocks::first_uncovered_insn(b, second_move_result),
            std::optional(find(OPCODE_CONST, 2)));
  // Instructions are left, but none from `from` on.
  EXPECT_EQ(source_blocks::first_uncovered_insn(b, b->end()),
            std::optional(b->end()));
}

// A block without any instruction other than the ignored one has no code to
// cover.
TEST_F(SourceBlocksTest, first_uncovered_insn_no_instruction_left) {
  auto* foo_method = create_method("LFoo");
  foo_method->set_code(assembler::ircode_from_string(R"(
    (
      (return-void)
    )
  )"));
  foo_method->get_code()->build_cfg();
  auto* b = foo_method->get_code()->cfg().entry_block();
  auto ret = b->get_last_insn();

  EXPECT_EQ(source_blocks::first_uncovered_insn(b, b->begin()),
            std::optional(ret));
  EXPECT_EQ(source_blocks::first_uncovered_insn(b, b->begin(), ret->insn),
            std::nullopt);
}

// dedup the diamond test code from the DedupBlocks unit tests
TEST_F(SourceBlocksTest, dedup_diamond_with_interactions) {
  g_redex->instrument_mode = true;
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  DexMethod* method = create_method("diamond");

  const auto* str = R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :left)
      (goto :right)

      (:left)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (0.0 0.0) (0.0 0.0))
      (const v1 1)
      (goto :middle)

      (:right)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (1.0 1.0) (0.0 0.0))
      (const v1 1)

      (:middle)
      (.src_block "LFoo;.bar:()V" 4 (1.0 1.0) (1.0 1.0) (0.0 0.0))
      (return-void)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));
  method->get_code()->build_cfg();

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, method);
  db.run();
  method->get_code()->clear_cfg();

  const auto* expected_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (1.0 1.0) (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :left)

      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (1.0 1.0) (0.0 0.0))

      (:middle)
      (.src_block "LFoo;.bar:()V" 4294967295 (1.0 1.0) (1.0 1.0) (0.0 0.0))
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 4 (1.0 1.0) (1.0 1.0) (0.0 0.0))
      (return-void)

      (:left)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (0.0 0.0) (0.0 0.0))
      (goto :middle)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(SourceBlocksTest, dedup_multiple_interactions_in_same_block) {
  g_redex->instrument_mode = true;
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  DexMethod* method = create_method("multiple_interactions");

  const auto* str = R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (5.0 1.0) (5.0 1.0) (5.0 1.0))
      (const v0 0)
      (if-eqz v0 :left)
      (goto :right)

      (:left)
      (.src_block "LFoo;.bar:()V" 2 (2.0 0.5) (0.0 0.0) (0.0 0.0))
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 2 (1.0 0.5) (0.0 0.0) (0.0 0.0))
      (const v2 2)
      (const v3 3)
      (goto :middle)

      (:right)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (3.0 0.5) (0.0 0.0))
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (2.0 0.4) (0.0 0.0))
      (const v2 2)
      (const v3 3)

      (:middle)
      (.src_block "LFoo;.bar:()V" 4 (5.0 0.5) (5.0 0.5) (0.0 0.0))
      (return-void)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));
  method->get_code()->build_cfg();

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, method);
  db.run();
  method->get_code()->clear_cfg();

  const auto* expected_str = R"(
    (
      (.src_block "LFoo;.bar:()V" 1 (5.0 1.0) (5.0 1.0) (5.0 1.0))
      (const v0 0)
      (if-eqz v0 :left)

      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (3.0 0.5) (0.0 0.0))
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0) (2.0 0.4) (0.0 0.0))

      (:synthetic)
      (.src_block "LFoo;.bar:()V" 4294967295 (1.0 0.5) (2.0 0.4) (0.0 0.0))
      (const v2 2)
      (const v3 3)
      (.src_block "LFoo;.bar:()V" 4 (5.0 0.5) (5.0 0.5) (0.0 0.0))
      (return-void)

      (:left)
      (.src_block "LFoo;.bar:()V" 2 (2.0 0.5) (0.0 0.0) (0.0 0.0))
      (const v1 1)
      (.src_block "LFoo;.bar:()V" 2 (1.0 0.5) (0.0 0.0) (0.0 0.0))
      (goto :synthetic)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(SourceBlocksTest, create_synth_sb_from_val) {
  g_redex->instrument_mode = true;
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  auto* foo_method = create_method("LFoo");

  constexpr const char* kFoo = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v0 0)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v1 1)

      (.src_block "LFoo;.bar:()V" 3 (1.0 1.0) (0.0 1.0) (0.5 0.4))

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(kFoo));
  foo_method->get_code()->build_cfg();

  auto* bar_method = create_method("LBar");

  constexpr const char* kBar = R"(
    (
      (const v0 0)
      (const v1 1)
      (return-void)
    )
  )";

  bar_method->set_code(assembler::ircode_from_string(kBar));
  bar_method->get_code()->build_cfg();

  source_blocks::insert_synthetic_source_blocks_in_method(bar_method, [&]() {
    return clone_as_synthetic(
        source_blocks::get_first_source_block_of_method(foo_method), bar_method,
        SourceBlock::Val{1, 0});
  });

  EXPECT_EQ(get_blocks_as_txt(bar_method->get_code()->cfg().blocks()),
            R"(B0: LBar;.bar:()V@4294967295(1:0|1:0|1:0))");
}

TEST_F(SourceBlocksTest, create_synth_sb_from_opt_val) {
  g_redex->instrument_mode = true;
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  auto* foo_method = create_method("LFoo");

  constexpr const char* kFoo = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v0 0)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v1 1)

      (.src_block "LFoo;.bar:()V" 3 (1.0 1.0) (0.0 1.0) (0.5 0.4))

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(kFoo));
  foo_method->get_code()->build_cfg();

  auto* bar_method = create_method("LBar");

  constexpr const char* kBar = R"(
    (
      (const v0 0)
      (const v1 1)
      (return-void)
    )
  )";

  bar_method->set_code(assembler::ircode_from_string(kBar));
  bar_method->get_code()->build_cfg();

  source_blocks::insert_synthetic_source_blocks_in_method(bar_method, [&]() {
    return clone_as_synthetic(
        source_blocks::get_first_source_block_of_method(foo_method),
        bar_method);
  });

  EXPECT_EQ(get_blocks_as_txt(bar_method->get_code()->cfg().blocks()),
            R"(B0: LBar;.bar:()V@4294967295(1:1|0:1|0.5:0.4))");
}

TEST_F(SourceBlocksTest, create_synth_sb_from_val_list) {
  g_redex->instrument_mode = true;
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  auto* foo_method = create_method("LFoo");

  constexpr const char* kFoo = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v0 0)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (0.0 1.0) (0.5 0.4))
      (const v1 1)

      (.src_block "LFoo;.bar:()V" 3 (0.5 1.0) (0.0 1.0) (1.0 0.4))

      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(kFoo));
  foo_method->get_code()->build_cfg();

  auto* bar_method = create_method("LBar");

  constexpr const char* kBar = R"(
    (
      (const v0 0)
      (const v1 1)
      (return-void)
    )
  )";

  bar_method->set_code(assembler::ircode_from_string(kBar));
  bar_method->get_code()->build_cfg();

  source_blocks::insert_synthetic_source_blocks_in_method(bar_method, [&]() {
    auto* first_sb =
        source_blocks::get_first_source_block_of_method(foo_method);
    auto* last_sb = source_blocks::get_last_source_block(
        foo_method->get_code()->cfg().entry_block());
    std::vector<SourceBlock*> vec = {first_sb, last_sb};
    return clone_as_synthetic(first_sb, foo_method, vec);
  });

  EXPECT_EQ(get_blocks_as_txt(bar_method->get_code()->cfg().blocks()),
            R"(B0: LFoo;.bar:()V@4294967295(1:1|0:1|1:0.4))");
}

// The string load and the call may throw, so the code after each is a
// throw-delineated segment of its own and gets a source block too.
TEST_F(SourceBlocksTest, synthetic_source_blocks_cover_every_segment) {
  auto run = [&]() {
    auto* method = create_method("LSegments", R"(
      (
        (const-string "a")
        (move-result-pseudo-object v0)
        (invoke-static (v0) "LSegments;.use:(Ljava/lang/String;)V")
        (return-void)
      )
    )");
    method->get_code()->build_cfg();
    SourceBlock sb(DexString::make_string("LSegments;.bar:()V"), 0,
                   std::vector<SourceBlock::Val>{SourceBlock::Val(1, 1)});
    source_blocks::insert_synthetic_source_blocks_in_method(
        method, [&]() { return clone_as_synthetic(&sb, method); });
    auto& cfg = method->get_code()->cfg();
    size_t num_sbs = 0;
    for (auto* b : cfg.blocks()) {
      num_sbs += source_blocks::gather_source_blocks(b).size();
    }
    return std::make_pair(
        num_sbs,
        source_blocks::compute(
            ViolationsHelper::Violation::kUncoveredThrowDelineatedBlocks, cfg));
  };
  EXPECT_EQ(run(), std::make_pair(size_t(3), size_t(0)));

  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  EXPECT_EQ(run(), std::make_pair(size_t(1), size_t(2)));
}

TEST_F(SourceBlocksTest, metadata_indegrees_test) {
  auto* method = create_method();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  ASSERT_EQ(cfg.num_blocks(), 1u);
  auto* b = cfg.blocks()[0];

  auto* b1 = cfg.create_block();
  auto* b2 = cfg.create_block();
  auto* b3 = cfg.create_block();
  auto* b4 = cfg.create_block();

  cfg.add_edge(b, b1, EDGE_GOTO);
  cfg.add_edge(b, b2, EDGE_BRANCH);
  cfg.add_edge(b1, b3, EDGE_GOTO);
  cfg.add_edge(b2, b3, EDGE_GOTO);
  cfg.add_edge(b1, b4, method->get_class(), 0);
  cfg.add_edge(b4, b3, EDGE_GOTO);

  auto profile = single_profile(
      "(0.1:0.5 g(0.2:0.4 g(0.3:0.3) t(0.4:0.2 g)) b(0.5:0.1 g))");

  auto res = insert_custom_source_blocks_get_indegrees(
      &method->get_deobfuscated_name(), &cfg, profile,
      /*serialize=*/true);

  UnorderedMap<Block*, uint32_t> expected_indegrees;
  expected_indegrees.emplace(b, 0);
  expected_indegrees.emplace(b1, 1);
  expected_indegrees.emplace(b2, 1);
  expected_indegrees.emplace(b3, 3);
  expected_indegrees.emplace(b4, 1);

  for (auto& entry : UnorderedIterable(expected_indegrees)) {
    Block* block = entry.first;
    uint32_t expected = entry.second;
    EXPECT_EQ(res.at(block), expected);
  }
}

TEST_F(SourceBlocksTest, source_block_val_equality) {
  auto sb1 =
      SourceBlock(DexString::make_string("blah"), 10, {SourceBlock::Val(1, 1)});
  auto sb2 =
      SourceBlock(DexString::make_string("blah"), 10, {SourceBlock::Val(1, 1)});
  ASSERT_EQ(sb1, sb2);
}

TEST_F(SourceBlocksTest, source_block_val_inequality) {
  auto sb1 = SourceBlock(DexString::make_string("blah"), 10,
                         {SourceBlock::Val(.1, 1)});
  auto sb2 =
      SourceBlock(DexString::make_string("blah"), 10, {SourceBlock::Val(1, 1)});
  ASSERT_NE(sb1, sb2);
}

TEST_F(SourceBlocksTest, source_block_appear_100_inequality) {
  auto sb1 = SourceBlock(DexString::make_string("blah"), 10,
                         {SourceBlock::Val(1, .1)});
  auto sb2 =
      SourceBlock(DexString::make_string("blah"), 10, {SourceBlock::Val(1, 1)});
  ASSERT_NE(sb1, sb2);
}

TEST_F(SourceBlocksTest, dedup_block_with_source_blocks_in_instrumentation) {

  g_redex->instrument_mode = true;

  auto* foo_method = create_method("LFoo");

  const auto* const kCode = R"(
    (
      ; A
      (const v0 0)
      (mul-int v0 v0 v0)
      (if-eqz v0 :D)

      (:C)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:D)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:E)
      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();

  auto res = source_blocks::insert_source_blocks(
      foo_method, &foo_method->get_code()->cfg(), {},
      /*serialize=*/true, true);

  // Set the source block ids so that two are the same
  auto blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(blocks.size(), 4);
  auto block1_sbs = source_blocks::gather_source_blocks(blocks[1]);
  auto block2_sbs = source_blocks::gather_source_blocks(blocks[2]);
  ASSERT_EQ(block1_sbs.size(), 2);
  ASSERT_EQ(block2_sbs.size(), 2);
  auto* sb1 = block2_sbs[0];
  auto* sb2 = block2_sbs[1];
  sb1->id = 1;
  sb2->id = 2;

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, foo_method);
  db.run();
  foo_method->get_code()->clear_cfg();

  foo_method->get_code()->build_cfg();

  auto post_dedup_blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(post_dedup_blocks.size(), 2);
}

TEST_F(SourceBlocksTest,
       do_not_dedup_block_named_source_blocks_in_instrumentation) {

  g_redex->instrument_mode = true;

  auto* foo_method = create_method("LFoo");

  const auto* const kCode = R"(
    (
      ; A
      (const v0 0)
      (mul-int v0 v0 v0)
      (if-eqz v0 :D)

      (:C)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:D)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:E)
      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();

  auto res = source_blocks::insert_source_blocks(
      foo_method, &foo_method->get_code()->cfg(), {},
      /*serialize=*/true, true);

  // Set the source block ids so that two are the same
  auto blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(blocks.size(), 4);
  auto block1_sbs = source_blocks::gather_source_blocks(blocks[1]);
  auto block2_sbs = source_blocks::gather_source_blocks(blocks[2]);
  ASSERT_EQ(block1_sbs.size(), 2);
  ASSERT_EQ(block2_sbs.size(), 2);
  // auto sb1 = block1_sbs[1];
  auto* sb1 = block2_sbs[0];
  auto* sb2 = block2_sbs[1];
  sb1->id = 1;
  sb2->id = 2;

  // Set the source block src so the origin method is different
  sb1->src = DexString::make_string("LFoo0;.baz:()V");
  sb2->src = DexString::make_string("LFoo0;.baz:()V");

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, foo_method);
  db.run();
  foo_method->get_code()->clear_cfg();
  foo_method->get_code()->build_cfg();

  auto post_dedup_blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(post_dedup_blocks.size(), 4);
}

TEST_F(SourceBlocksTest,
       do_not_dedup_block_chained_source_blocks_in_instrumentation) {

  g_redex->instrument_mode = true;

  auto* foo_method = create_method("LFoo");

  const auto* kCode = R"(
    (
      ; A
      (const v0 0)
      (mul-int v0 v0 v0)
      (if-eqz v0 :D)

      (:C)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:D)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:E)
      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();

  auto res = source_blocks::insert_source_blocks(
      foo_method, &foo_method->get_code()->cfg(), {},
      /*serialize=*/true, true);

  // Set the source block ids so that two are the same
  auto blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(blocks.size(), 4);
  auto block1_sbs = source_blocks::gather_source_blocks(blocks[1]);
  auto block2_sbs = source_blocks::gather_source_blocks(blocks[2]);
  ASSERT_EQ(block1_sbs.size(), 2);
  ASSERT_EQ(block2_sbs.size(), 2);
  auto* sb1 = block2_sbs[0];
  auto* sb2 = block2_sbs[1];
  sb1->id = 1;
  sb2->id = 2;

  // Add chained source blocks
  sb1->next = std::make_unique<SourceBlock>(
      SourceBlock(foo_method->get_name(), 10, {}));
  sb2->next = std::make_unique<SourceBlock>(
      SourceBlock(foo_method->get_name(), 11, {}));

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, foo_method);
  db.run();
  foo_method->get_code()->clear_cfg();
  foo_method->get_code()->build_cfg();

  auto post_dedup_blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(post_dedup_blocks.size(), 4);
}

TEST_F(SourceBlocksTest,
       do_not_dedup_tail_chained_source_blocks_in_instrumentation) {

  g_redex->instrument_mode = true;

  auto* foo_method = create_method("LFoo");

  const auto* const kCode = R"(
    (
      ; A
      (const v0 0)
      (mul-int v0 v0 v0)
      (if-eqz v0 :D)

      (:C)
      (mul-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:D)
      (const v1 1)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (invoke-static () "LFooX;.bar:()V")
      (move-result v1)
      (goto :E)

      (:E)
      (return-void)
    )
  )";

  foo_method->set_code(assembler::ircode_from_string(
      replace_all(kCode, "LFooX;", show(foo_method->get_class()))));

  foo_method->get_code()->build_cfg();

  auto res = source_blocks::insert_source_blocks(
      foo_method, &foo_method->get_code()->cfg(), {},
      /*serialize=*/true, true);

  // Set the source block ids so that two are the same
  auto blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(blocks.size(), 4);
  auto block1_sbs = source_blocks::gather_source_blocks(blocks[1]);
  auto block2_sbs = source_blocks::gather_source_blocks(blocks[2]);
  ASSERT_EQ(block1_sbs.size(), 2);
  ASSERT_EQ(block2_sbs.size(), 2);
  auto* sb1 = block1_sbs[1];
  auto* sb2 = block2_sbs[1];
  sb2->id = 2;

  // Add a chained source block
  sb1->next = std::make_unique<SourceBlock>(
      SourceBlock(foo_method->get_name(), 10, {}));
  sb2->next = std::make_unique<SourceBlock>(
      SourceBlock(foo_method->get_name(), 11, {}));

  dedup_blocks_impl::Config empty_config;
  dedup_blocks_impl::DedupBlocks db(&empty_config, foo_method);
  db.run();
  foo_method->get_code()->clear_cfg();
  foo_method->get_code()->build_cfg();

  auto post_dedup_blocks = foo_method->get_code()->cfg().blocks();
  ASSERT_EQ(post_dedup_blocks.size(), 4);
  UnorderedSet<uint32_t> seen_ids;
  for (auto* block : post_dedup_blocks) {
    auto source_blocks = source_blocks::gather_source_blocks(block);
    for (auto* source_block : source_blocks) {
      seen_ids.emplace(source_block->id);
    }
  }
  ASSERT_TRUE(seen_ids.count(11));
  ASSERT_TRUE(seen_ids.count(10));
}

TEST_F(SourceBlocksTest, source_block_add) {
  const auto* s = DexString::make_string("x");
  SourceBlock a(s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(10, 30)});
  SourceBlock b(s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(5, 70)});
  a.add(b);
  ASSERT_TRUE(a.get_val(0).has_value());
  EXPECT_FLOAT_EQ(*a.get_val(0), 15.0f); // val sums
  EXPECT_FLOAT_EQ(*a.get_appear100(0), 70.0f); // appear100 maxes, never sums

  // Adding into a "none" val copies the other value in (matches max()'s
  // NaN-aware behavior).
  SourceBlock none(s, 0,
                   std::vector<SourceBlock::Val>{SourceBlock::Val::none()});
  none.add(b);
  ASSERT_TRUE(none.get_val(0).has_value());
  EXPECT_FLOAT_EQ(*none.get_val(0), 5.0f);
  EXPECT_FLOAT_EQ(*none.get_appear100(0), 70.0f);
}

TEST_F(SourceBlocksTest, source_block_add_none_other_leaves_receiver) {
  // The NaN-aware behavior is symmetric: adding a "none" other must leave the
  // receiver untouched (not zero it, not turn it into none).
  const auto* s = DexString::make_string("x");
  SourceBlock a(s, 0, std::vector<SourceBlock::Val>{SourceBlock::Val(5, 30)});
  SourceBlock none(s, 0,
                   std::vector<SourceBlock::Val>{SourceBlock::Val::none()});
  a.add(none);
  ASSERT_TRUE(a.get_val(0).has_value());
  EXPECT_FLOAT_EQ(*a.get_val(0), 5.0f);
  EXPECT_FLOAT_EQ(*a.get_appear100(0), 30.0f);
}

TEST_F(SourceBlocksTest, source_block_add_multi_interaction) {
  // add() combines every interaction slot independently: vals sum, appear100
  // maxes, per index.
  const auto* s = DexString::make_string("x");
  SourceBlock a(s, 0,
                std::vector<SourceBlock::Val>{SourceBlock::Val(1, 10),
                                              SourceBlock::Val(2, 20)});
  SourceBlock b(s, 0,
                std::vector<SourceBlock::Val>{SourceBlock::Val(3, 40),
                                              SourceBlock::Val(4, 5)});
  a.add(b);
  EXPECT_FLOAT_EQ(*a.get_val(0), 4.0f); // 1 + 3
  EXPECT_FLOAT_EQ(*a.get_appear100(0), 40.0f); // max(10, 40)
  EXPECT_FLOAT_EQ(*a.get_val(1), 6.0f); // 2 + 4
  EXPECT_FLOAT_EQ(*a.get_appear100(1), 20.0f); // max(20, 5)
}

// Golden for the N:1 outline root: clone_as_synthetic_summing SUMS `val` across
// the inputs (an outlined body runs about the sum of its call sites' counts)
// and maxes appear100 -- unlike the plain clone_as_synthetic(many), which maxes
// val.
TEST_F(SourceBlocksTest, clone_as_synthetic_summing) {
  const auto* s = DexString::make_string("x");
  SourceBlock s1(s, 7, std::vector<SourceBlock::Val>{SourceBlock::Val(10, 5)});
  SourceBlock s2(s, 8, std::vector<SourceBlock::Val>{SourceBlock::Val(20, 90)});
  SourceBlock s3(s, 9, std::vector<SourceBlock::Val>{SourceBlock::Val(30, 10)});
  std::vector<SourceBlock*> many{&s1, &s2, &s3};

  auto summed = source_blocks::clone_as_synthetic_summing(&s1, nullptr, many);
  ASSERT_TRUE(summed->get_val(0).has_value());
  EXPECT_FLOAT_EQ(*summed->get_val(0), 60.0f); // 10 + 20 + 30 (SUM)
  EXPECT_FLOAT_EQ(*summed->get_appear100(0), 90.0f); // max(5, 90, 10)
  EXPECT_EQ(summed->id, SourceBlock::kSyntheticId);

  // Contrast: the plain (max) clone maxes val -- would undercount an outline.
  auto maxed = source_blocks::clone_as_synthetic(&s1, nullptr, many);
  EXPECT_FLOAT_EQ(*maxed->get_val(0), 30.0f); // max, not 60
}

// A method created for two call sites runs as often as both together.
TEST_F(SourceBlocksTest, insert_source_blocks_summing_call_sites) {
  const auto* s = DexString::make_string("x");
  SourceBlock s1(s, 7, std::vector<SourceBlock::Val>{SourceBlock::Val(10, 5)});
  SourceBlock s2(s, 8, std::vector<SourceBlock::Val>{SourceBlock::Val(20, 90)});
  auto* method = create_method("LBar");
  method->set_code(assembler::ircode_from_string("((return-void))"));
  method->get_code()->build_cfg();

  source_blocks::insert_source_blocks_summing_call_sites(method, {});
  EXPECT_EQ(source_blocks::get_first_source_block_of_method(method), nullptr);

  source_blocks::insert_source_blocks_summing_call_sites(method, {&s1, &s2});
  auto* sb = source_blocks::get_first_source_block_of_method(method);
  ASSERT_NE(sb, nullptr);
  EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
  EXPECT_FLOAT_EQ(*sb->get_val(0), 30.0f);
  EXPECT_FLOAT_EQ(*sb->get_appear100(0), 90.0f);
}

// A call that never ran does not make the method created for it appear, even
// in a caller that appears in most runs.
TEST_F(SourceBlocksTest,
       summing_call_sites_takes_appear100_only_from_calls_that_ran) {
  const auto* s = DexString::make_string("x");
  // Never ran in either interaction, in a caller that appears in most runs
  SourceBlock cold(s, 7,
                   std::vector<SourceBlock::Val>{SourceBlock::Val(0, 90),
                                                 SourceBlock::Val(0, 50)});
  // Ran twice in the first interaction only
  SourceBlock hot(s, 8,
                  std::vector<SourceBlock::Val>{SourceBlock::Val(2, 30),
                                                SourceBlock::Val(0, 20)});
  auto insert = [&]() {
    auto* method = create_method("LBar");
    method->set_code(assembler::ircode_from_string("((return-void))"));
    method->get_code()->build_cfg();
    source_blocks::insert_source_blocks_summing_call_sites(method,
                                                           {&cold, &hot});
    return source_blocks::get_first_source_block_of_method(method);
  };

  auto* sb = insert();
  ASSERT_NE(sb, nullptr);
  EXPECT_FLOAT_EQ(*sb->get_val(0), 2.0f);
  EXPECT_FLOAT_EQ(*sb->get_appear100(0), 30.0f);
  EXPECT_FLOAT_EQ(*sb->get_val(1), 0.0f);
  EXPECT_FLOAT_EQ(*sb->get_appear100(1), 0.0f);

  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  sb = insert();
  ASSERT_NE(sb, nullptr);
  EXPECT_FLOAT_EQ(*sb->get_appear100(0), 90.0f);
  EXPECT_FLOAT_EQ(*sb->get_appear100(1), 50.0f);
}

// Float addition is not associative: 2^24 + 1 rounds back to 2^24, so adding
// two counts of 1 to 2^24 one at a time loses both, while adding them first
// keeps them. The sum must not depend on the order the inputs come in.
TEST_F(SourceBlocksTest, clone_as_synthetic_summing_ignores_input_order) {
  const auto* s = DexString::make_string("x");
  using Val = SourceBlock::Val;
  SourceBlock big(s, 1, std::vector<Val>{Val(16777216, 10), Val::none()});
  SourceBlock one_a(s, 2, std::vector<Val>{Val(1, 50), Val(3, 20)});
  SourceBlock one_b(s, 3, std::vector<Val>{Val(1, 30), Val::none()});
  std::vector<SourceBlock*> many{&big, &one_a, &one_b};
  std::sort(many.begin(), many.end());
  do {
    auto summed =
        source_blocks::clone_as_synthetic_summing(many.front(), nullptr, many);
    ASSERT_TRUE(summed->get_val(0).has_value());
    EXPECT_EQ(*summed->get_val(0), 16777218.0f);
    EXPECT_EQ(*summed->get_appear100(0), 50.0f);
    ASSERT_TRUE(summed->get_val(1).has_value());
    EXPECT_EQ(*summed->get_val(1), 3.0f);
    EXPECT_EQ(*summed->get_appear100(1), 20.0f);
  } while (std::next_permutation(many.begin(), many.end()));
}

// A method created for call sites gets the same counts whatever order its call
// sites come in: adding the two counts of 1 to 2^24 one at a time would lose
// both. A call that never ran still adds no appearance.
TEST_F(SourceBlocksTest,
       insert_source_blocks_summing_call_sites_ignores_input_order) {
  const auto* s = DexString::make_string("x");
  using Val = SourceBlock::Val;
  SourceBlock big(s, 1, std::vector<Val>{Val(16777216, 10), Val::none()});
  SourceBlock one_a(s, 2, std::vector<Val>{Val(1, 50), Val(3, 20)});
  SourceBlock one_b(s, 3, std::vector<Val>{Val(1, 30), Val::none()});
  SourceBlock never_ran(s, 4, std::vector<Val>{Val(0, 90), Val(0, 60)});
  std::vector<SourceBlock*> many{&big, &one_a, &one_b, &never_ran};
  std::sort(many.begin(), many.end());
  do {
    auto* method = create_method("LBar");
    method->set_code(assembler::ircode_from_string("((return-void))"));
    method->get_code()->build_cfg();
    source_blocks::insert_source_blocks_summing_call_sites(method, many);
    auto* sb = source_blocks::get_first_source_block_of_method(method);
    ASSERT_NE(sb, nullptr);
    EXPECT_EQ(sb->get_val(0), std::optional<float>(16777218.0f));
    EXPECT_EQ(sb->get_appear100(0), std::optional<float>(50.0f));
    EXPECT_EQ(sb->get_val(1), std::optional<float>(3.0f));
    EXPECT_EQ(sb->get_appear100(1), std::optional<float>(20.0f));
  } while (std::next_permutation(many.begin(), many.end()));
}

namespace {

using CountAndAppear = std::pair<float, float>;

// The count and appear100 of interaction `i` of `sb`, -1 for an unknown value.
CountAndAppear count_and_appear(const SourceBlock& sb, size_t i) {
  return {sb.get_val(i).value_or(-1), sb.get_appear100(i).value_or(-1)};
}

} // namespace

// Each interaction is summed at once, not only the first: ordering whole blocks
// by their first interaction would add 1 and 1 to 2^24 one at a time in the
// second one, which gives 2^24.
TEST_F(SourceBlocksTest, summing_call_sites_sums_every_interaction_at_once) {
  constexpr float kBig = 16777216.0f; // 2^24
  const auto* s = DexString::make_string("x");
  using Val = SourceBlock::Val;
  SourceBlock a(s, 1, std::vector<Val>{Val(1, 10), Val(kBig, 10)});
  SourceBlock b(s, 2, std::vector<Val>{Val(2, 20), Val(1, 20)});
  SourceBlock c(s, 3, std::vector<Val>{Val(3, 30), Val(1, 30)});
  std::vector<SourceBlock*> many{&a, &b, &c};
  std::sort(many.begin(), many.end());
  do {
    auto summed =
        source_blocks::clone_as_synthetic_summing(many.front(), nullptr, many);
    EXPECT_EQ(count_and_appear(*summed, 0), CountAndAppear(6, 30));
    EXPECT_EQ(count_and_appear(*summed, 1), CountAndAppear(kBig + 2, 30));

    auto* method = create_method("LBar");
    method->set_code(assembler::ircode_from_string("((return-void))"));
    method->get_code()->build_cfg();
    source_blocks::insert_source_blocks_summing_call_sites(method, many);
    auto* sb = source_blocks::get_first_source_block_of_method(method);
    ASSERT_NE(sb, nullptr);
    EXPECT_EQ(count_and_appear(*sb, 0), CountAndAppear(6, 30));
    EXPECT_EQ(count_and_appear(*sb, 1), CountAndAppear(kBig + 2, 30));
  } while (std::next_permutation(many.begin(), many.end()));

  // So does `disable_violation_fixes`, which sums the call sites as they are.
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  do {
    auto* method = create_method("LBar");
    method->set_code(assembler::ircode_from_string("((return-void))"));
    method->get_code()->build_cfg();
    source_blocks::insert_source_blocks_summing_call_sites(method, many);
    auto* sb = source_blocks::get_first_source_block_of_method(method);
    ASSERT_NE(sb, nullptr);
    EXPECT_EQ(count_and_appear(*sb, 1), CountAndAppear(kBig + 2, 30));
  } while (std::next_permutation(many.begin(), many.end()));
}

// A method that runs at most once, whichever of two code points makes it run,
// runs about as often as the more frequent of them.
TEST_F(SourceBlocksTest, insert_source_blocks_maxing) {
  const auto* s = DexString::make_string("x");
  SourceBlock s1(s, 7, std::vector<SourceBlock::Val>{SourceBlock::Val(1, 5)});
  SourceBlock s2(s, 8,
                 std::vector<SourceBlock::Val>{SourceBlock::Val(0.5, 90)});
  auto* method = create_method("LBar");
  method->set_code(assembler::ircode_from_string("((return-void))"));
  method->get_code()->build_cfg();

  source_blocks::insert_source_blocks_maxing(method, {});
  EXPECT_EQ(source_blocks::get_first_source_block_of_method(method), nullptr);

  source_blocks::insert_source_blocks_maxing(method, {&s1, &s2});
  auto* sb = source_blocks::get_first_source_block_of_method(method);
  ASSERT_NE(sb, nullptr);
  EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
  EXPECT_FLOAT_EQ(*sb->get_val(0), 1.0f);
  EXPECT_FLOAT_EQ(*sb->get_appear100(0), 90.0f);
}
TEST_F(SourceBlocksTest, violation_name_round_trip) {
  for (size_t i = 0;
       i != static_cast<size_t>(ViolationsHelper::Violation::ViolationSize);
       ++i) {
    auto v = static_cast<ViolationsHelper::Violation>(i);
    auto name = get_violation_name(v);
    SCOPED_TRACE(std::string(name));
    EXPECT_EQ(violation_name_to_enum(name), v);
  }
}

TEST_F(SourceBlocksTest, violation_name_to_enum_rejects_unknown_names) {
  EXPECT_EQ(violation_name_to_enum("NotAViolation"), std::nullopt);
  // Matching is exact, so a plausible-looking alternative spelling has to be
  // rejected rather than silently tracking nothing.
  EXPECT_EQ(violation_name_to_enum("chain_and_dom"), std::nullopt);
  EXPECT_EQ(violation_name_to_enum(""), std::nullopt);
}

// Reporting no top-N list at all is a reasonable thing to configure:
// violations still count, but no method appears in `top_changes`.
TEST_F(SourceBlocksTest, violations_helper_tolerates_zero_top_n) {
  constexpr const char* kCode = R"(
    (
      (.src_block "LZero;.bar:()V" 0 (1.0 1.0))
      (const v0 0)
      (.src_block "LZero;.bar:()V" 1 (1.0 1.0))
      (return-void)
    )
  )";

  auto* method = create_method("LZeroTopN");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kCode));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  ::Scope scope{type_class(method->get_class())};

  ViolationsHelper::Params params;
  params.kinds = {ViolationsHelper::Violation::kUncoveredSourceBlocks};
  params.top_n = 0;
  ViolationsHelper vh(params, scope);

  code->build_cfg();
  strip_source_blocks(code->cfg());
  ASSERT_GT(
      compute(ViolationsHelper::Violation::kUncoveredSourceBlocks, code->cfg()),
      0u);
  code->clear_cfg();

  // The regressed method has nowhere to be ranked.
  vh.process(nullptr);
}
namespace {

// A MetricsSink that is not backed by a PassManager, which is the point: after
// the sink was abstracted, violations reporting no longer needs one.
class RecordingSink : public MetricsSink {
 public:
  std::optional<int64_t> get(const std::string& key) const {
    for (const auto& [k, v] : metrics) {
      if (k == key) {
        return v;
      }
    }
    return std::nullopt;
  }

  std::vector<std::pair<std::string, int64_t>> metrics;

 protected:
  void report_metric(const std::string& key, int64_t value) override {
    metrics.emplace_back(key, value);
  }
};

constexpr const char* kBranchWithSourceBlocks = R"(
    (
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :true)

      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0))
      (const v1 1)
      (goto :end)

      (:true)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0))
      (const v1 2)

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (1.0 1.0))
      (return-void)
    )
  )";

} // namespace

TEST_F(SourceBlocksTest, violations_helper_reports_to_metrics_sink) {
  auto* method = create_method("LFoo");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);

  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  ::Scope scope{type_class(method->get_class())};
  // Every block carries a source block, so the baseline is zero uncovered
  // blocks.
  ViolationsHelper::Params params;
  params.kinds = {ViolationsHelper::Violation::kUncoveredSourceBlocks};
  ViolationsHelper vh(params, scope);

  code->build_cfg();
  strip_source_blocks(code->cfg());
  auto expected_violations = static_cast<int64_t>(compute(
      ViolationsHelper::Violation::kUncoveredSourceBlocks, code->cfg()));
  code->clear_cfg();
  ASSERT_GT(expected_violations, 0);

  RecordingSink sink;
  vh.process(&sink);

  EXPECT_EQ(sink.get("new_violations"), expected_violations);
  EXPECT_EQ(sink.get("new_method_violations"), 0);
  // The worst offender is reported under a nested scope, which exercises the
  // sink's key assembly.
  auto name = show(method);
  EXPECT_EQ(sink.get("top_changes.0.delta." + name), expected_violations);
  EXPECT_TRUE(sink.get("top_changes.0.size." + name).has_value());
}

// `top_changes` lists the `top_n` most regressed methods in `MethodDelta`'s
// order, whatever order the parallel workers deliver them in. Four methods of
// one size gain 1, 2, 3 and 4 violations; with `top_n` 3 the report is the
// gain-4, gain-3 and gain-2 methods, in that order. The order the workers hand
// methods over can vary from run to run, so the check repeats.
TEST_F(SourceBlocksTest, violations_helper_ranks_top_changes_in_one_order) {
  constexpr size_t kMethods = 4;
  constexpr size_t kTopN = 3;
  for (size_t round = 0; round != 20; ++round) {
    // `methods[gain - 1]` gains `gain` uncovered blocks.
    std::vector<DexMethod*> methods;
    ::Scope scope;
    for (size_t gain = 1; gain <= kMethods; ++gain) {
      auto* method = create_method("LTopChanges", kBranchWithSourceBlocks);
      ASSERT_NE(method, nullptr);
      methods.push_back(method);
      // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
      scope.push_back(type_class(method->get_class()));
    }

    ViolationsHelper::Params params;
    params.kinds = {ViolationsHelper::Violation::kUncoveredSourceBlocks};
    params.top_n = kTopN;
    ViolationsHelper vh(params, scope);

    for (size_t gain = 1; gain <= kMethods; ++gain) {
      auto* code = methods[gain - 1]->get_code();
      ASSERT_NE(code, nullptr);
      // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
      code->build_cfg();
      size_t removed = 0;
      for (auto* b : code->cfg().blocks()) {
        if (removed == gain) {
          break;
        }
        for (auto it = b->begin(); it != b->end(); ++it) {
          if (it->type == MFLOW_SOURCE_BLOCK) {
            b->remove_mie(it);
            ++removed;
            break;
          }
        }
      }
      ASSERT_EQ(compute(ViolationsHelper::Violation::kUncoveredSourceBlocks,
                        code->cfg()),
                gain);
      code->clear_cfg();
    }

    RecordingSink sink;
    vh.process(&sink);

    for (size_t i = 0; i != kTopN; ++i) {
      auto* expected = methods[kMethods - 1 - i];
      EXPECT_EQ(sink.get("top_changes." + std::to_string(i) + ".delta." +
                         show(expected)),
                static_cast<int64_t>(kMethods - i))
          << "round " << round << ", rank " << i;
    }
    size_t reported = 0;
    for (const auto& [key, value] : sink.metrics) {
      if (key.starts_with("top_changes.") &&
          key.find(".delta.") != std::string::npos) {
        ++reported;
      }
    }
    EXPECT_EQ(reported, kTopN) << "round " << round;
  }
}

TEST_F(SourceBlocksTest, violations_helper_reports_nothing_without_a_sink) {
  auto* method = create_method("LFoo");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);

  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  ::Scope scope{type_class(method->get_class())};
  ViolationsHelper::Params params;
  params.kinds = {ViolationsHelper::Violation::kUncoveredSourceBlocks};
  ViolationsHelper vh(params, scope);

  code->build_cfg();
  strip_source_blocks(code->cfg());
  code->clear_cfg();

  // The nullable contract the destructor relies on: no sink, no crash, and the
  // subsequent destructor must not report a second time either.
  vh.process(nullptr);
}

namespace {

DexStoresVector make_stores(DexClass* cls) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({cls});
  stores.emplace_back(store);
  return stores;
}

} // namespace

TEST_F(SourceBlocksTest, violations_tracking_handler_reports_under_its_scope) {
  auto* method = create_method("LFoo");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores(type_class(method->get_class()));

  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  int64_t expected_violations = 0;
  {
    auto handler = tracking.maybe_track(&sink, stores);
    ASSERT_TRUE(handler.has_value());

    code->build_cfg();
    strip_source_blocks(code->cfg());
    expected_violations = static_cast<int64_t>(compute(
        ViolationsHelper::Violation::kUncoveredSourceBlocks, code->cfg()));
    code->clear_cfg();
    ASSERT_GT(expected_violations, 0);

    // Nothing is reported until the handler goes away.
    EXPECT_TRUE(sink.metrics.empty());
  }

  EXPECT_EQ(sink.get("~violation~tracking.new_violations"),
            expected_violations);
  EXPECT_EQ(sink.get("~violation~tracking.new_method_violations"), 0);
}

TEST_F(SourceBlocksTest, violations_tracking_is_inert_when_disabled) {
  auto* method = create_method("LFoo");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores(type_class(method->get_class()));

  // A kind that cannot be parsed: a disabled tracker must not even look at it,
  // let alone abort the run.
  ViolationsTrackingConfig config;
  config.violation_kinds = {"NotAViolation"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  {
    auto handler = tracking.maybe_track(&sink, stores);
    EXPECT_FALSE(handler.has_value());
  }
  EXPECT_TRUE(sink.metrics.empty());
}

TEST_F(SourceBlocksTest, violations_tracking_reports_each_kind_separately) {
  auto* method = create_method("LFoo");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores(type_class(method->get_class()));

  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks", "ChainAndDom"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  int64_t expected_uncovered = 0;
  {
    auto handler = tracking.maybe_track(&sink, stores);
    ASSERT_TRUE(handler.has_value());

    code->build_cfg();
    strip_source_blocks(code->cfg());
    expected_uncovered = static_cast<int64_t>(compute(
        ViolationsHelper::Violation::kUncoveredSourceBlocks, code->cfg()));
    code->clear_cfg();
    ASSERT_GT(expected_uncovered, 0);
  }

  // Each kind gets its own scope, named the way the config names it.
  EXPECT_EQ(
      sink.get("~violation~tracking.UncoveredSourceBlocks.new_violations"),
      expected_uncovered);
  EXPECT_TRUE(
      sink.get("~violation~tracking.ChainAndDom.new_violations").has_value());
  // ...and the single-kind flat key must not also appear, or a consumer could
  // not tell which kind it belonged to.
  EXPECT_FALSE(sink.get("~violation~tracking.new_violations").has_value());
  // Inter-method violations are not one of the kinds, so they stay top-level.
  EXPECT_EQ(sink.get("~violation~tracking.new_method_violations"), 0);
}

// The pass manager keeps every method's CFG built from one pass to the next,
// and the coverage metrics are taken between passes. Taking them must leave
// that CFG in place: rebuilding it re-linearizes the method, and the next pass
// would then see different code depending on whether metrics were requested.
TEST_F(SourceBlocksTest, coverage_tracking_keeps_the_built_cfg) {
  auto* method = create_method("LCoverage");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);
  code->build_cfg();
  const auto* cfg_before = &code->cfg();
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores(type_class(method->get_class()));

  RecordingSink sink;
  track_source_block_coverage(sink, stores);

  ASSERT_TRUE(code->cfg_built());
  EXPECT_EQ(&code->cfg(), cfg_before);
  EXPECT_EQ(sink.get("~blocks~count"), 4);
  EXPECT_EQ(sink.get("~blocks~with~source~blocks"), 4);
}

// Code that arrives without a CFG leaves the same way, with the same metrics.
TEST_F(SourceBlocksTest, coverage_tracking_leaves_linear_code_linear) {
  auto* method = create_method("LCoverageLinear");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto* code = method->get_code();
  ASSERT_NE(code, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores(type_class(method->get_class()));

  RecordingSink sink;
  track_source_block_coverage(sink, stores);

  EXPECT_FALSE(code->cfg_built());
  EXPECT_EQ(sink.get("~blocks~count"), 4);
  EXPECT_EQ(sink.get("~blocks~with~source~blocks"), 4);
}

// The members of a chain run together, so a later member must not claim more
// runs than an earlier one. The values compare as in the ChainAndDom check: a
// missing value is cold, so it is no violation before a member that never ran
// but one before a member that ran, and counts within float noise of each other
// are equal.
TEST_F(SourceBlocksTest, in_chain_violations_compare_like_chain_and_dom) {
  auto count = [&](const SourceBlock::Val& head, const SourceBlock::Val& tail) {
    auto* method = create_method("LInChain");
    method->set_code(assembler::ircode_from_string(R"(
      (
        (.src_block "LInChain;.bar:()V" 0 (1.0 1.0))
        (return-void)
      )
    )"));
    auto* code = method->get_code();
    code->build_cfg();
    auto* sb = source_blocks::get_first_source_block(code->cfg().entry_block());
    sb->set_at(0, head);
    sb->next = std::make_unique<SourceBlock>(
        DexString::make_string("LInChain;.bar:()V"), 1,
        std::vector<SourceBlock::Val>{tail});
    auto stores = make_stores(type_class(method->get_class()));
    RecordingSink sink;
    track_source_block_coverage(sink, stores);
    EXPECT_EQ(sink.get("~flow~violation~in~chain"),
              sink.get("~flow~violation~in~chain~one"));
    return sink.get("~flow~violation~in~chain").value_or(-1);
  };
  const auto none = SourceBlock::Val::none();
  EXPECT_EQ(count(none, SourceBlock::Val(0, 0)), 0);
  EXPECT_EQ(count(none, SourceBlock::Val(2, 50)), 1);
  EXPECT_EQ(count(SourceBlock::Val(0, 0), SourceBlock::Val(2, 50)), 1);
  EXPECT_EQ(count(SourceBlock::Val(1, 50), SourceBlock::Val(3, 50)), 1);
  EXPECT_EQ(count(SourceBlock::Val(3, 50), SourceBlock::Val(1, 50)), 0);
  EXPECT_EQ(count(SourceBlock::Val(3, 50), SourceBlock::Val(3.0000002f, 50)),
            0);
}

// A static method without parameters whose code starts with a loop: the loop
// header is the entry block, and the latch's back edge is its only edge in.
// The method's start enters it too, which no edge records. Values are count
// and appear100.
static std::string loop_at_entry(const std::string& entry_vals,
                                 const std::string& latch_vals) {
  return R"(
    (
      (:head)
      (.src_block "LFoo;.bar:()V" 0 ()" +
         entry_vals + R"())
      (invoke-static () "LFoo;.a:()Z")
      (move-result v0)
      (if-nez v0 :exit)

      (.src_block "LFoo;.bar:()V" 1 ()" +
         latch_vals + R"())
      (invoke-static () "LFoo;.b:()Z")
      (move-result v0)
      (if-nez v0 :head)

      (:exit)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0))
      (return-void)
    )
  )";
}

// The method ran once and `a()` returned true, so the latch never ran. The
// entry block's count comes from the method's start, not from the latch.
TEST_F(SourceBlocksTest, hot_no_hot_pred_skips_entry_block_with_back_edge) {
  auto* method = create_method("LLoopAtEntryPred");
  method->set_code(
      assembler::ircode_from_string(loop_at_entry("1.0 1.0", "0.0 1.0")));
  auto* code = method->get_code();
  code->build_cfg();
  auto& cfg = code->cfg();
  ASSERT_EQ(1u, cfg.entry_block()->preds().size());

  EXPECT_EQ(0u, compute(ViolationsHelper::Violation::kHotNoHotPred, cfg));
}

// The method appeared in the profile, but its entry block has count 0. The
// per-block coverage counter finds the entry block by identity, as the
// per-method count does, though the back edge gives it a predecessor.
TEST_F(SourceBlocksTest,
       hot_method_cold_entry_finds_entry_block_with_back_edge) {
  auto* method = create_method("LLoopAtEntryCold");
  method->set_code(
      assembler::ircode_from_string(loop_at_entry("0.0 1.0", "0.0 1.0")));
  auto* code = method->get_code();
  code->build_cfg();
  ASSERT_EQ(1u, code->cfg().entry_block()->preds().size());
  auto stores = make_stores(type_class(method->get_class()));

  RecordingSink sink;
  track_source_block_coverage(sink, stores);

  EXPECT_EQ(sink.get("~flow~violation~seen~method~cold~entry"), 1);
  EXPECT_EQ(1u, compute(ViolationsHelper::Violation::kHotMethodColdEntry,
                        code->cfg()));
}

TEST_F(SourceBlocksTest, parse_source_block_descriptor_round_trips_show) {
  SourceBlock sb(DexString::make_string("LFoo;.bar:()V"), 3,
                 {SourceBlock::Val(1.0f, 2.0f)});

  // Exactly what a trace line carries, values and all.
  auto from_show = parse_source_block_descriptor(sb.show(/*quoted_src=*/false));
  ASSERT_TRUE(from_show.has_value());
  EXPECT_EQ(from_show->method, sb.src);
  EXPECT_EQ(from_show->id, 3u);
  EXPECT_EQ(from_show->str(), "LFoo;.bar:()V@3");

  // ...and the same with the method quoted, which show also emits.
  auto quoted = parse_source_block_descriptor(sb.show(/*quoted_src=*/true));
  ASSERT_TRUE(quoted.has_value());
  EXPECT_EQ(quoted->method, sb.src);
  EXPECT_EQ(quoted->id, 3u);

  // str() is what the config accepts, so it has to survive a second pass.
  auto reparsed = parse_source_block_descriptor(from_show->str());
  ASSERT_TRUE(reparsed.has_value());
  EXPECT_EQ(reparsed->method, from_show->method);
  EXPECT_EQ(reparsed->id, from_show->id);
}

TEST_F(SourceBlocksTest, parse_source_block_descriptor_bare_method) {
  auto bare = parse_source_block_descriptor("LFoo;.bar:()V");
  ASSERT_TRUE(bare.has_value());
  EXPECT_EQ(bare->method, DexString::make_string("LFoo;.bar:()V"));
  EXPECT_FALSE(bare->id.has_value());
  EXPECT_EQ(bare->str(), "LFoo;.bar:()V");

  // No id means every block attributed to the method.
  SourceBlock zero(DexString::make_string("LFoo;.bar:()V"), 0);
  SourceBlock seven(DexString::make_string("LFoo;.bar:()V"), 7);
  SourceBlock other(DexString::make_string("LFoo;.baz:()V"), 0);
  EXPECT_TRUE(bare->matches(zero));
  EXPECT_TRUE(bare->matches(seven));
  EXPECT_FALSE(bare->matches(other));

  auto with_id = parse_source_block_descriptor("LFoo;.bar:()V@7");
  ASSERT_TRUE(with_id.has_value());
  EXPECT_FALSE(with_id->matches(zero));
  EXPECT_TRUE(with_id->matches(seven));
}

TEST_F(SourceBlocksTest, parse_source_block_descriptor_rejects_bad_input) {
  EXPECT_FALSE(parse_source_block_descriptor("").has_value());
  EXPECT_FALSE(parse_source_block_descriptor("@3").has_value());
  EXPECT_FALSE(parse_source_block_descriptor("LFoo;.bar:()V@").has_value());
  EXPECT_FALSE(parse_source_block_descriptor("LFoo;.bar:()V@abc").has_value());
  EXPECT_FALSE(parse_source_block_descriptor("LFoo;.bar:()V@-1").has_value());
  EXPECT_FALSE(
      parse_source_block_descriptor("LFoo;.bar:()V@3junk").has_value());
  // Every cloned block carries the synthetic id, so it cannot name one.
  EXPECT_FALSE(parse_source_block_descriptor(
                   "LFoo;.bar:()V@" + std::to_string(SourceBlock::kSyntheticId))
                   .has_value());
}

TEST_F(SourceBlocksTest, vals_equal_ignores_src_and_id) {
  // The property the entry-block source-block handling depends on: a block and
  // a synthetic clone of it carry the same profile data, even though
  // operator== calls them different because it leads with src and id.
  SourceBlock original(DexString::make_string("LFoo;.bar:()V"), 0,
                       {SourceBlock::Val(1.0f, 2.0f)});
  SourceBlock clone(DexString::make_string("LOther;.baz:()V"),
                    SourceBlock::kSyntheticId,
                    {SourceBlock::Val(1.0f, 2.0f)});

  EXPECT_TRUE(vals_equal(original, clone));
  EXPECT_TRUE(vals_equal(clone, original));
  // This is the disagreement that makes the helper necessary.
  EXPECT_FALSE(original == clone);
}

TEST_F(SourceBlocksTest, vals_equal_compares_the_values) {
  const auto* name = DexString::make_string("LFoo;.bar:()V");
  SourceBlock a(name, 0, {SourceBlock::Val(1.0f, 2.0f)});
  SourceBlock same(name, 0, {SourceBlock::Val(1.0f, 2.0f)});
  SourceBlock other_val(name, 0, {SourceBlock::Val(9.0f, 2.0f)});
  SourceBlock other_appear100(name, 0, {SourceBlock::Val(1.0f, 9.0f)});

  EXPECT_TRUE(vals_equal(a, same));
  EXPECT_FALSE(vals_equal(a, other_val));
  EXPECT_FALSE(vals_equal(a, other_appear100));
}

TEST_F(SourceBlocksTest, vals_equal_rejects_differing_vals_size) {
  const auto* name = DexString::make_string("LFoo;.bar:()V");
  SourceBlock one(name, 0, {SourceBlock::Val(1.0f, 2.0f)});
  SourceBlock two(name, 0,
                  {SourceBlock::Val(1.0f, 2.0f), SourceBlock::Val(1.0f, 2.0f)});

  EXPECT_FALSE(vals_equal(one, two));
  EXPECT_FALSE(vals_equal(two, one));
}

TEST_F(SourceBlocksTest, vals_equal_default_value_matches_absent_slot) {
  const auto* name = DexString::make_string("LFoo;.bar:()V");
  // An all-default vector allocates no storage, so this block's slot is
  // absent...
  SourceBlock absent(name, 0, {SourceBlock::Val::default_value()});
  // ...while writing the default into an already-present slot keeps it there.
  SourceBlock present(name, 0, {SourceBlock::Val(3.0f, 4.0f)});
  present.set_at(0, SourceBlock::Val::default_value());

  EXPECT_TRUE(vals_equal(absent, present));
  EXPECT_TRUE(vals_equal(present, absent));
}

TEST_F(SourceBlocksTest, set_vals_copies_values_and_keeps_identity) {
  const auto* dst_name = DexString::make_string("LDst;.m:()V");
  const auto* chain_name = DexString::make_string("LChain;.m:()V");
  SourceBlock dst(dst_name, 7, {SourceBlock::Val(0.0f, 0.0f)});
  dst.append(std::make_unique<SourceBlock>(
      chain_name, 9,
      std::vector<SourceBlock::Val>{SourceBlock::Val(5.0f, 6.0f)}));
  const auto* chain = dst.next.get();
  ASSERT_NE(chain, nullptr);

  SourceBlock from(DexString::make_string("LFrom;.m:()V"),
                   SourceBlock::kSyntheticId,
                   {SourceBlock::Val(1.0f, 2.0f)});

  set_vals(dst, from);

  // The values came across...
  EXPECT_TRUE(vals_equal(dst, from));
  ASSERT_TRUE(dst.get_val(0).has_value());
  EXPECT_FLOAT_EQ(*dst.get_val(0), 1.0f);
  ASSERT_TRUE(dst.get_appear100(0).has_value());
  EXPECT_FLOAT_EQ(*dst.get_appear100(0), 2.0f);

  // ...and nothing else did. The identity is what instrumentation resolves,
  // and the chain is what a traversal over the block is still walking.
  EXPECT_EQ(dst.src, dst_name);
  EXPECT_EQ(dst.id, 7u);
  EXPECT_EQ(dst.next.get(), chain);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  EXPECT_EQ(chain->src, chain_name);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  EXPECT_EQ(chain->id, 9u);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  ASSERT_TRUE(chain->get_val(0).has_value());
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  EXPECT_FLOAT_EQ(*chain->get_val(0), 5.0f);
}

TEST_F(SourceBlocksTest, set_vals_rejects_differing_vals_size) {
  const auto* name = DexString::make_string("LFoo;.bar:()V");
  SourceBlock one(name, 0, {SourceBlock::Val(1.0f, 2.0f)});
  SourceBlock two(name, 0,
                  {SourceBlock::Val(1.0f, 2.0f), SourceBlock::Val(3.0f, 4.0f)});

  // Copying values between blocks of different arity is a bug, not something
  // to paper over by truncating.
  EXPECT_THROW(set_vals(one, two), RedexException);
}

namespace {

// The `src` of every block is the literal name passed in, independent of the
// method that ends up holding the code -- which is exactly the post-inlining
// shape a descriptor has to cope with.
std::string branch_code_attributed_to(const std::string& src) {
  std::string res = R"(
    (
      (.src_block ")" +
                    src + R"(" 0 (1.0 1.0))
      (const v0 0)
      (if-eqz v0 :true)

      (.src_block ")" +
                    src + R"(" 1 (1.0 1.0))
      (const v1 1)
      (goto :end)

      (:true)
      (.src_block ")" +
                    src + R"(" 2 (1.0 1.0))
      (const v1 2)

      (:end)
      (.src_block ")" +
                    src + R"(" 3 (1.0 1.0))
      (return-void)
    )
  )";
  return res;
}

DexMethod* method_attributed_to(const std::string& class_name,
                                const std::string& src) {
  auto* m = SourceBlocksTest::create_method(class_name);
  // @lint-ignore NULLSAFECLANG (create_method always returns a method)
  m->set_code(assembler::ircode_from_string(branch_code_attributed_to(src)));
  return m;
}

DexStoresVector make_stores(const std::vector<DexMethod*>& methods) {
  DexStoresVector stores;
  DexStore store("classes");
  std::vector<DexClass*> classes;
  classes.reserve(methods.size());
  for (auto* m : methods) {
    // @lint-ignore NULLSAFECLANG (callers pass methods they just created)
    classes.push_back(type_class(m->get_class()));
  }
  store.add_classes(classes);
  stores.emplace_back(store);
  return stores;
}

int64_t strip_and_count_uncovered(DexMethod* m) {
  // @lint-ignore NULLSAFECLANG (callers pass methods they just created)
  auto* code = m->get_code();
  code->build_cfg();
  SourceBlocksTest::strip_source_blocks(code->cfg());
  auto count = static_cast<int64_t>(compute(
      ViolationsHelper::Violation::kUncoveredSourceBlocks, code->cfg()));
  code->clear_cfg();
  return count;
}

// How many carriers `descriptor` resolves to, with nothing happening to the
// program in between, so the answer is resolution and resolution only.
std::optional<int64_t> resolved_methods(const DexStoresVector& stores,
                                        const std::string& descriptor) {
  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks"};
  config.source_blocks_to_track = {descriptor};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  {
    auto handler = tracking.maybe_track(&sink, stores);
  }
  return sink.get("~violation~tracking.targets." + descriptor + ".methods");
}

} // namespace

TEST_F(SourceBlocksTest, targeted_tracking_ignores_untargeted_methods) {
  auto* targeted = method_attributed_to("LTargeted", "LTargetSrc;.bar:()V");
  auto* other = method_attributed_to("LOther", "LOtherSrc;.bar:()V");
  auto stores = make_stores({targeted, other});

  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks"};
  config.source_blocks_to_track = {"LTargetSrc;.bar:()V@0"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  int64_t targeted_violations = 0;
  {
    auto handler = tracking.maybe_track(&sink, stores);
    ASSERT_TRUE(handler.has_value());

    // Both methods regress; only the targeted one may be counted.
    targeted_violations = strip_and_count_uncovered(targeted);
    auto other_violations = strip_and_count_uncovered(other);
    ASSERT_GT(targeted_violations, 0);
    ASSERT_GT(other_violations, 0);
  }

  EXPECT_EQ(sink.get("~violation~tracking.new_violations"),
            targeted_violations);
  EXPECT_EQ(sink.get("~violation~tracking.targets.LTargetSrc;.bar:()V@0"
                     ".new_violations"),
            targeted_violations);
  EXPECT_EQ(sink.get("~violation~tracking.targets.LTargetSrc;.bar:()V@0"
                     ".methods"),
            1);
  // The untargeted method must not show up in the ranking either.
  EXPECT_FALSE(
      sink.get("~violation~tracking.top_changes.0.delta." + show(other))
          .has_value());
}

TEST_F(SourceBlocksTest, targeted_tracking_reports_clean_targets) {
  auto* targeted = method_attributed_to("LClean", "LCleanSrc;.bar:()V");
  auto stores = make_stores({targeted});

  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks"};
  config.source_blocks_to_track = {"LCleanSrc;.bar:()V@0"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  {
    // Nothing at all happens to the method while the handler is alive.
    auto handler = tracking.maybe_track(&sink, stores);
    ASSERT_TRUE(handler.has_value());
  }

  // A descriptor that introduced no violations is still reported, rather than
  // silently absent.
  EXPECT_EQ(sink.get("~violation~tracking.targets.LCleanSrc;.bar:()V@0"
                     ".new_violations"),
            0);
  EXPECT_EQ(sink.get("~violation~tracking.targets.LCleanSrc;.bar:()V@0"
                     ".methods"),
            1);
}

TEST_F(SourceBlocksTest, targeted_tracking_finds_inlined_copies) {
  // Two different methods carrying blocks attributed to the same source, which
  // is what inlining leaves behind.
  auto* home = method_attributed_to("LHome", "LSharedSrc;.bar:()V");
  auto* copy = method_attributed_to("LCopy", "LSharedSrc;.bar:()V");
  auto* unrelated = method_attributed_to("LUnrelated", "LOtherSrc;.bar:()V");
  auto stores = make_stores({home, copy, unrelated});

  ViolationsTrackingConfig config;
  config.enabled = true;
  config.violation_kinds = {"UncoveredSourceBlocks"};
  config.source_blocks_to_track = {"LSharedSrc;.bar:()V@0"};
  ViolationsTracking tracking(config);

  RecordingSink sink;
  int64_t expected = 0;
  {
    auto handler = tracking.maybe_track(&sink, stores);
    ASSERT_TRUE(handler.has_value());

    expected += strip_and_count_uncovered(home);
    expected += strip_and_count_uncovered(copy);
    strip_and_count_uncovered(unrelated);
  }

  // Both carriers were found and counted; the unrelated method was not.
  EXPECT_EQ(sink.get("~violation~tracking.targets.LSharedSrc;.bar:()V@0"
                     ".methods"),
            2);
  EXPECT_EQ(sink.get("~violation~tracking.new_violations"), expected);
}

TEST_F(SourceBlocksTest, parse_source_block_descriptor_rejects_chained_show) {
  // A chained block prints as several space-separated entries. rfind('@')
  // lands on the last one, so without a whitespace check the method half
  // swallows everything before it and yields a descriptor that silently
  // matches nothing.
  SourceBlock sb(DexString::make_string("LFoo;.bar:()V"), 0,
                 {SourceBlock::Val(1.0f, 1.0f)});
  sb.next =
      std::make_unique<SourceBlock>(DexString::make_string("LFoo;.bar:()V"), 1);
  auto chained = sb.show(/*quoted_src=*/false);
  ASSERT_NE(chained.find(' '), std::string::npos);

  EXPECT_EQ(parse_source_block_descriptor(chained), std::nullopt);
  // The same block on its own is still fine.
  EXPECT_TRUE(
      parse_source_block_descriptor("LFoo;.bar:()V@1(1:1|)").has_value());
}

TEST_F(SourceBlocksTest, params_default_kinds_are_usable) {
  auto* method = create_method("LDefaultKinds");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(assembler::ircode_from_string(kBranchWithSourceBlocks));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  ::Scope scope{type_class(method->get_class())};

  // A default-constructed Params has to be valid; an empty `kinds` aborts.
  ViolationsHelper vh(ViolationsHelper::Params{}, scope);
  vh.process(nullptr);
}

TEST_F(SourceBlocksTest, targeted_tracking_skips_home_method_missing_the_id) {
  // The blocks are attributed to the method's own signature, so the descriptor
  // names the method that still holds them -- the case where a reader would
  // most expect the method to be reported whatever the id says.
  auto* method = create_method("LHomeMethod");
  ASSERT_NE(method, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto name = show(method);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  method->set_code(
      assembler::ircode_from_string(branch_code_attributed_to(name)));
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto stores = make_stores({method});
  ASSERT_NE(DexMethod::get_method(name), nullptr);

  // The method carries ids 0..3, so naming one of them resolves to it.
  EXPECT_EQ(resolved_methods(stores, name + "@0"), 1);
  // It does not carry 99. Reporting the home method anyway would read
  // "methods: 1, new_violations: 0" -- "carried and clean" when the truth is
  // "that block is not here".
  EXPECT_EQ(resolved_methods(stores, name + "@99"), 0);
  // A descriptor with no id matches every block attributed to the method, and
  // the method still carries its own.
  EXPECT_EQ(resolved_methods(stores, name), 1);
}

TEST_F(SourceBlocksTest, targeted_tracking_ignores_out_of_scope_methods) {
  // A method that is still in the global DexMethod table but is not part of
  // the scope this run optimizes -- what one dropped by an earlier pass, or
  // belonging to a store this run does not see, looks like.
  auto* gone = create_method("LGone");
  ASSERT_NE(gone, nullptr);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  auto gone_name = show(gone);
  // @lint-ignore NULLSAFECLANG (guarded by ASSERT_NE above)
  gone->set_code(
      assembler::ircode_from_string(branch_code_attributed_to(gone_name)));

  // Only the other method goes into the stores, so `gone` is out of scope
  // while remaining perfectly findable by name.
  auto* in_scope = method_attributed_to("LInScope", "LInScopeSrc;.bar:()V");
  auto stores = make_stores({in_scope});
  ASSERT_NE(DexMethod::get_method(gone_name), nullptr);

  // Resolving a descriptor by name would find `gone` and report it as a
  // carrier of blocks this run cannot touch, inflating the carrier count and
  // attributing violations to a method no pass is going to change.
  EXPECT_EQ(resolved_methods(stores, gone_name), 0);
  EXPECT_EQ(resolved_methods(stores, gone_name + "@0"), 0);
}

TEST_F(SourceBlocksTest, add_source_blocks_pairwise) {
  auto into = assembler::ircode_from_string(R"((
    (.src_block "LFoo;.bar:()V" 0 (1 10))
    (const v0 0)
    (.src_block "LFoo;.bar:()V" 1 (2 20))
    (return-void)
  ))");
  auto from = assembler::ircode_from_string(R"((
    (.src_block "LFoo;.bar:()V" 0 (3 30))
    (const v0 0)
    (.src_block "LFoo;.bar:()V" 1 (4 5))
    (return-void)
  ))");
  auto other = assembler::ircode_from_string(R"((
    (.src_block "LFoo;.bar:()V" 0 (100 100))
    (return-void)
  ))");
  into->build_cfg();
  from->build_cfg();
  other->build_cfg();
  auto* block = into->cfg().entry_block();

  EXPECT_TRUE(add_source_blocks_pairwise(block, {from->cfg().entry_block()}));
  auto sbs = gather_source_blocks(block);
  ASSERT_EQ(sbs.size(), 2);
  EXPECT_FLOAT_EQ(sbs[0]->get_val(0).value(), 4);
  EXPECT_FLOAT_EQ(sbs[0]->get_appear100(0).value(), 30);
  EXPECT_FLOAT_EQ(sbs[1]->get_val(0).value(), 6);
  EXPECT_FLOAT_EQ(sbs[1]->get_appear100(0).value(), 20);

  EXPECT_TRUE(have_same_source_block_counts(block, from->cfg().entry_block()));
  EXPECT_FALSE(
      have_same_source_block_counts(block, other->cfg().entry_block()));
  EXPECT_FALSE(add_source_blocks_pairwise(
      block, {from->cfg().entry_block(), other->cfg().entry_block()}));
  EXPECT_FLOAT_EQ(sbs[0]->get_val(0).value(), 4);
  EXPECT_FLOAT_EQ(sbs[1]->get_val(0).value(), 6);
}

// Adding several source blocks at once sums each interaction's known values in
// one rounding, so the survivor and the order of the others do not matter:
// 2^24 + 1 + 1 is 2^24 + 2, where adding 1 to 2^24 twice gives 2^24.
TEST_F(SourceBlocksTest, add_of_several_does_not_depend_on_order) {
  constexpr float kBig = 16777216.0f; // 2^24
  const auto* name = DexString::make_string("LFoo;.bar:()V");
  auto make = [&](const std::vector<SourceBlock::Val>& vals) {
    return SourceBlock(name, 0, vals);
  };
  const auto none = SourceBlock::Val::none();
  // Interaction 0 adds up 2^24, 1 and 1; interaction 1 has an unknown value,
  // which adds nothing; interaction 2 is unknown everywhere and stays so.
  std::vector<SourceBlock> blocks;
  blocks.push_back(make({SourceBlock::Val(kBig, 10), none, none}));
  blocks.push_back(
      make({SourceBlock::Val(1, 30), SourceBlock::Val(2, 5), none}));
  blocks.push_back(
      make({SourceBlock::Val(1, 20), SourceBlock::Val(3, 7), none}));
  for (size_t survivor = 0; survivor < blocks.size(); survivor++) {
    SourceBlock into(blocks[survivor]);
    std::vector<const SourceBlock*> others;
    for (size_t i = 0; i < blocks.size(); i++) {
      if (i != survivor) {
        others.push_back(&blocks[i]);
      }
    }
    into.add(others);
    EXPECT_EQ(into.get_val(0).value(), kBig + 2) << "survivor " << survivor;
    EXPECT_EQ(into.get_appear100(0).value(), 30) << "survivor " << survivor;
    EXPECT_EQ(into.get_val(1).value(), 5) << "survivor " << survivor;
    EXPECT_EQ(into.get_appear100(1).value(), 7) << "survivor " << survivor;
    EXPECT_FALSE(into.get_val(2)) << "survivor " << survivor;
  }

  // An interaction past a block's `vals_size` gets nothing from it.
  SourceBlock into = make({SourceBlock::Val(1, 1), SourceBlock::Val(1, 1)});
  SourceBlock shorter = make({SourceBlock::Val(2, 2)});
  into.add(std::vector<const SourceBlock*>{&shorter});
  EXPECT_EQ(into.get_val(0).value(), 3);
  EXPECT_EQ(into.get_val(1).value(), 1);
}

namespace {

// Logs the method `entry` names in `scope` the way `methods_to_vis` asks for,
// with the `print_all_violations` listing when `print_all` is set, and returns
// the log.
std::string log_hot_no_hot_pred(const ::Scope& scope,
                                const std::string& entry,
                                bool ignore_undefined = false,
                                bool print_all = false) {
  ViolationsHelper::Params params;
  params.kinds = {ViolationsHelper::Violation::kHotNoHotPred};
  params.to_vis = {entry};
  params.ignore_undefined = ignore_undefined;
  params.print_all_violations = print_all;
  testing::internal::CaptureStderr();
  ViolationsHelper vh(std::move(params), scope);
  auto log = testing::internal::GetCapturedStderr();
  vh.silence();
  return log;
}

// Logs `method`, in a scope of its own class, by its current name.
std::string log_hot_no_hot_pred(DexMethod* method,
                                bool ignore_undefined = false,
                                bool print_all = false) {
  return log_hot_no_hot_pred(::Scope{type_class(method->get_class())},
                             show(method), ignore_undefined, print_all);
}

size_t count_occurrences(const std::string& text, const std::string& what) {
  size_t count = 0;
  for (auto pos = text.find(what); pos != std::string::npos;
       pos = text.find(what, pos + what.size())) {
    ++count;
  }
  return count;
}

// The ids of the source blocks the HotNoHotPred printout in `log` marks as
// violations. A marker sits on the line right after the source block it marks.
std::vector<uint32_t> marked_hot_no_hot_pred(const std::string& log) {
  static const std::regex kSourceBlockLine(R"(SOURCE-BLOCKS: \S+@(\d+)\()");
  std::vector<uint32_t> marked;
  std::string previous;
  std::istringstream lines(log);
  for (std::string line; std::getline(lines, line); previous = line) {
    if (line.find("!!! HOT BLOCK NO HOT PRED") == std::string::npos) {
      continue;
    }
    std::smatch match;
    if (std::regex_search(previous, match, kSourceBlockLine)) {
      marked.push_back(static_cast<uint32_t>(std::stoul(match[1].str())));
    } else {
      ADD_FAILURE() << "marker after a line without a source block:\n" << log;
    }
  }
  return marked;
}

std::vector<uint32_t> marked_hot_no_hot_pred(DexMethod* method,
                                             bool ignore_undefined = false) {
  return marked_hot_no_hot_pred(log_hot_no_hot_pred(method, ignore_undefined));
}

size_t count_hot_no_hot_pred(DexMethod* method, bool ignore_undefined = false) {
  auto* code = method->get_code();
  code->build_cfg();
  auto count = compute(ViolationsHelper::Violation::kHotNoHotPred, code->cfg(),
                       ignore_undefined);
  code->clear_cfg();
  return count;
}

} // namespace

// The `then` block runs in the second interaction, where its only predecessor
// never ran. The printout must mark the block the count counts, rather than
// accept it because the predecessor ran in some other interaction.
TEST_F(SourceBlocksTest, hot_no_hot_pred_printout_compares_each_interaction) {
  auto* method = create_method("LNoHotPredInteraction");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0) (0.0 1.0))
      (if-eqz v0 :end)

      (.src_block "LFoo;.bar:()V" 1 (0.0 1.0) (1.0 1.0))
      (const v1 0)

      (:end)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (1.0 1.0))
      (return-void)
    )
  )"));

  EXPECT_EQ(count_hot_no_hot_pred(method), 1u);
  EXPECT_EQ(marked_hot_no_hot_pred(method), std::vector<uint32_t>{1});

  // The `print_all_violations` listing names the block's predecessor.
  auto log = log_hot_no_hot_pred(method, /*ignore_undefined=*/false,
                                 /*print_all=*/true);
  EXPECT_NE(log.find("HotNoHotPred: B0, "), std::string::npos) << log;
}

// The `then` block runs twice as often as its only predecessor.
TEST_F(SourceBlocksTest, hot_no_hot_pred_printout_compares_counts) {
  auto* method = create_method("LNoHotPredCounts");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:()V" 0 (1.0 1.0))
      (if-eqz v0 :end)

      (.src_block "LFoo;.bar:()V" 1 (2.0 1.0))
      (const v1 0)

      (:end)
      (.src_block "LFoo;.bar:()V" 2 (2.0 1.0))
      (return-void)
    )
  )"));

  EXPECT_EQ(count_hot_no_hot_pred(method), 1u);
  EXPECT_EQ(marked_hot_no_hot_pred(method), std::vector<uint32_t>{1});
}

// A block is judged by its first source block. Source block 2 is hot after a
// cold source block in the same block, which is a chain problem, not a block
// without hot predecessors.
TEST_F(SourceBlocksTest, hot_no_hot_pred_printout_checks_first_source_block) {
  auto* method = create_method("LNoHotPredFirst");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:()V" 0 (0.0 0.0))
      (if-eqz v0 :end)

      (.src_block "LFoo;.bar:()V" 1 (0.0 0.0))
      (invoke-static () "LFoo;.baz:()V")
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0))

      (:end)
      (.src_block "LFoo;.bar:()V" 3 (0.0 0.0))
      (return-void)
    )
  )"));

  EXPECT_EQ(count_hot_no_hot_pred(method), 0u);
  EXPECT_EQ(marked_hot_no_hot_pred(method), std::vector<uint32_t>{});
}

// With `ignore_undefined`, the `then` block's missing second value must not
// hide the violation in its first interaction from the printout when the count
// counts it.
TEST_F(SourceBlocksTest,
       hot_no_hot_pred_printout_handles_undefined_like_count) {
  auto* method = create_method("LNoHotPredUndefined");
  method->set_code(assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:()V" 0 (0.0 1.0) (1.0 1.0))
      (if-eqz v0 :end)

      (.src_block "LFoo;.bar:()V" 1 (1.0 1.0) ())
      (const v1 0)

      (:end)
      (.src_block "LFoo;.bar:()V" 2 (1.0 1.0) (1.0 1.0))
      (return-void)
    )
  )"));

  EXPECT_EQ(count_hot_no_hot_pred(method, /*ignore_undefined=*/true), 1u);
  EXPECT_EQ(marked_hot_no_hot_pred(method, /*ignore_undefined=*/true),
            std::vector<uint32_t>{1});
}

// `methods_to_vis` names a method by the name its source blocks record, which
// a class rename does not change. After the rename, the named method is logged
// once, under its own heading and not as a carrier, and a method that carries
// its source blocks is logged as their carrier.
TEST_F(SourceBlocksTest, methods_to_vis_logs_method_once_after_class_rename) {
  auto* method = create_method("LVisRenamed");
  auto name = show(method);
  auto code = "((.src_block \"" + name + "\" 0 (1.0 1.0)) (return-void))";
  method->set_code(assembler::ircode_from_string(code));
  auto* carrier = create_method("LVisCarrier");
  carrier->set_code(assembler::ircode_from_string(code));

  // What RenameClassesPassV2 does to each class it renames.
  method->get_class()->set_name(DexString::make_string("LVisRenamedTo;"));
  ASSERT_NE(show(method), name);
  ASSERT_EQ(DexMethod::get_method(name), method);

  auto log = log_hot_no_hot_pred(::Scope{type_class(method->get_class()),
                                         type_class(carrier->get_class())},
                                 name);

  EXPECT_EQ(count_occurrences(log, "=== " + show(method) + " ==="), 1u) << log;
  EXPECT_EQ(count_occurrences(log, "### METHOD " + show(method) + " "), 0u)
      << log;
  EXPECT_EQ(count_occurrences(log, "=== " + show(carrier) + " ==="), 1u) << log;
  EXPECT_EQ(
      count_occurrences(log, "### METHOD " + show(carrier) +
                                 " HAS SOURCE BLOCKS FROM " + name + " ###"),
      1u)
      << log;
}

namespace {

void remove_source_blocks_with_ids(ControlFlowGraph& cfg,
                                   const std::vector<uint32_t>& ids) {
  for (auto* b : cfg.blocks()) {
    for (auto it = b->begin(); it != b->end();) {
      if (it->type == MFLOW_SOURCE_BLOCK &&
          std::find(ids.begin(), ids.end(), it->src_block->id) != ids.end()) {
        always_assert(!it->src_block->next);
        it = b->remove_mie(it);
        continue;
      }
      ++it;
    }
  }
}

} // namespace

TEST_F(SourceBlocksTest, consistency_check_no_false_report_after_violation) {
  // Dominator tree of the source blocks: 0 -> {1, 2}, 2 -> {3, 4} and
  // 4 -> {5, 6}. Removing a source block models a pass that drops it.
  auto* method = create_method("LSbcc");
  method->set_code(assembler::ircode_from_string(R"((
    (.src_block "LSbcc;.bar:()V" 0 (1.0 1.0))
    (const v0 0)
    (if-eqz v0 :a)
    (.src_block "LSbcc;.bar:()V" 1 (1.0 1.0))
    (return-void)
    (:a)
    (.src_block "LSbcc;.bar:()V" 2 (1.0 1.0))
    (if-eqz v0 :b)
    (.src_block "LSbcc;.bar:()V" 3 (1.0 1.0))
    (return-void)
    (:b)
    (.src_block "LSbcc;.bar:()V" 4 (1.0 1.0))
    (if-eqz v0 :c)
    (.src_block "LSbcc;.bar:()V" 5 (1.0 1.0))
    (return-void)
    (:c)
    (.src_block "LSbcc;.bar:()V" 6 (1.0 1.0))
    (return-void)
  ))"));
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  Scope scope{type_class(method->get_class())};

  SourceBlockConsistencyCheck sbcc;
  sbcc.initialize(scope);
  EXPECT_EQ(sbcc.run(scope), 0u);

  // 4 goes while 5 and 6, which it dominates, stay: inconsistent.
  remove_source_blocks_with_ids(cfg, {4});
  EXPECT_EQ(sbcc.run(scope), 1u);

  // The rest of 4's subtree goes: consistent.
  remove_source_blocks_with_ids(cfg, {5, 6});
  EXPECT_EQ(sbcc.run(scope), 0u);

  // The rest of 2's subtree goes. Nothing 2 dominates survives, so this is
  // consistent; the removal of 4 was reported when it happened.
  remove_source_blocks_with_ids(cfg, {2, 3});
  EXPECT_EQ(sbcc.run(scope), 0u);
}

namespace {

std::map<uint32_t, std::vector<SourceBlock::Val>> collect_vals_by_id(
    ControlFlowGraph& cfg) {
  std::map<uint32_t, std::vector<SourceBlock::Val>> vals;
  for (auto* block : cfg.blocks()) {
    foreach_source_block(block, [&](auto* sb) {
      auto& sb_vals = vals[sb->id];
      for (size_t i = 0; i < sb->vals_size; i++) {
        sb_vals.push_back(sb->get_at(i));
      }
    });
  }
  return vals;
}

// On one branch, two calls can throw within the same basic block. They divide
// it into three segments. Hits at source blocks `2` and `3` prove the segment
// before the first call ran. Source block `4` has count 0 but records the
// segment's highest percentage, 60%. With the default repair, every source
// block in that segment gets (1, 60%). The hit at `8` proves that the first
// call returned. Between the two calls, source blocks `5`, `8` and `9` run
// together, so all three get the 40% recorded at `8`. Nothing proves that the
// second call returned, so `10` stays (0, 0). The other branch supplies 90% to
// the entry `0`.
constexpr const char* kFixChainCode = R"(
  (
    (load-param v0)
    (.src_block "LFixChain;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :other)
    (.src_block "LFixChain;.bar:()V" 1 (0.0 0.0))
    (const v1 0)
    (.src_block "LFixChain;.bar:()V" 2 (1.0 10.0))
    (const v1 1)
    (.src_block "LFixChain;.bar:()V" 3 (1.0 30.0))
    (const v1 2)
    (.src_block "LFixChain;.bar:()V" 7 (0.0 0.0))
    (const v1 3)
    (.src_block "LFixChain;.bar:()V" 4 (0.0 60.0))
    (invoke-static () "LFixChain;.baz:()V")
    (.src_block "LFixChain;.bar:()V" 5 (0.0 0.0))
    (const v1 4)
    (.src_block "LFixChain;.bar:()V" 8 (1.0 40.0))
    (const v1 5)
    (.src_block "LFixChain;.bar:()V" 9 (0.0 0.0))
    (invoke-static () "LFixChain;.baz:()V")
    (.src_block "LFixChain;.bar:()V" 10 (0.0 0.0))
    (return-void)
    (:other)
    (.src_block "LFixChain;.bar:()V" 6 (1.0 90.0))
    (return-void)
  )
)";

// Source block `1` has an unknown value. Every path to the 0.2% hit at `2`
// passes through `1`. The default repair carries the 90% at `4` to entry `0`,
// but the path to `4` bypasses `1`. `kFixIdomCodeInverted` swaps the branches,
// which does not change the repaired values.
constexpr const char* kFixIdomCode = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixIdom;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :other)
    (.src_block "LFixIdom;.bar:()V" 1 ())
    (if-eqz v1 :end)
    (.src_block "LFixIdom;.bar:()V" 2 (1.0 0.2))
    (const v2 0)
    (:end)
    (.src_block "LFixIdom;.bar:()V" 3 (0.0 0.0))
    (return-void)
    (:other)
    (.src_block "LFixIdom;.bar:()V" 4 (1.0 90.0))
    (return-void)
  )
)";

constexpr const char* kFixIdomCodeInverted = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixIdom;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :nested)
    (.src_block "LFixIdom;.bar:()V" 4 (1.0 90.0))
    (return-void)
    (:nested)
    (.src_block "LFixIdom;.bar:()V" 1 ())
    (if-eqz v1 :end)
    (.src_block "LFixIdom;.bar:()V" 2 (1.0 0.2))
    (const v2 0)
    (:end)
    (.src_block "LFixIdom;.bar:()V" 3 (0.0 0.0))
    (return-void)
  )
)";

// Every path to `2` passes through `0` and `1`. By default, entry `0` gets the
// 80% recorded at `2`. Source block `1` also gets 80% and keeps its count. With
// `disable_violation_fixes`, `0` gets (1, 0%) and `1` keeps (1, 10%) instead.
constexpr const char* kFixIdomThroughRunCode = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixIdomRun;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :end)
    (.src_block "LFixIdomRun;.bar:()V" 1 (1.0 10.0))
    (if-eqz v1 :end)
    (.src_block "LFixIdomRun;.bar:()V" 2 (1.0 80.0))
    (const v2 0)
    (:end)
    (.src_block "LFixIdomRun;.bar:()V" 3 (0.0 0.0))
    (return-void)
  )
)";

// Default repair in two interactions: every path to the 80% hit at `2` passes
// through `1`, so `1` appeared in at least 80% of runs. In the first
// interaction, `1` ran but records 0%: it gets (1, 80%), and so does the entry
// `0`. In the second, `1` keeps (4, 95%) and supplies 95% to the entry `0`.
// With `disable_violation_fixes`, `1` keeps (1, 0%) in the first interaction.
constexpr const char* kFixRanAtZeroCode = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixRanAtZero;.bar:()V" 0 (0.0 0.0) (0.0 0.0))
    (if-eqz v0 :end)
    (.src_block "LFixRanAtZero;.bar:()V" 1 (1.0 0.0) (4.0 95.0))
    (if-eqz v1 :end)
    (.src_block "LFixRanAtZero;.bar:()V" 2 (1.0 80.0) (1.0 80.0))
    (const v2 0)
    (:end)
    (.src_block "LFixRanAtZero;.bar:()V" 3 (0.0 0.0) (0.0 0.0))
    (return-void)
  )
)";

// Reaching `3` requires returning from the call and passing `2`. `2` records
// 70% but has count 0. The default repair gives it count 1 and carries its 70%
// back to `1` and the entry `0`.
constexpr const char* kFixIdomSegmentsCode = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixIdomSeg;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :end)
    (.src_block "LFixIdomSeg;.bar:()V" 1 (0.0 0.0))
    (invoke-static () "LFixIdomSeg;.baz:()V")
    (.src_block "LFixIdomSeg;.bar:()V" 2 (0.0 70.0))
    (if-eqz v1 :end)
    (.src_block "LFixIdomSeg;.bar:()V" 3 (1.0 10.0))
    (const v2 0)
    (:end)
    (.src_block "LFixIdomSeg;.bar:()V" 4 (0.0 0.0))
    (return-void)
  )
)";

// Default repair in three interactions: at the entry `0`, an `appear100` of 5%
// alone shows that it ran. In the first interaction, source block `1` supplies
// 90% to the entry `0`. In the second, the entry keeps its count and gets
// (7, 90%). In the third, its own 5% is enough to mark it (1, 5%).
constexpr const char* kFixEntryCode = R"(
  (
    (load-param v0)
    (.src_block "LFixEntry;.bar:()V" 0 (0.0 5.0) (7.0 5.0) (0.0 5.0))
    (if-eqz v0 :end)
    (.src_block "LFixEntry;.bar:()V" 1 (1.0 90.0) (1.0 90.0) (0.0 0.0))
    (const v1 0)
    (:end)
    (.src_block "LFixEntry;.bar:()V" 2 (0.0 0.0) (0.0 0.0) (0.0 0.0))
    (return-void)
  )
)";

// In the try region, the call ends its block. The handler's source block `2`
// ran in 30% of runs. The path to `2` passes through `0` and `1`, so both get
// 30%. That path skips `3` after the call and `4` at `:end`. The handler's 30%
// therefore proves nothing about `3` or `4`; both keep (0, 0).
constexpr const char* kFixTryCode = R"(
  (
    (load-param v0)
    (.src_block "LFixTry;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :end)
    (.src_block "LFixTry;.bar:()V" 1 (0.0 0.0))
    (.try_start a)
    (invoke-static () "LFixTry;.baz:()V")
    (.try_end a)
    (.src_block "LFixTry;.bar:()V" 3 (0.0 0.0))
    (const v1 0)
    (:end)
    (.src_block "LFixTry;.bar:()V" 4 (0.0 0.0))
    (return-void)
    (.catch (a))
    (.src_block "LFixTry;.bar:()V" 2 (1.0 30.0))
    (return-void)
  )
)";

// Reaching the loop body (`2`) requires passing the entry (`0`) and header
// (`1`). Since 30% of runs reached the body, the entry and header both get 30%.
// A run can reach the body `2` without passing exit `3`, so the hit leaves `3`
// unchanged.
constexpr const char* kFixLoopCode = R"(
  (
    (load-param v0)
    (.src_block "LFixLoop;.bar:()V" 0 (0.0 0.0))
    (:loop)
    (.src_block "LFixLoop;.bar:()V" 1 (0.0 0.0))
    (if-eqz v0 :exit)
    (.src_block "LFixLoop;.bar:()V" 2 (1.0 30.0))
    (const v1 0)
    (goto :loop)
    (:exit)
    (.src_block "LFixLoop;.bar:()V" 3 (0.0 0.0))
    (return-void)
  )
)";

// `2` supplies 40% to the entry `0`. The basic block between them has no
// source block but still passes that bound on.
constexpr const char* kFixNoSourceBlockCode = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LFixNoSb;.bar:()V" 0 (0.0 0.0))
    (if-eqz v0 :end)
    (const v2 0)
    (if-eqz v1 :end)
    (.src_block "LFixNoSb;.bar:()V" 2 (1.0 40.0))
    (const v2 1)
    (:end)
    (.src_block "LFixNoSb;.bar:()V" 3 (0.0 0.0))
    (return-void)
  )
)";

// With consecutive source blocks chained, `0` and `1` sit at the same point,
// so `0` ran whenever `1` did.
constexpr const char* kFixChainedCode = R"(
  (
    (.src_block "LFixChained;.bar:()V" 0 (0.0 0.0))
    (.src_block "LFixChained;.bar:()V" 1 (1.0 40.0))
    (return-void)
  )
)";

std::map<uint32_t, std::vector<SourceBlock::Val>> run_fix_violations(
    const std::string& class_name, const char* code) {
  auto* method = SourceBlocksTest::create_method(class_name);
  method->set_code(assembler::ircode_from_string(code));
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  fix_violations(&cfg);
  return collect_vals_by_id(cfg);
}

using ValsById = std::map<uint32_t, std::vector<SourceBlock::Val>>;

} // namespace

TEST_F(SourceBlocksTest, fix_violations_takes_appear100_of_the_proofs) {
  EXPECT_EQ(run_fix_violations("LFixChain", kFixChainCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 90)}},
                {1, {SourceBlock::Val(1, 60)}},
                {2, {SourceBlock::Val(1, 60)}},
                {3, {SourceBlock::Val(1, 60)}},
                {4, {SourceBlock::Val(1, 60)}},
                {5, {SourceBlock::Val(1, 40)}},
                {6, {SourceBlock::Val(1, 90)}},
                {7, {SourceBlock::Val(1, 60)}},
                {8, {SourceBlock::Val(1, 40)}},
                {9, {SourceBlock::Val(1, 40)}},
                {10, {SourceBlock::Val(0, 0)}},
            }));
  for (const auto* code : {kFixIdomCode, kFixIdomCodeInverted}) {
    EXPECT_EQ(run_fix_violations("LFixIdom", code),
              (ValsById{
                  {0, {SourceBlock::Val(1, 90)}},
                  {1, {SourceBlock::Val(1, 0.2)}},
                  {2, {SourceBlock::Val(1, 0.2)}},
                  {3, {SourceBlock::Val(0, 0)}},
                  {4, {SourceBlock::Val(1, 90)}},
              }))
        << code;
  }
  EXPECT_EQ(run_fix_violations("LFixIdomRun", kFixIdomThroughRunCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 80)}},
                {1, {SourceBlock::Val(1, 80)}},
                {2, {SourceBlock::Val(1, 80)}},
                {3, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixIdomSeg", kFixIdomSegmentsCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 70)}},
                {1, {SourceBlock::Val(1, 70)}},
                {2, {SourceBlock::Val(1, 70)}},
                {3, {SourceBlock::Val(1, 10)}},
                {4, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixEntry", kFixEntryCode),
            (ValsById{
                {0,
                 {SourceBlock::Val(1, 90), SourceBlock::Val(7, 90),
                  SourceBlock::Val(1, 5)}},
                {1,
                 {SourceBlock::Val(1, 90), SourceBlock::Val(1, 90),
                  SourceBlock::Val(0, 0)}},
                {2,
                 {SourceBlock::Val(0, 0), SourceBlock::Val(0, 0),
                  SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixTry", kFixTryCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 30)}},
                {1, {SourceBlock::Val(1, 30)}},
                {2, {SourceBlock::Val(1, 30)}},
                {3, {SourceBlock::Val(0, 0)}},
                {4, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixLoop", kFixLoopCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 30)}},
                {1, {SourceBlock::Val(1, 30)}},
                {2, {SourceBlock::Val(1, 30)}},
                {3, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixNoSb", kFixNoSourceBlockCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 40)}},
                {2, {SourceBlock::Val(1, 40)}},
                {3, {SourceBlock::Val(0, 0)}},
            }));
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  EXPECT_EQ(run_fix_violations("LFixChained", kFixChainedCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 40)}},
                {1, {SourceBlock::Val(1, 40)}},
            }));
}

TEST_F(SourceBlocksTest,
       fix_violations_raises_appear100_of_a_source_block_that_ran) {
  EXPECT_EQ(run_fix_violations("LFixRanAtZero", kFixRanAtZeroCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 80), SourceBlock::Val(1, 95)}},
                {1, {SourceBlock::Val(1, 80), SourceBlock::Val(4, 95)}},
                {2, {SourceBlock::Val(1, 80), SourceBlock::Val(1, 80)}},
                {3, {SourceBlock::Val(0, 0), SourceBlock::Val(0, 0)}},
            }));
}

// With `disable_violation_fixes` set, `fix_violations` applies the entry,
// within-block and dominator fixes one after another. When the fallback repairs
// a known pair, it sets the count to 1 and keeps the percentage, even 0%. If it
// repairs an unknown value, it writes (1, 1%). A source block with a positive
// count keeps its pair.
TEST_F(SourceBlocksTest, fix_violations_with_disable_violation_fixes) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  EXPECT_EQ(run_fix_violations("LFixChain", kFixChainCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 0)}},
                {1, {SourceBlock::Val(1, 0)}},
                {2, {SourceBlock::Val(1, 10)}},
                {3, {SourceBlock::Val(1, 30)}},
                {4, {SourceBlock::Val(1, 60)}},
                {5, {SourceBlock::Val(1, 0)}},
                {6, {SourceBlock::Val(1, 90)}},
                {7, {SourceBlock::Val(1, 0)}},
                {8, {SourceBlock::Val(1, 40)}},
                {9, {SourceBlock::Val(1, 0)}},
                {10, {SourceBlock::Val(0, 0)}},
            }));
  for (const auto* code : {kFixIdomCode, kFixIdomCodeInverted}) {
    EXPECT_EQ(run_fix_violations("LFixIdom", code),
              (ValsById{
                  {0, {SourceBlock::Val(1, 0)}},
                  {1, {SourceBlock::Val(1, 1)}},
                  {2, {SourceBlock::Val(1, 0.2)}},
                  {3, {SourceBlock::Val(0, 0)}},
                  {4, {SourceBlock::Val(1, 90)}},
              }))
        << code;
  }
  EXPECT_EQ(run_fix_violations("LFixIdomRun", kFixIdomThroughRunCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 0)}},
                {1, {SourceBlock::Val(1, 10)}},
                {2, {SourceBlock::Val(1, 80)}},
                {3, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixRanAtZero", kFixRanAtZeroCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 0), SourceBlock::Val(1, 0)}},
                {1, {SourceBlock::Val(1, 0), SourceBlock::Val(4, 95)}},
                {2, {SourceBlock::Val(1, 80), SourceBlock::Val(1, 80)}},
                {3, {SourceBlock::Val(0, 0), SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixIdomSeg", kFixIdomSegmentsCode),
            (ValsById{
                {0, {SourceBlock::Val(1, 0)}},
                {1, {SourceBlock::Val(1, 0)}},
                {2, {SourceBlock::Val(1, 70)}},
                {3, {SourceBlock::Val(1, 10)}},
                {4, {SourceBlock::Val(0, 0)}},
            }));
  EXPECT_EQ(run_fix_violations("LFixEntry", kFixEntryCode),
            (ValsById{
                {0,
                 {SourceBlock::Val(1, 5), SourceBlock::Val(7, 5),
                  SourceBlock::Val(1, 5)}},
                {1,
                 {SourceBlock::Val(1, 90), SourceBlock::Val(1, 90),
                  SourceBlock::Val(0, 0)}},
                {2,
                 {SourceBlock::Val(0, 0), SourceBlock::Val(0, 0),
                  SourceBlock::Val(0, 0)}},
            }));
  ScopedConsecutiveStyle style(IRList::ConsecutiveStyle::kChain);
  EXPECT_EQ(run_fix_violations("LFixChained", kFixChainedCode),
            (ValsById{
                {0, {SourceBlock::Val(0, 0)}},
                {1, {SourceBlock::Val(1, 40)}},
            }));
}
