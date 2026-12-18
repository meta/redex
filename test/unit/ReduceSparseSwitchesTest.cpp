/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ControlFlow.h"
#include "CppUtil.h"
#include "RedexTest.h"
#include "ReduceSparseSwitchesPass.h"
#include "SourceBlocks.h"

struct ReduceSparseSwitchesTest : public RedexTest {};

TEST_F(ReduceSparseSwitchesTest, trivial_switch_case) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2))

        (:L1 50)
        (return-void)

        (:L0 0)
        (return-void)

        (:L2 100)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::trivial_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.removed_trivial_switch_cases, 1);
  EXPECT_EQ(stats.removed_trivial_switches, 0);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L0 :L1))
      (return-void)
      (:L0 0)
      (return-void)
      (:L1 100)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, trivial_switch) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0))

        (:L0 50)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::trivial_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.removed_trivial_switch_cases, 1);
  EXPECT_EQ(stats.removed_trivial_switches, 1);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, splittingEvenSizeSwitch) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3))

        (return-void)

        (:L0 0)
        (return-void)
        (:L1 50)
        (return-void)

        (:L2 100)
        (return-void)
        (:L3 101)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::splitting_transformation(
      4, 2, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.splitting_transformations, 1);
  EXPECT_EQ(stats.splitting_transformations_packed_segments, 1);
  EXPECT_EQ(stats.splitting_transformations_switch_cases_packed, 2);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L2 :L3))

      (switch v0 (:L0 :L1))
      (return-void)

      (:L0 0)
      (return-void)
      (:L1 50)
      (return-void)

      (:L2 100)
      (return-void)
      (:L3 101)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, splittingEvenSizeSwitch2) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3))

        (return-void)

        (:L0 0)
        (return-void)
        (:L1 1)
        (return-void)

        (:L2 100)
        (return-void)
        (:L3 101)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::splitting_transformation(
      4, 2, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.splitting_transformations, 1);
  EXPECT_EQ(stats.splitting_transformations_packed_segments, 2);
  EXPECT_EQ(stats.splitting_transformations_switch_cases_packed, 4);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L2 :L3))

      (switch v0 (:L0 :L1))
      (return-void)

      (:L0 100)
      (return-void)
      (:L1 101)
      (return-void)

      (:L2 0)
      (return-void)
      (:L3 1)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, splittingOddSizeSwitch) {
  // Note that we considered as for a "packed" switch any switch that is not
  // "sufficiently sparse". Or in other words: It's good enough for a packed
  // switch if at most half of the case keys in its extent are missing.
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3 :L4))

        (return-void)

        (:L0 0)
        (return-void)
        (:L1 50)
        (return-void)

        (:L2 100)
        (return-void)
        (:L3 102)
        (return-void)
        (:L4 104)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::splitting_transformation(
      5, 2, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.splitting_transformations, 1);
  EXPECT_EQ(stats.splitting_transformations_packed_segments, 1);
  EXPECT_EQ(stats.splitting_transformations_switch_cases_packed, 3);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L2 :L3 :L4))

      (switch v0 (:L0 :L1))
      (return-void)

      (:L0 0)
      (return-void)
      (:L1 50)
      (return-void)

      (:L2 100)
      (return-void)
      (:L3 102)
      (return-void)
      (:L4 104)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, splittingPerfectly) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3))

        (return-void)

        (:L0 0)
        (return-void)
        (:L1 1)
        (return-void)

        (:L2 100)
        (return-void)
        (:L3 101)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::splitting_transformation(
      4, 2, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.splitting_transformations, 1);
  EXPECT_EQ(stats.splitting_transformations_packed_segments, 2);
  EXPECT_EQ(stats.splitting_transformations_switch_cases_packed, 4);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L2 :L3))
      (switch v0 (:L0 :L1))
      (return-void)

      (:L0 100)
      (return-void)
      (:L1 101)
      (return-void)

      (:L2 0)
      (return-void)
      (:L3 1)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, multiplexing) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3 :L4))
        (return-void)

        (:L0 0)
        (return-void)
        (:L1 3)
        (return-void)
        (:L2 6)
        (return-void)
        (:L3 9)
        (return-void)
        (:L4 12)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::multiplexing_transformation(
      5, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.multiplexing.size(), 1);
  EXPECT_EQ(unordered_any(stats.multiplexing)->first, 4);
  auto& mstats = unordered_any(stats.multiplexing)->second;
  EXPECT_EQ(mstats.abandoned, 0);
  EXPECT_EQ(mstats.transformations, 1);
  EXPECT_EQ(mstats.switch_cases, 5);
  EXPECT_EQ(mstats.inefficiency, 0);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (and-int/lit v1 v0 3)
      (switch v1 (:L1 :L2 :L3 :L4))
    (:L0)
      (return-void)
    (:L1 0)
      (switch v0 (:L5 :L6))
      (goto :L0)
    (:L2 1)
      (const v1 9)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L3 2)
      (const v1 6)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L4 3)
      (const v1 3)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L5 0)
      (return-void)
    (:L6 12)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, multiplexing_shr) {
  // Almost same situation as in multiplexing test, but now all the case keys
  // are doubled, and here our algorithm figures out that we should first shift
  // the selector by 1 to get the best distribution.
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3 :L4))
        (return-void)

        (:L0 0)
        (return-void)
        (:L1 6)
        (return-void)
        (:L2 12)
        (return-void)
        (:L3 18)
        (return-void)
        (:L4 24)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::multiplexing_transformation(
      5, method->get_code()->cfg());
  method->get_code()->clear_cfg();
  // Rebuild an extra time to work around an ordering quirk in switch cases.
  method->get_code()->build_cfg();
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.multiplexing.size(), 1);
  EXPECT_EQ(unordered_any(stats.multiplexing)->first, 4);
  auto& mstats = unordered_any(stats.multiplexing)->second;
  EXPECT_EQ(mstats.abandoned, 0);
  EXPECT_EQ(mstats.transformations, 1);
  EXPECT_EQ(mstats.switch_cases, 5);
  EXPECT_EQ(mstats.inefficiency, 0);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (shr-int/lit v1 v0 1)
      (and-int/lit v1 v1 3)
      (switch v1 (:L1 :L2 :L3 :L4))
    (:L0)
      (return-void)
    (:L1 0)
      (switch v0 (:L5 :L6))
      (goto :L0)
    (:L2 1)
      (const v1 18)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L3 2)
      (const v1 12)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L4 3)
      (const v1 6)
      (if-ne v0 v1 :L0)
      (return-void)
    (:L5 0)
      (return-void)
    (:L6 24)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, multiplexing_sums_source_block_counts) {
  // Same shape as the `multiplexing` test, but with per-block SourceBlock
  // counts. Multiplexing splits the switch's traffic into M disjoint buckets,
  // so each bucket's synthetic SourceBlock must carry the SUM of the counts of
  // the case targets it routes to (plus the shared default) -- NOT a verbatim
  // copy of the whole switch's count, which would inflate total mass by ~M.
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (.src_block "LtestClass;.testMethod(:(I)V" 1 (100.0 1.0))
        (switch v0 (:L0 :L1 :L2 :L3 :L4))
        (.src_block "LtestClass;.testMethod(:(I)V" 2 (1.0 1.0))
        (return-void)

        (:L0 0)
        (.src_block "LtestClass;.testMethod(:(I)V" 3 (10.0 1.0))
        (return-void)
        (:L1 3)
        (.src_block "LtestClass;.testMethod(:(I)V" 4 (3.0 1.0))
        (return-void)
        (:L2 6)
        (.src_block "LtestClass;.testMethod(:(I)V" 5 (6.0 1.0))
        (return-void)
        (:L3 9)
        (.src_block "LtestClass;.testMethod(:(I)V" 6 (9.0 1.0))
        (return-void)
        (:L4 12)
        (.src_block "LtestClass;.testMethod(:(I)V" 7 (12.0 1.0))
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();

  auto stats = ReduceSparseSwitchesPass::multiplexing_transformation(5, cfg);
  EXPECT_EQ(stats.multiplexing.size(), 1);

  // Buckets by (key & 3): {0,12}, {9}, {6}, {3}; each bucket also routes to the
  // default. The synthetic bucket counts therefore sum to the traffic through
  // the buckets: (10+12) + 9 + 6 + 3 + 4*default(1) = 44 -- not 4*100 = 400,
  // which a verbatim clone of the switch's own count would produce.
  float synthetic_sum = 0;
  for (auto* b : cfg.blocks()) {
    source_blocks::foreach_source_block(b, [&](auto* sb) {
      if (sb->id == SourceBlock::kSyntheticId) {
        if (auto v = sb->get_val(0)) {
          synthetic_sum += *v;
        }
      }
    });
  }
  EXPECT_FLOAT_EQ(synthetic_sum, 44.0f);
}

TEST_F(ReduceSparseSwitchesTest, splittingIntoLog2ManyChunks) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)
        (switch v0 (:L0 :L1 :L2 :L3 :L4 :L5 :L6 :L7 :L8 :L9 :L10 :L11 :L12 :L13 :L14 :L15))

        (return-void)

        (:L0 0)
        (return-void)
        (:L1 1)
        (return-void)
        (:L2 2)
        (return-void)
        (:L3 3)
        (return-void)
        (:L4 4)
        (return-void)
        (:L5 5)
        (return-void)
        (:L6 6)
        (return-void)

        (:L7 50)
        (return-void)

        (:L8 100)
        (return-void)
        (:L9 101)
        (return-void)
        (:L10 102)
        (return-void)
        (:L11 103)
        (return-void)
        (:L12 104)
        (return-void)
        (:L13 105)
        (return-void)
        (:L14 106)
        (return-void)

        (:L15 150)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::splitting_transformation(
      10, 3, method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.splitting_transformations, 1);
  EXPECT_EQ(stats.splitting_transformations_packed_segments, 2);
  EXPECT_EQ(stats.splitting_transformations_switch_cases_packed, 14);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (switch v0 (:L9 :L10 :L11 :L12 :L13 :L14 :L15))
      (switch v0 (:L2 :L3 :L4 :L5 :L6 :L7 :L8))
      (switch v0 (:L0 :L1))
      (return-void)

      (:L0 150)
      (return-void)
      (:L1 50)
      (return-void)

      (:L2 106)
      (return-void)
      (:L3 105)
      (return-void)
      (:L4 104)
      (return-void)
      (:L5 103)
      (return-void)
      (:L6 102)
      (return-void)
      (:L7 101)
      (return-void)
      (:L8 100)
      (return-void)

      (:L9 6)
      (return-void)
      (:L10 5)
      (return-void)
      (:L11 4)
      (return-void)
      (:L12 3)
      (return-void)
      (:L13 2)
      (return-void)
      (:L14 1)
      (return-void)
      (:L15 0)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_sparse) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (return-void)
        (:L1 11)
        (return-void)
        (:L2 222)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :L2)
      (const v1 11)
      (if-eq v0 v1 :L1)
      (const v1 222)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (return-void)
      (:L1)
      (return-void)
      (:L2)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_very_small_packed) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (return-void)
        (:L1 1)
        (return-void)
        (:L2 2)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (if-eqz v0 :L2)
      (const v1 1)
      (if-eq v0 v1 :L1)
      (const v1 2)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (return-void)
      (:L1)
      (return-void)
      (:L2)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_add) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 10000000)
        (return-void)
        (:L1 10000011)
        (return-void)
        (:L2 10000022)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 10000000)
      (if-eq v0 v1 :L2)
      (add-int/lit v1 v1 11)
      (if-eq v0 v1 :L1)
      (add-int/lit v1 v1 11)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (return-void)
      (:L1)
      (return-void)
      (:L2)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_add_overflowing) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 1073741824)
        (return-void)
        (:L1 -2147483648)
        (return-void)
        (:L2 1073741825)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  const auto& expected_str = R"(
    (
      (load-param v0)
      (const v1 -2147483648)
      (if-eq v0 v1 :L2)
      (const v1 1073741824)
      (if-eq v0 v1 :L1)
      (add-int/lit v1 v1 1)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (return-void)
      (:L1)
      (return-void)
      (:L2)
      (return-void)
    )
  )";
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_not) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (switch v0 (:L0 :L1 :L2 :L3 :L4))
        (return-void)

        (:L0 10000000)
        (return-void)
        (:L1 10000011)
        (return-void)
        (:L2 10000022)
        (return-void)
        (:L3 10000023)
        (return-void)
        (:L4 10000024)
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 0);
  EXPECT_EQ(stats.expanded_switch_cases, 0);
}

TEST_F(ReduceSparseSwitchesTest, expand_sparse_hot_source_blocks) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (.src_block "LtestClass;.testMethod(:(I)V" 1 (1.0 1.0))
        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (.src_block "LtestClass;.testMethod(:(I)V" 2 (1.0 1.0))
        (return-void)
        (:L1 11)
        (.src_block "LtestClass;.testMethod(:(I)V" 3 (1.0 1.0))
        (return-void)
        (:L2 222)
        (.src_block "LtestClass;.testMethod(:(I)V" 4 (1.0 1.0))
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  std::ostringstream oss;
  oss << R"(
    (
      (load-param v0)
      (.src_block "LtestClass;.testMethod(:(I)V" 1 (1.0 1.0))
      (if-eqz v0 :L2)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (2.0 1.0))
      (const v1 11)
      (if-eq v0 v1 :L1)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (1.0 1.0))
      (const v1 222)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (.src_block "LtestClass;.testMethod(:(I)V" 4 (1.0 1.0))
      (return-void)
      (:L1)
      (.src_block "LtestClass;.testMethod(:(I)V" 3 (1.0 1.0))
      (return-void)
      (:L2)
      (.src_block "LtestClass;.testMethod(:(I)V" 2 (1.0 1.0))
      (return-void)
    )
  )";
  const auto& expected_str = oss.str();

  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

TEST_F(ReduceSparseSwitchesTest, expand_sparse_mixed_source_blocks) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (.src_block "LtestClass;.testMethod(:(I)V" 1 (1.0 1.0))
        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (.src_block "LtestClass;.testMethod(:(I)V" 2 (1.0 1.0))
        (return-void)
        (:L1 11)
        (.src_block "LtestClass;.testMethod(:(I)V" 3 (0.0 1.0))
        (return-void)
        (:L2 222)
        (.src_block "LtestClass;.testMethod(:(I)V" 4 (0.0 1.0))
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  std::ostringstream oss;
  oss << R"(
    (
      (load-param v0)
      (.src_block "LtestClass;.testMethod(:(I)V" 1 (1.0 1.0))
      (if-eqz v0 :L2)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (0.0 1.0))
      (const v1 11)
      (if-eq v0 v1 :L1)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (0.0 1.0))
      (const v1 222)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (.src_block "LtestClass;.testMethod(:(I)V" 4 (0.0 1.0))
      (return-void)
      (:L1)
      (.src_block "LtestClass;.testMethod(:(I)V" 3 (0.0 1.0))
      (return-void)
      (:L2)
      (.src_block "LtestClass;.testMethod(:(I)V" 2 (1.0 1.0))
      (return-void)
    )
  )";
  const auto& expected_str = oss.str();

  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}

// With `disable_violation_fixes` set, an expanded switch's fall-through block
// takes the MAX of the later targets' counts (3), as before it summed them (5).
TEST_F(ReduceSparseSwitchesTest, expand_sparse_maxes_with_fixes_disabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethodMax(:(I)V"
      (
        (load-param v0)

        (.src_block "LtestClass;.testMethodMax(:(I)V" 1 (6.0 1.0))
        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (.src_block "LtestClass;.testMethodMax(:(I)V" 2 (1.0 1.0))
        (return-void)
        (:L1 11)
        (.src_block "LtestClass;.testMethodMax(:(I)V" 3 (2.0 1.0))
        (return-void)
        (:L2 222)
        (.src_block "LtestClass;.testMethodMax(:(I)V" 4 (3.0 1.0))
        (return-void)
      )
    )
  )");
  auto* code = method->get_code();
  code->build_cfg();
  auto stats = ReduceSparseSwitchesPass::expand_transformation(code->cfg());
  code->clear_cfg();
  EXPECT_EQ(stats.expanded_transformations, 1);

  const SourceBlock* first_synthetic = nullptr;
  for (const auto& mie : *code) {
    if (mie.type == MFLOW_SOURCE_BLOCK &&
        mie.src_block->id == SourceBlock::kSyntheticId) {
      first_synthetic = mie.src_block.get();
      break;
    }
  }
  ASSERT_NE(first_synthetic, nullptr);
  EXPECT_FLOAT_EQ(first_synthetic->get_val(0).value_or(-1.0f), 3.0f);
}

TEST_F(ReduceSparseSwitchesTest,
       expand_sparse_all_cold_except_last_source_block) {
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")LtestClass;.testMethod(:(I)V"
      (
        (load-param v0)

        (.src_block "LtestClass;.testMethod(:(I)V" 1 (0.0 1.0))
        (switch v0 (:L0 :L1 :L2))
        (return-void)

        (:L0 0)
        (.src_block "LtestClass;.testMethod(:(I)V" 2 (0.0 1.0))
        (return-void)
        (:L1 11)
        (.src_block "LtestClass;.testMethod(:(I)V" 3 (0.0 1.0))
        (return-void)
        (:L2 222)
        (.src_block "LtestClass;.testMethod(:(I)V" 4 (1.0 1.0))
        (return-void)
      )
    )
  )");
  method->get_code()->build_cfg();

  auto stats = ReduceSparseSwitchesPass::expand_transformation(
      method->get_code()->cfg());
  method->get_code()->clear_cfg();

  EXPECT_EQ(stats.expanded_transformations, 1);
  EXPECT_EQ(stats.expanded_switch_cases, 3);

  std::ostringstream oss;
  oss << R"(
    (
      (load-param v0)
      (.src_block "LtestClass;.testMethod(:(I)V" 1 (0.0 1.0))
      (if-eqz v0 :L2)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (1.0 1.0))
      (const v1 11)
      (if-eq v0 v1 :L1)
      (.src_block "LtestClass;.testMethod(:(I)V" )"
      << SourceBlock::kSyntheticId << R"( (1.0 1.0))
      (const v1 222)
      (if-eq v0 v1 :L0)
      (return-void)
      (:L0)
      (.src_block "LtestClass;.testMethod(:(I)V" 4 (1.0 1.0))
      (return-void)
      (:L1)
      (.src_block "LtestClass;.testMethod(:(I)V" 3 (0.0 1.0))
      (return-void)
      (:L2)
      (.src_block "LtestClass;.testMethod(:(I)V" 2 (0.0 1.0))
      (return-void)
    )
  )";
  const auto& expected_str = oss.str();

  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), method->get_code());
}
