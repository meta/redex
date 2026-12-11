/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <map>
#include <memory>

#include <gtest/gtest.h>

#include "HotColdMethodSpecializingPass.h"

#include "ControlFlow.h"
#include "CppUtil.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"

class HotColdMethodSpecializingTest : public RedexTest {
 public:
  static std::pair<DexClass*, DexMethod*> create(const std::string& sig,
                                                 const std::string& code_str) {
    // Create a totally new class.
    size_t c = s_counter.fetch_add(1);
    std::string name = std::string("LFoo") + std::to_string(c) + ";";
    ClassCreator cc{DexType::make_type(name)};
    cc.set_super(type::java_lang_Object());

    auto* m =
        DexMethod::make_method(name + ".bar:" + sig)
            ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                            assembler::ircode_from_string(code_str), false);
    m->set_deobfuscated_name(show(m));
    cc.add_method(m);
    return std::make_pair(cc.create(), m);
  }

  static std::string replace_count(const std::string& str, DexMethod* m) {
    const std::string replacement = "LFoo;";
    const auto needle = m->get_class()->str();
    std::string res = str;
    for (;;) {
      size_t i = res.find(needle);
      if (i == std::string::npos) {
        break;
      }
      res.replace(i, needle.length(), replacement);
    }
    return res;
  }

  static std::pair<std::string, std::string> pair(std::string l,
                                                  std::string r) {
    return std::make_pair(std::move(l), std::move(r));
  }

  static HotColdMethodSpecializingPass::Config defaultConfig() {
    HotColdMethodSpecializingPass::Config config;
    // set some low limits...
    config.threshold_factor = 2;
    config.threshold_offset = 4;
    return config;
  }

  static ::testing::AssertionResult test(
      const std::string& sig,
      const std::string& code_str,
      const HotColdMethodSpecializingPass::Config& config,
      const std::string& expected,
      const std::string& expected_cold = "") {
    auto [cls, method] = create(sig, code_str);
    method->get_code()->build_cfg();
    HotColdMethodSpecializingPass::Stats stats;
    DexMethod* cold_copy{nullptr};
    stats = HotColdMethodSpecializingPass::analyze_and_specialize(
        config, /* iteration */ 42, method, &cold_copy);
    if (expected.empty()) {
      if (cold_copy != nullptr) {
        return ::testing::AssertionFailure() << "Unexpected cold copy";
      }
      return ::testing::AssertionSuccess();
    }

    if (cold_copy == nullptr) {
      return ::testing::AssertionFailure() << "Missing cold copy";
    }
    method->get_code()->cfg().simplify();
    method->get_code()->clear_cfg();
    std::string out_str =
        replace_count(assembler::to_string(method->get_code()), method);
    auto exp_ir = assembler::ircode_from_string(expected);
    std::string exp_str = assembler::to_string(exp_ir.get());
    if (out_str != exp_str) {
      return ::testing::AssertionFailure()
             << "Actual:\n" + out_str + "\nExpected:\n" + exp_str;
    }
    auto* cold_code = cold_copy->get_code();
    cold_code->cfg().simplify();
    cold_code->clear_cfg();
    std::string cold_out_str =
        replace_count(assembler::to_string(cold_code), cold_copy);
    auto cold_exp_ir = assembler::ircode_from_string(expected_cold);
    std::string cold_exp_str = assembler::to_string(cold_exp_ir.get());
    if (cold_out_str != cold_exp_str) {
      return ::testing::AssertionFailure()
             << "Actual:\n" + cold_out_str + "\nExpected:\n" + cold_exp_str;
    }

    return ::testing::AssertionSuccess();
  }

 private:
  static std::atomic<size_t> s_counter;
};
std::atomic<size_t> HotColdMethodSpecializingTest::s_counter{0};

TEST_F(HotColdMethodSpecializingTest, NoBasicHotColdSpecialization) {
  // Size of cold code in relation to hot code is not big enough,
  const auto* before = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
      (if-eqz v0 :cold)

      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:cold)
      (.src_block "LFoo;.bar:(I)I" 3 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (return v0)
    ))";
  const auto* after = "";
  auto config = defaultConfig();
  auto res = test("(I)I", before, config, after);
  ASSERT_TRUE(res);
}

TEST_F(HotColdMethodSpecializingTest, NoImpurePathHotColdSpecialization) {
  // An impure path to the cold code disqualifies this example from hot-cold
  // specialization.
  const auto* before = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))

    (:L0)
      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (if-eqz v0 :cold)

      (.src_block "LFoo;.bar:(I)I" 3 (0.5 0.5))
      (sput v0 "LClass;.static:I")
      (goto :L0)

    (:cold)
      (.src_block "LFoo;.bar:(I)I" 4 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (return v0)
    ))";
  const auto* after = "";
  auto config = defaultConfig();
  auto res = test("(I)I", before, config, after);
  ASSERT_TRUE(res);
}

TEST_F(HotColdMethodSpecializingTest, BasicHotColdSpecialization) {
  const auto* before = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
      (if-eqz v0 :cold)

      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:cold)
      (.src_block "LFoo;.bar:(I)I" 3 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (return v0)
    ))";
  const auto* after = R"(
      (
        (load-param v0)
        (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
        (move v1 v0)
        (if-eqz v0 :L0)
        (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
        (return v0)

        (:L0)
        (.src_block "LFoo;.bar:(I)I" 4294967295 (0 0))
        (invoke-static (v1) "LFoo;.bar$hcms$42:(I)I")
        (move-result v2)
        (.src_block "LFoo;.bar:(I)I" 4294967295 (0 0))
        (return v2)
    ))";
  const auto* cold_after = R"(
      (
        (load-param v0)
        (.src_block "LFoo;.bar:(I)I" 1 (0.000000 0.000000))
        (if-eqz v0 :L0)
        (.src_block "LFoo;.bar:(I)I" 4294967295 (0.000000 0.000000))
        (unreachable v1)
        (throw v1)

      (:L0)
        (.src_block "LFoo;.bar:(I)I" 3 (0.000000 0.000000))
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (return v0)
    ))";
  auto config = defaultConfig();
  auto res = test("(I)I", before, config, after, cold_after);
  ASSERT_TRUE(res);
}

TEST_F(HotColdMethodSpecializingTest, MutableHeapReadingHotColdSpecialization) {
  // When the "pure" hot prefix involves reading mutable heap memory, we must
  // not insert "unreachable" instructions in the cold method.
  const auto* before = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
      (sget "LFoo;.a:I")
      (move-result-pseudo v0)
      (if-eqz v0 :cold)

      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:cold)
      (.src_block "LFoo;.bar:(I)I" 3 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (return v0)
    ))";
  const auto* after = R"(
      (
        (load-param v0)
        (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
        (move v1 v0)
        (sget "LFoo;.a:I")
        (move-result-pseudo v0)
        (if-eqz v0 :L0)
        (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
        (return v0)

        (:L0)
        (.src_block "LFoo;.bar:(I)I" 4294967295 (0 0))
        (invoke-static (v1) "LFoo;.bar$hcms$42:(I)I")
        (move-result v2)
        (.src_block "LFoo;.bar:(I)I" 4294967295 (0 0))
        (return v2)
    ))";
  const auto* cold_after = R"(
      (
        (load-param v0)
        (.src_block "LFoo;.bar:(I)I" 1 (0.000000 0.000000))
        (sget "LFoo;.a:I")
        (move-result-pseudo v0)
        (if-eqz v0 :L0)

        (.src_block "LFoo;.bar:(I)I" 2 (0.000000 0.000000))
        (return v0)

      (:L0)
        (.src_block "LFoo;.bar:(I)I" 3 (0.000000 0.000000))
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (add-int v0 v0 v0)
        (return v0)
    ))";
  auto config = defaultConfig();
  auto res = test("(I)I", before, config, after, cold_after);
  ASSERT_TRUE(res);
}

// A method handle call in the hot prefix may do anything, so the prefix is not
// pure and must not be run again by a cold copy.
TEST_F(HotColdMethodSpecializingTest, InvokePolymorphicInHotPrefixIsImpure) {
  const auto* before = R"(
    (
      (load-param-object v0)
      (load-param v1)
      (.src_block "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;I)I" 1 (0.5 0.5))
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (if-eqz v1 :cold)

      (.src_block "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;I)I" 2 (0.5 0.5))
      (return v1)
    (:cold)
      (.src_block "LFoo;.bar:(Ljava/lang/invoke/MethodHandle;I)I" 3 (0 0))
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (add-int v1 v1 v1)
      (return v1)
    ))";
  auto res =
      test("(Ljava/lang/invoke/MethodHandle;I)I", before, defaultConfig(), "");
  ASSERT_TRUE(res);
}

namespace {

// The largest value each source block id carries in any interaction, over
// every copy of it in `cfg`.
void collect_max_values(const cfg::ControlFlowGraph& cfg,
                        std::map<uint32_t, float>* max_values) {
  for (const auto* block : cfg.blocks()) {
    source_blocks::foreach_source_block(block, [&](const auto* sb) {
      auto val = source_blocks::max_val_over_interactions(sb).value_or(0);
      auto [it, inserted] = max_values->emplace(sb->id, val);
      if (!inserted) {
        it->second = std::max(it->second, val);
      }
    });
  }
}

// Specializes `method` and checks that each source block that ran in any
// interaction keeps a positive value in at least one remaining copy, in the
// hot method or the cold copy.
::testing::AssertionResult keeps_executed_blocks_hot(
    DexMethod* method, const HotColdMethodSpecializingPass::Config& config) {
  method->get_code()->build_cfg();
  std::map<uint32_t, float> before;
  collect_max_values(method->get_code()->cfg(), &before);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      config, /* iteration */ 42, method, &cold_copy);
  std::map<uint32_t, float> after;
  collect_max_values(method->get_code()->cfg(), &after);
  if (cold_copy != nullptr) {
    collect_max_values(cold_copy->get_code()->cfg(), &after);
  }
  for (auto [id, val] : before) {
    auto it = after.find(id);
    if (val > 0 && it != after.end() && it->second == 0) {
      return ::testing::AssertionFailure()
             << "source block " << id << " ran (" << val
             << ") but reads 0 after specialization; cold copy: "
             << (cold_copy != nullptr ? show(cold_copy->get_code()->cfg())
                                      : std::string("none"));
    }
  }
  return ::testing::AssertionSuccess();
}

} // namespace

TEST_F(HotColdMethodSpecializingTest, HotLoopThatNeverReturnsKeepsItsProfile) {
  // Block 3 is a hot loop that never returns (a worker's run loop). It cannot
  // reach a return, but it runs.
  const auto* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)V" 1 (1.0 1.0))
      (if-eqz v0 :loop)
      (.src_block "LFoo;.bar:(I)V" 2 (0.5 0.5))
      (return-void)
    (:loop)
      (.src_block "LFoo;.bar:(I)V" 3 (0.5 0.5))
      (invoke-static () "LFoo;.work:()V")
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (goto :loop)
    ))";
  auto [cls, method] = create("(I)V", code);
  ASSERT_TRUE(keeps_executed_blocks_hot(method, defaultConfig()));
}

namespace {

// Block 3 throws, and runs: exceptions as control flow.
constexpr const char* kHotThrowPathCode = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (1.0 1.0))
      (if-eqz v0 :throw)
      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:throw)
      (.src_block "LFoo;.bar:(I)I" 3 (0.5 0.5))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v1)
    ))";

} // namespace

TEST_F(HotColdMethodSpecializingTest, HotThrowPathKeepsItsProfile) {
  auto [cls, method] = create("(I)I", kHotThrowPathCode);
  ASSERT_TRUE(keeps_executed_blocks_hot(method, defaultConfig()));
}

// With `disable_violation_fixes` set, a block that cannot reach a return is
// cold whatever its values: the throw path of `kHotThrowPathCode`, which ran,
// goes to the cold copy, where its source block reads 0.
TEST_F(HotColdMethodSpecializingTest, HotThrowPathIsSplitOffWithFixesDisabled) {
  g_redex->disable_violation_fixes = true;
  ScopeGuard restore{[]() { g_redex->disable_violation_fixes = false; }};
  auto [cls, method] = create("(I)I", kHotThrowPathCode);
  method->get_code()->build_cfg();
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, method, &cold_copy);
  ASSERT_NE(cold_copy, nullptr);
  std::map<uint32_t, float> hot_values;
  collect_max_values(method->get_code()->cfg(), &hot_values);
  EXPECT_EQ(hot_values.count(3), 0u);
  const SourceBlock* cold_throw_sb{nullptr};
  for (auto* block : cold_copy->get_code()->cfg().blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    if (sb != nullptr && sb->id == 3) {
      cold_throw_sb = sb;
    }
  }
  ASSERT_NE(cold_throw_sb, nullptr);
  EXPECT_EQ(cold_throw_sb->get_val(0), std::optional<float>{0.0f});
}

TEST_F(HotColdMethodSpecializingTest,
       HotPureLoopThatNeverReturnsStaysInTheHotPrefix) {
  // Block 3 is a pure loop that ran and never returns; its exit, block 4,
  // never ran and throws. The split happens at block 4, behind the loop.
  const auto* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (1.0 1.0))
      (if-eqz v0 :spin)
      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:spin)
      (.src_block "LFoo;.bar:(I)I" 3 (0.5 0.5))
      (add-int/lit v0 v0 -1)
      (if-nez v0 :spin)
      (.src_block "LFoo;.bar:(I)I" 4 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v1)
    ))";
  auto [cls, method] = create("(I)I", code);
  method->get_code()->build_cfg();
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, method, &cold_copy);
  ASSERT_NE(cold_copy, nullptr);
  std::map<uint32_t, float> hot_values;
  collect_max_values(method->get_code()->cfg(), &hot_values);
  auto it = hot_values.find(3);
  ASSERT_NE(it, hot_values.end()) << "the loop left the hot method";
  EXPECT_EQ(it->second, 0.5f);
  EXPECT_EQ(hot_values.count(4), 0u);
}

TEST_F(HotColdMethodSpecializingTest, ColdThrowPathIsSplitOff) {
  // The same method as `HotThrowPathKeepsItsProfile`, but the profile shows
  // that block 3 never ran: its throw path goes to the cold copy.
  const auto* code = R"(
    (
      (load-param v0)
      (.src_block "LFoo;.bar:(I)I" 1 (1.0 1.0))
      (if-eqz v0 :throw)
      (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
      (return v0)
    (:throw)
      (.src_block "LFoo;.bar:(I)I" 3 (0 0))
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (new-instance "Ljava/lang/RuntimeException;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/RuntimeException;.<init>:()V")
      (throw v1)
    ))";
  auto [cls, method] = create("(I)I", code);
  method->get_code()->build_cfg();
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, method, &cold_copy);
  ASSERT_NE(cold_copy, nullptr);
}
