/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include <gtest/gtest.h>

#include "HotColdMethodSpecializingPass.h"

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "CppUtil.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "InitClassesWithSideEffects.h"
#include "PassManager.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Resolver.h"
#include "Show.h"
#include "Shrinker.h"
#include "SourceBlocks.h"

class HotColdMethodSpecializingTest : public RedexTest {
 public:
  // The pass splits a method only when all supertypes of its class and of that
  // class's subtypes are defined, as `java.lang.Object` is in an app's library.
  HotColdMethodSpecializingTest() {
    ClassCreator object_creator(type::java_lang_Object());
    object_creator.create()->set_external();
  }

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
    const Scope scope{cls};
    HotColdMethodSpecializingPass::Naming naming(scope);
    HotColdMethodSpecializingPass::Stats stats;
    DexMethod* cold_copy{nullptr};
    stats = HotColdMethodSpecializingPass::analyze_and_specialize(
        config, /* iteration */ 42, naming, method, &cold_copy);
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

namespace {

// A method to split, with a hot and a cold path.
constexpr const char* kSplitBar = R"(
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

} // namespace

TEST_F(HotColdMethodSpecializingTest, BasicHotColdSpecialization) {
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
  auto res = test("(I)I", kSplitBar, config, after, cold_after);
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

namespace {

// A method to split whose cold path stores to a field, so that only the call
// to the cold copy keeps the store.
constexpr const char* kSplitStoringBar = R"(
  (
    (load-param v0)
    (load-param v1)
    (.src_block "LSub;.bar:(II)V" 1 (0.5 0.5))
    (if-eqz v0 :cold)

    (.src_block "LSub;.bar:(II)V" 2 (0.5 0.5))
    (return-void)
  (:cold)
    (.src_block "LSub;.bar:(II)V" 3 (0 0))
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (sput v1 "LSub;.f:I")
    (return-void)
  ))";

// The method that `bar`'s hot code calls.
DexMethodRef* called_cold_copy(DexMethod* bar) {
  for (const auto& mie : cfg::InstructionIterable(bar->get_code()->cfg())) {
    if (mie.insn->has_method()) {
      return mie.insn->get_method();
    }
  }
  return nullptr;
}

} // namespace

// A class may already have a method with the name the pass gives a cold copy,
// such as `int bar$hcms$42(int x) { return x; }` written in the source. The
// cold copy takes another name, and the existing method keeps its code.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotOverwriteAnExistingMethod) {
  auto [cls, bar] = create("(I)I", kSplitBar);
  const auto* existing_code = "((load-param v0) (return v0))";
  auto* existing_ref =
      DexMethod::make_method(cls->get_type()->str_copy() + ".bar$hcms$42:(I)I");
  auto existing_ir = assembler::ircode_from_string(existing_code);
  auto* existing = existing_ref->make_concrete(
      ACC_PUBLIC | ACC_STATIC, std::move(existing_ir), /* is_virtual */ false);
  cls->add_method(existing);
  bar->get_code()->build_cfg();
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  ASSERT_NE(cold_copy, existing);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42r$0");
  EXPECT_EQ(called_cold_copy(bar), cold_copy);
  auto expected_ir = assembler::ircode_from_string(existing_code);
  EXPECT_EQ(assembler::to_string(existing->get_code()),
            assembler::to_string(expected_ir.get()));
}

// Code can call a method of the class that the input does not define, such as
// `bar$hcms$42(int)` of an older version of the class. Defining the cold copy
// under that name would make such calls run it, so it takes another name.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeTheNameOfAMissingMethod) {
  auto [cls, bar] = create("(I)I", kSplitBar);
  auto* missing =
      DexMethod::make_method(cls->get_type()->str_copy() + ".bar$hcms$42:(I)I");
  bar->get_code()->build_cfg();
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  EXPECT_NE(cold_copy, missing);
  EXPECT_FALSE(missing->is_def());
  EXPECT_EQ(called_cold_copy(bar), cold_copy);
}

// Code can also call such a method through a subclass, such as
// `Sub.bar$hcms$42(int)` where `Sub extends Foo` and no class defines that
// method. Defining the cold copy in `Foo` under that name would make such
// calls run it, so it takes another name.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeTheNameOfAMissingMethodOfASubclass) {
  auto [cls, bar] = create("(I)I", kSplitBar);
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_creator(sub_type);
  sub_creator.set_super(cls->get_type());
  auto* sub = sub_creator.create();
  auto* missing = DexMethod::make_method("LSub;.bar$hcms$42:(I)I");
  bar->get_code()->build_cfg();
  const Scope scope{cls, sub};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42r$0");
  EXPECT_FALSE(missing->is_def());
  EXPECT_EQ(called_cold_copy(bar), cold_copy);
  // As in `HotColdMethodSpecializingPass::run_pass`.
  cls->add_method(cold_copy);
  EXPECT_EQ(resolve_method(missing, MethodSearch::Static), nullptr);
}

// A subclass's method with the same name and types, such as a second
// `static int bar(int x)` in `Sub extends Foo`, gets a cold copy of the same
// name in the subclass. The reference either analysis makes does not count
// against the other's cold copy, so the names are the same whichever analysis
// runs first: the parameter says whether `Foo`'s runs first. The name exists
// before the pass runs, as in a string constant, so that both analyses check
// it against the types.
class HotColdMethodSpecializingOrderTest
    : public HotColdMethodSpecializingTest,
      public ::testing::WithParamInterface<bool> {};

TEST_P(HotColdMethodSpecializingOrderTest,
       ColdCopyNameDoesNotDependOnTheOrderOfAnalyses) {
  DexString::make_string("bar$hcms$42");
  auto [cls, bar] = create("(I)I", kSplitBar);
  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_creator(sub_type);
  sub_creator.set_super(cls->get_type());
  auto* sub_bar_ref = DexMethod::make_method("LSub;.bar:(I)I");
  auto sub_bar_ir = assembler::ircode_from_string(kSplitBar);
  auto* sub_bar = sub_bar_ref->make_concrete(
      ACC_PUBLIC | ACC_STATIC, std::move(sub_bar_ir), /* is_virtual */ false);
  sub_bar->set_deobfuscated_name(show(sub_bar));
  sub_creator.add_method(sub_bar);
  auto* sub = sub_creator.create();
  bar->get_code()->build_cfg();
  sub_bar->get_code()->build_cfg();
  const Scope scope{cls, sub};
  HotColdMethodSpecializingPass::Naming naming(scope);
  auto analyze = [&](DexMethod* method) {
    DexMethod* cold_copy{nullptr};
    const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
        defaultConfig(), /* iteration */ 42, naming, method, &cold_copy);
    EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
    return cold_copy;
  };

  DexMethod* cold_copy{nullptr};
  DexMethod* sub_cold_copy{nullptr};
  if (GetParam()) {
    cold_copy = analyze(bar);
    sub_cold_copy = analyze(sub_bar);
  } else {
    sub_cold_copy = analyze(sub_bar);
    cold_copy = analyze(bar);
  }

  ASSERT_NE(cold_copy, nullptr);
  ASSERT_NE(sub_cold_copy, nullptr);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42");
  EXPECT_EQ(sub_cold_copy->get_name()->str(), "bar$hcms$42");
}

INSTANTIATE_TEST_SUITE_P(ParentFirstAndChildFirst,
                         HotColdMethodSpecializingOrderTest,
                         ::testing::Bool(),
                         [](const ::testing::TestParamInfo<bool>& info) {
                           return info.param ? "ParentFirst" : "ChildFirst";
                         });

// A method with the same name but other parameter types, such as
// `long bar$hcms$42(long x)`, is an overload, not a clash: the cold copy keeps
// its usual name.
TEST_F(HotColdMethodSpecializingTest, ColdCopyKeepsItsNameBesideAnOverload) {
  auto [cls, bar] = create("(I)I", kSplitBar);
  auto* overload_ref =
      DexMethod::make_method(cls->get_type()->str_copy() + ".bar$hcms$42:(J)J");
  auto overload_ir =
      assembler::ircode_from_string("((load-param-wide v0) (return-wide v0))");
  auto* overload = overload_ref->make_concrete(
      ACC_PUBLIC | ACC_STATIC, std::move(overload_ir), /* is_virtual */ false);
  cls->add_method(overload);
  bar->get_code()->build_cfg();
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42");
}

// A superclass may declare a static method with the name the pass would give a
// cold copy, such as `static void bar$hcms$42(int x, int y) {}`, which the
// configuration may mark as free of side effects. The hot code calls the cold
// copy through the subclass. Under that name, the shrinker would take the call
// for a call to the superclass's method and delete it, and with it the cold
// path's store. So the cold copy takes another name, and the call stays.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeTheNameOfAnInheritedMethod) {
  auto* super_type = DexType::make_type("LSuper;");
  ClassCreator super_creator(super_type);
  super_creator.set_super(type::java_lang_Object());
  auto* inherited_ref = DexMethod::make_method("LSuper;.bar$hcms$42:(II)V");
  auto inherited_ir = assembler::ircode_from_string(
      "((load-param v0) (load-param v1) (return-void))");
  auto* inherited = inherited_ref->make_concrete(
      ACC_PUBLIC | ACC_STATIC, std::move(inherited_ir), /* is_virtual */ false);
  inherited->rstate.set_assumenosideeffects();
  super_creator.add_method(inherited);
  auto* super_cls = super_creator.create();

  auto* sub_type = DexType::make_type("LSub;");
  ClassCreator sub_creator(sub_type);
  sub_creator.set_super(super_type);
  auto* f =
      DexField::make_field("LSub;.f:I")->make_concrete(ACC_PUBLIC | ACC_STATIC);
  sub_creator.add_field(f);
  auto* bar_ref = DexMethod::make_method("LSub;.bar:(II)V");
  auto bar_ir = assembler::ircode_from_string(kSplitStoringBar);
  auto* bar = bar_ref->make_concrete(ACC_PUBLIC | ACC_STATIC, std::move(bar_ir),
                                     /* is_virtual */ false);
  bar->set_deobfuscated_name(show(bar));
  sub_creator.add_method(bar);
  auto* sub_cls = sub_creator.create();

  DexStore store("store");
  store.add_classes({super_cls, sub_cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  ConfigFiles conf(Json::nullValue);
  // As in `HotColdMethodSpecializingPass::run_pass`.
  shrinker::ShrinkerConfig shrinker_config;
  shrinker_config.run_const_prop = true;
  shrinker_config.run_cse = false;
  shrinker_config.run_copy_prop = true;
  shrinker_config.run_local_dce = true;
  shrinker_config.compute_pure_methods = false;
  shrinker::Shrinker shrinker(stores, scope, init_classes_with_side_effects,
                              conf, shrinker_config, /* min_sdk */ 0);
  bar->get_code()->build_cfg();
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy, &shrinker);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42r$0");
  auto* called = called_cold_copy(bar);
  ASSERT_NE(called, nullptr);
  EXPECT_EQ(resolve_method(called, MethodSearch::Static), cold_copy);
  auto cold_insns = cfg::InstructionIterable(cold_copy->get_code()->cfg());
  EXPECT_TRUE(std::any_of(
      cold_insns.begin(), cold_insns.end(), [&](const MethodItemEntry& mie) {
        return mie.insn->opcode() == OPCODE_SPUT && mie.insn->get_field() == f;
      }));
}

namespace {

// A method to split that is private and not static, so that its hot code calls
// the cold copy with invoke-direct.
constexpr const char* kSplitPrivateBar = R"(
  (
    (load-param-object v0)
    (load-param v1)
    (.src_block "LFoo;.bar:(I)I" 1 (0.5 0.5))
    (if-eqz v1 :cold)

    (.src_block "LFoo;.bar:(I)I" 2 (0.5 0.5))
    (return v1)
  (:cold)
    (.src_block "LFoo;.bar:(I)I" 3 (0 0))
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
    (add-int v1 v1 v1)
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

// Creates `interface <name> extends <supers...>`.
DexClass* create_interface(const std::string& name,
                           const std::vector<DexType*>& supers = {}) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  creator.set_super(type::java_lang_Object());
  for (auto* super : supers) {
    creator.add_interface(super);
  }
  return creator.create();
}

// Creates `class <name> extends <super> implements <interfaces...>`.
DexClass* create_class(const std::string& name,
                       DexType* super,
                       const std::vector<DexType*>& interfaces = {}) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(super);
  for (auto* intf : interfaces) {
    creator.add_interface(intf);
  }
  return creator.create();
}

// Adds the instance method `int <name>(int x) { return x; }` with `access` to
// `cls`, as a default method of an interface when `is_virtual` is set.
DexMethod* add_identity_method(DexClass* cls,
                               const std::string& name,
                               DexAccessFlags access,
                               bool is_virtual) {
  auto* method =
      DexMethod::make_method(cls->get_type()->str_copy() + "." + name + ":(I)I")
          ->make_concrete(access,
                          assembler::ircode_from_string(
                              "((load-param-object v0) (load-param v1) "
                              "(return v1))"),
                          is_virtual);
  cls->add_method(method);
  return method;
}

// Adds the public static method `descriptor` with `code` to `cls`.
void add_static_method(DexClass* cls,
                       const std::string& descriptor,
                       const std::string& code) {
  cls->add_method(DexMethod::make_method(descriptor)
                      ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                      assembler::ircode_from_string(code),
                                      /* is_virtual */ false));
}

// Adds `static int bar(int x)`, with a hot and a cold path, to `cls`.
DexMethod* add_split_bar(DexClass* cls) {
  auto* bar = DexMethod::make_method(cls->get_type()->str_copy() + ".bar:(I)I")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                  assembler::ircode_from_string(kSplitBar),
                                  /* is_virtual */ false);
  bar->set_deobfuscated_name(show(bar));
  cls->add_method(bar);
  bar->get_code()->build_cfg();
  return bar;
}

// The name of the cold copy that splitting `bar` makes, or "" for none.
std::string split(const Scope& scope, DexMethod* bar) {
  HotColdMethodSpecializingPass::Naming naming(scope);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      HotColdMethodSpecializingTest::defaultConfig(), /* iteration */ 42,
      naming, bar, &cold_copy);
  if (cold_copy == nullptr) {
    return "";
  }
  EXPECT_EQ(called_cold_copy(bar), cold_copy);
  return cold_copy->get_name()->str_copy();
}

} // namespace

// `Class.getMethod` takes only a name and parameter types, and looks at the
// methods a class declares before the ones it inherits. Take `Base` with
// `public static int bar$hcms$42(int x)` and
// `public static Object bar$hcms$42r$0(int x)`, and `Foo extends Base` with
// `public static int bar(int x)`. A public static cold copy
// `int bar$hcms$42r$0(int x)` in `Foo` would change what
// `Foo.class.getMethod("bar$hcms$42r$0", int.class)` returns from `Base`'s
// method to the cold copy. So the cold copy takes the name after that.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeANameDeclaredWithAnotherReturnType) {
  auto* base = create_class("LBase;", type::java_lang_Object());
  add_static_method(base, "LBase;.bar$hcms$42:(I)I",
                    "((load-param v0) (return v0))");
  add_static_method(base, "LBase;.bar$hcms$42r$0:(I)Ljava/lang/Object;",
                    "((load-param v0) (const v1 0) (return-object v1))");
  auto* cls = create_class("LFoo;", base->get_type());
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{base, cls}, bar), "bar$hcms$42r$1");
}

// A private method that is not static, such as `private int bar(int x)`, may
// share its class with a method of the name its cold copy would get, such as
// `private int bar$hcms$42(int x)`. The cold copy, which the hot code calls
// with invoke-direct, takes another name, and the existing method keeps its
// code.
TEST_F(HotColdMethodSpecializingTest,
       PrivateColdCopyDoesNotOverwriteAnExistingMethod) {
  auto* cls = create_class("LPrivateFoo;", type::java_lang_Object());
  auto* bar =
      DexMethod::make_method("LPrivateFoo;.bar:(I)I")
          ->make_concrete(ACC_PRIVATE,
                          assembler::ircode_from_string(kSplitPrivateBar),
                          /* is_virtual */ false);
  bar->set_deobfuscated_name(show(bar));
  cls->add_method(bar);
  auto* existing = add_identity_method(cls, "bar$hcms$42", ACC_PRIVATE,
                                       /* is_virtual */ false);
  const auto existing_code = assembler::to_string(existing->get_code());
  bar->get_code()->build_cfg();
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 1u);
  ASSERT_NE(cold_copy, nullptr);
  ASSERT_NE(cold_copy, existing);
  EXPECT_EQ(cold_copy->get_name()->str(), "bar$hcms$42r$0");
  auto hot_insns = cfg::InstructionIterable(bar->get_code()->cfg());
  EXPECT_TRUE(std::any_of(hot_insns.begin(), hot_insns.end(),
                          [&](const MethodItemEntry& mie) {
                            return mie.insn->opcode() == OPCODE_INVOKE_DIRECT &&
                                   mie.insn->get_method() == cold_copy;
                          }));
  EXPECT_EQ(assembler::to_string(existing->get_code()), existing_code);
}

// An interface the class implements may declare a default method with the name
// the pass would give a cold copy, such as `default int bar$hcms$42(int x)` in
// `interface I`, where `Foo implements I`. `Foo.class.getMethod("bar$hcms$42",
// int.class)` finds that default method, but would find a public static cold
// copy of that name first. So the cold copy takes another name.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeTheNameOfAnInterfaceDefaultMethod) {
  auto* intf = create_interface("LI;");
  add_identity_method(intf, "bar$hcms$42", ACC_PUBLIC, /* is_virtual */ true);
  auto* cls =
      create_class("LFoo;", type::java_lang_Object(), {intf->get_type()});
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{intf, cls}, bar), "bar$hcms$42r$0");
}

// Only a subclass may implement that interface, as in
// `Sub extends Foo implements I`. `Sub.class.getMethod` searches `Foo` before
// `I`, so it would find a public static cold copy in `Foo` instead of `I`'s
// default method. So the cold copy takes another name here too.
TEST_F(HotColdMethodSpecializingTest,
       ColdCopyDoesNotTakeTheNameOfADefaultMethodOfASubclassInterface) {
  auto* intf = create_interface("LI;");
  add_identity_method(intf, "bar$hcms$42", ACC_PUBLIC, /* is_virtual */ true);
  auto* cls = create_class("LFoo;", type::java_lang_Object());
  auto* sub = create_class("LSub;", cls->get_type(), {intf->get_type()});
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{intf, cls, sub}, bar), "bar$hcms$42r$0");
}

// The method to split may be a static method of an interface, such as
// `static int bar(int x)` in `interface SubI extends SuperI`, where `SuperI`
// declares `default int bar$hcms$42(int x)`.
// `SubI.class.getMethod("bar$hcms$42", int.class)` finds the public default
// method on `SuperI`. A public static copy in `SubI` would hide it from that
// lookup, so the copy takes another name.
TEST_F(HotColdMethodSpecializingTest,
       InterfaceColdCopyDoesNotTakeTheNameOfASuperinterfaceMethod) {
  auto* super_intf = create_interface("LSuperI;");
  add_identity_method(super_intf, "bar$hcms$42", ACC_PUBLIC,
                      /* is_virtual */ true);
  auto* intf = create_interface("LSubI;", {super_intf->get_type()});
  auto* bar = add_split_bar(intf);

  EXPECT_EQ(split(Scope{super_intf, intf}, bar), "bar$hcms$42r$0");
}

// Code may refer to a method of such a name through a subinterface or a class
// implementing one, although no class defines it, such as
// `SubSubI.bar$hcms$42(int)` where `interface SubSubI extends SubI`, and
// `Impl.bar$hcms$42r$0(int)` where `Impl implements SubSubI`. Each of these
// names is taken, so the cold copy takes the next one.
TEST_F(HotColdMethodSpecializingTest,
       InterfaceColdCopyDoesNotTakeTheNameOfAMissingMethodOfASubtype) {
  auto* intf = create_interface("LSubI;");
  auto* sub_intf = create_interface("LSubSubI;", {intf->get_type()});
  auto* impl =
      create_class("LImpl;", type::java_lang_Object(), {sub_intf->get_type()});
  auto* missing_through_intf =
      DexMethod::make_method("LSubSubI;.bar$hcms$42:(I)I");
  auto* missing_through_impl =
      DexMethod::make_method("LImpl;.bar$hcms$42r$0:(I)I");
  auto* bar = add_split_bar(intf);

  EXPECT_EQ(split(Scope{intf, sub_intf, impl}, bar), "bar$hcms$42r$1");
  EXPECT_FALSE(missing_through_intf->is_def());
  EXPECT_FALSE(missing_through_impl->is_def());
}

// When a superclass is missing from the input, its methods are unknown, so no
// name can be shown to be free, and the pass does not split the method.
TEST_F(HotColdMethodSpecializingTest, NoColdCopyWhenASuperclassIsNotDefined) {
  auto* cls = create_class("LFoo;", DexType::make_type("LMissingSuper;"));
  auto* bar = add_split_bar(cls);
  const auto code = show(bar->get_code()->cfg());
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);

  DexMethod* cold_copy{nullptr};
  const auto stats = HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, bar, &cold_copy);

  EXPECT_EQ(stats.methods_with_unknown_supertypes, 1u);
  EXPECT_EQ(stats.methods_with_efficient_cold_frontier, 0u);
  EXPECT_EQ(cold_copy, nullptr);
  EXPECT_EQ(show(bar->get_code()->cfg()), code);
}

// The same holds for a supertype of a subclass that is missing from the input,
// such as `MissingI` in `Sub extends Foo implements MissingI`: lookups through
// `Sub` would find a public static cold copy in `Foo` before a method of
// `MissingI`.
TEST_F(HotColdMethodSpecializingTest,
       NoColdCopyWhenAnInterfaceOfASubclassIsNotDefined) {
  auto* cls = create_class("LFoo;", type::java_lang_Object());
  auto* sub = create_class("LSub;", cls->get_type(),
                           {DexType::make_type("LMissingI;")});
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{cls, sub}, bar), "");
}

// The subclass may be an external class, such as `Ext` in
// `Ext extends Foo implements MissingI` from a library that the external check
// allows to extend `Foo`. It is not in the scope, but its missing supertype
// still counts.
TEST_F(HotColdMethodSpecializingTest,
       NoColdCopyWhenAnInterfaceOfAnExternalSubclassIsNotDefined) {
  auto* cls = create_class("LFoo;", type::java_lang_Object());
  auto* ext = create_class("LExt;", cls->get_type(),
                           {DexType::make_type("LMissingI;")});
  ext->set_external();
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{cls}, bar), "");
}

// A supertype missing from the input counts however far below the class the
// subtype is, such as `MissingK` in `SubSub extends Sub implements J`, where
// `Sub extends Foo` and `interface J extends MissingK`. The method is not
// split, and no name is even tried.
TEST_F(HotColdMethodSpecializingTest,
       NoColdCopyWhenASuperinterfaceOfAnIndirectSubclassIsNotDefined) {
  auto* intf = create_interface("LJ;", {DexType::make_type("LMissingK;")});
  auto* cls = create_class("LFoo;", type::java_lang_Object());
  auto* sub = create_class("LSub;", cls->get_type());
  auto* sub_sub = create_class("LSubSub;", sub->get_type(), {intf->get_type()});
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{intf, cls, sub, sub_sub}, bar), "");
  EXPECT_EQ(DexString::get_string("bar$hcms$42"), nullptr);
}

// A name may exist before the pass runs without any method of that name, such
// as `"bar$hcms$42"` in a string constant. It is still free.
TEST_F(HotColdMethodSpecializingTest, ColdCopyTakesANameThatOnlyAStringHas) {
  DexString::make_string("bar$hcms$42");
  auto* cls = create_class("LFoo;", type::java_lang_Object());
  auto* sub = create_class("LSub;", cls->get_type());
  auto* bar = add_split_bar(cls);

  EXPECT_EQ(split(Scope{cls, sub}, bar), "bar$hcms$42");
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
  const Scope scope{type_class(method->get_class())};
  HotColdMethodSpecializingPass::Naming naming(scope);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      config, /* iteration */ 42, naming, method, &cold_copy);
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
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, method, &cold_copy);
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
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, method, &cold_copy);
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
  const Scope scope{cls};
  HotColdMethodSpecializingPass::Naming naming(scope);
  DexMethod* cold_copy{nullptr};
  HotColdMethodSpecializingPass::analyze_and_specialize(
      defaultConfig(), /* iteration */ 42, naming, method, &cold_copy);
  ASSERT_NE(cold_copy, nullptr);
}

namespace {

// The code of `<cls>.<name>(int)`, with a hot path and a cold path long enough
// to pass the pass's default size check.
std::string make_split_code(const std::string& cls, const std::string& name) {
  const auto method = cls + "." + name + ":(I)I";
  std::string code = "((load-param v0)\n";
  code += "(.src_block \"" + method + "\" 1 (0.5 0.5))\n";
  code += "(if-nez v0 :cold)\n";
  code += "(.src_block \"" + method + "\" 2 (0.5 0.5))\n";
  code += "(return v0)\n";
  code += "(:cold)\n";
  code += "(.src_block \"" + method + "\" 3 (0 0))\n";
  for (int i = 0; i < 40; i++) {
    code += "(add-int v0 v0 v0)\n";
  }
  code += "(return v0))";
  return code;
}

std::vector<std::string> get_dmethod_names(const DexClass* cls) {
  std::vector<std::string> names;
  for (const auto* method : cls->get_dmethods()) {
    names.push_back(method->get_name()->str_copy());
  }
  return names;
}

} // namespace

// `DexMethodRef::change` renames a method in place, so a pass that renames
// methods leaves its class's method list out of order: here `m0`, ..., `m7`
// become `h`, ..., `a`. Where a cold copy lands in such a list depends on the
// cold copies added to it before. All classes below have the same methods,
// which the pass splits in parallel, one method per unit of work, so they end
// up with the same method list only if the pass adds every class's cold copies
// in an order that does not depend on the order in which the analyses finish.
TEST_F(HotColdMethodSpecializingTest,
       MethodListDoesNotDependOnTheOrderOfAnalyses) {
  constexpr size_t kClasses = 16;
  constexpr size_t kMethods = 8;
  Scope scope;
  for (size_t c = 0; c < kClasses; c++) {
    const auto cls_name = "LSameMethods" + std::to_string(c) + ";";
    ClassCreator creator(DexType::make_type(cls_name));
    creator.set_super(type::java_lang_Object());
    std::vector<DexMethod*> methods;
    for (size_t i = 0; i < kMethods; i++) {
      const auto name = "m" + std::to_string(i);
      auto code =
          assembler::ircode_from_string(make_split_code(cls_name, name));
      auto* method =
          DexMethod::make_method(cls_name + "." + name + ":(I)I")
              ->make_concrete(ACC_PUBLIC | ACC_STATIC, std::move(code),
                              /* is_virtual */ false);
      creator.add_method(method);
      methods.push_back(method);
    }
    scope.push_back(creator.create());
    for (size_t i = 0; i < kMethods; i++) {
      const std::string new_name(1, static_cast<char>('a' + kMethods - 1 - i));
      methods[i]->change(
          DexMethodSpec(nullptr, DexString::make_string(new_name), nullptr),
          /* rename_on_collision */ false);
      methods[i]->set_deobfuscated_name(show(methods[i]));
      methods[i]->get_code()->build_cfg();
    }
  }
  ASSERT_EQ(get_dmethod_names(scope.front()),
            (std::vector<std::string>{"h", "g", "f", "e", "d", "c", "b", "a"}));
  DexStore store("classes");
  store.add_classes(scope);
  DexStoresVector stores{store};
  HotColdMethodSpecializingPass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();

  manager.run_passes(stores, conf);

  const auto expected = get_dmethod_names(scope.front());
  EXPECT_EQ(expected.size(), 2 * kMethods);
  for (const auto* cls : scope) {
    EXPECT_EQ(get_dmethod_names(cls), expected) << SHOW(cls);
  }
}
