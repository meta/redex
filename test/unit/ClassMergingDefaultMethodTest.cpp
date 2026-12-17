/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <gtest/gtest.h>

#include "ClassMergingTestFixture.h"
#include "DexClass.h"
#include "DexVersion.h"
#include "IRCode.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "StableClassKey.h"
#include "TypeUtil.h"

using namespace class_merging_test;

namespace {

constexpr const char* kReversed =
    "Ljava/util/Comparator;.reversed:()"
    "Ljava/util/Comparator;";

constexpr const char* kThenComparing =
    "Ljava/util/Comparator;.thenComparing:(Ljava/util/Comparator;)"
    "Ljava/util/Comparator;";

constexpr std::string_view kReversedOverride = R"(
  (method (public) "$CLS.reversed:()Ljava/util/Comparator;"
   (
    (load-param-object v0)
    (return-object v0)
   )
  )
)";

constexpr std::string_view kThenComparingOverride = R"(
  (method (public) "$CLS.thenComparing:(Ljava/util/Comparator;)Ljava/util/Comparator;"
   (
    (load-param-object v0)
    (load-param-object v1)
    (return-object v1)
   )
  )
)";

// Three comparators, of which only A and B override the framework's default
// method `Comparator.reversed()`. If all three merge into one class, the
// dispatch must fall back to the default method for C with an invoke-super,
// which only dex 037 and later allow. Before dex 037, C's part of the split has
// one class, below the default `min_count` of 2, so C stays unmerged.
class ClassMergingDefaultMethodTest : public ClassMergingTest {
 protected:
  void SetUp() override {
    m_scope = create_empty_scope();
    // The comparators' ctors call Object's, which RefChecker only accepts
    // when it is defined, as it is in real builds.
    auto* object_ctor = dynamic_cast<DexMethod*>(
        DexMethod::make_method("Ljava/lang/Object;.<init>:()V"));
    object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    object_ctor->set_virtual(false);
    object_ctor->set_external();
    type_class(type::java_lang_Object())->add_method(object_ctor);

    auto* comparator = create_class(
        DexType::make_type("Ljava/util/Comparator;"), type::java_lang_Object(),
        {}, ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT,
        /* external */ true);
    for (const auto* name : {kReversed, kThenComparing}) {
      auto* default_meth =
          dynamic_cast<DexMethod*>(DexMethod::make_method(name));
      default_meth->set_access(ACC_PUBLIC);
      default_meth->set_virtual(true);
      default_meth->set_external();
      comparator->add_method(default_meth);
    }
    m_extra_api = std::string(
                      "Ljava/util/Comparator; 1537 Ljava/lang/Object; 0 2 0\n"
                      "  M ") +
                  kReversed + " 1\n  M " + kThenComparing + " 1\n";

    m_a = make_comparator("Lcom/dm/A;", /* overrides */ true);
    m_b = make_comparator("Lcom/dm/B;", /* overrides */ true);
    m_c = make_comparator("Lcom/dm/C;", /* overrides */ false);
  }

  DexClass* make_comparator(const char* name, bool overrides) {
    return make_subclass(name, type::java_lang_Object(),
                         {DexType::make_type("Ljava/util/Comparator;")},
                         overrides);
  }

  DexClass* make_subclass(const char* name,
                          DexType* super,
                          const std::vector<DexType*>& interfaces,
                          bool overrides) {
    auto* cls =
        create_internal_class(DexType::make_type(name), super, interfaces);
    m_scope.push_back(cls);
    add_ctor(cls);
    if (overrides) {
      add_method(
          cls, ir(kReversedOverride, {{"$CLS", cls->get_type()->str_copy()}}));
    }
    return cls;
  }

  static Json::Value model(const char* root = "Ljava/util/Comparator;") {
    Json::Value model;
    model["name"] = "Dflt";
    model["class_name_prefix"] = "Dflt";
    model["roots"].append(root);
    model["include_primary_dex"] = true;
    return model;
  }

  bool contains_class(const DexClass* cls) const {
    return std::find(m_scope.begin(), m_scope.end(), cls) != m_scope.end();
  }

  // The invoke-super instructions in the scope that name an interface method.
  std::vector<std::string> interface_invoke_supers() const {
    std::vector<std::string> res;
    for (const auto* cls : m_scope) {
      for (const auto* method : cls->get_all_methods()) {
        const auto* code = method->get_code();
        if (code == nullptr) {
          continue;
        }
        for (const auto& mie : InstructionIterable(*code)) {
          if (mie.insn->opcode() != OPCODE_INVOKE_SUPER) {
            continue;
          }
          const auto* callee_cls =
              type_class(mie.insn->get_method()->get_class());
          if (callee_cls != nullptr && is_interface(callee_cls)) {
            res.push_back(show(method) + ": " + show(mie.insn));
          }
        }
      }
    }
    return res;
  }

  DexClass* m_a{nullptr};
  DexClass* m_b{nullptr};
  DexClass* m_c{nullptr};
};

} // namespace

TEST_F(ClassMergingDefaultMethodTest, Dex035MergesOnlyClassesOverridingAlike) {
  m_input_dex_version = dex_version::kBaseline;

  auto metrics = run_merging({model()});

  EXPECT_FALSE(contains_class(m_a));
  EXPECT_FALSE(contains_class(m_b));
  EXPECT_TRUE(contains_class(m_c));
  EXPECT_EQ(metrics["Dflt_default_method_split_groups"], 1);
  EXPECT_EQ(metrics["Dflt_default_method_dropped"], 1);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});

  // The merger carries both members for the stable-class-key file.
  const auto* merger = stable_class_key::merger_of(m_a);
  ASSERT_NE(merger, nullptr);
  EXPECT_EQ(stable_class_key::merger_of(m_b), merger);
  auto members = stable_class_key::merged_members(merger);
  EXPECT_EQ(members.size(), 2u);
  EXPECT_NE(std::find(members.begin(), members.end(), m_a), members.end());
  EXPECT_NE(std::find(members.begin(), members.end(), m_b), members.end());
  // The class the pass left unmerged is no member.
  EXPECT_EQ(stable_class_key::merger_of(m_c), nullptr);
}

TEST_F(ClassMergingDefaultMethodTest, Dex037FallsBackToTheDefaultMethod) {
  m_input_dex_version = dex_version::kDefaultMethods;

  auto metrics = run_merging({model()});

  EXPECT_FALSE(contains_class(m_a));
  EXPECT_FALSE(contains_class(m_b));
  EXPECT_FALSE(contains_class(m_c));
  EXPECT_EQ(metrics.count("Dflt_default_method_split_groups"), 0);
  const auto invoke_supers = interface_invoke_supers();
  ASSERT_EQ(invoke_supers.size(), 1);
  EXPECT_NE(invoke_supers[0].find(kReversed), std::string::npos)
      << invoke_supers[0];
}

// A mergeable with a static field keeps its class for that field. Its
// constructor moves into the merger, but the class still exists, so it is not
// recorded as absorbed.
TEST_F(ClassMergingDefaultMethodTest, ClassKeptForItsStaticPartIsNoMember) {
  m_input_dex_version = dex_version::kDefaultMethods;
  auto* count_ref = DexField::make_field("Lcom/dm/C;.count:I");
  auto* count = count_ref->make_concrete(ACC_PUBLIC | ACC_STATIC);
  m_c->add_field(count);

  run_merging({model()});

  EXPECT_FALSE(contains_class(m_a));
  EXPECT_TRUE(contains_class(m_c));
  // Its instance part moved into the merger: its constructor is gone.
  EXPECT_TRUE(m_c->get_ctors().empty());
  const auto* merger = stable_class_key::merger_of(m_a);
  ASSERT_NE(merger, nullptr);
  EXPECT_EQ(stable_class_key::merger_of(m_c), nullptr);
  auto members = stable_class_key::merged_members(merger);
  EXPECT_EQ(std::find(members.begin(), members.end(), m_c), members.end());
}

// The same comparators, but their superclass implements Comparator without
// defining reversed(), so the overrides in A and B belong to the virtual scope
// rooted at Base:
//   abstract class Base implements Comparator {}
//   class A extends Base { Comparator reversed() { ... } }
//   class B extends Base { Comparator reversed() { ... } }
//   class C extends Base {}
// The split counts these overrides too, so C stays apart.
TEST_F(ClassMergingDefaultMethodTest,
       Dex035SplitsSubclassesOfAnInterfaceImplementor) {
  m_input_dex_version = dex_version::kBaseline;
  auto* comparator = DexType::make_type("Ljava/util/Comparator;");
  auto* base = make_subclass("Lcom/dm/sub/Base;", type::java_lang_Object(),
                             {comparator}, /* overrides */ false);
  base->set_access(base->get_access() | ACC_ABSTRACT);
  auto* a = make_subclass("Lcom/dm/sub/A;", base->get_type(), {},
                          /* overrides */ true);
  auto* b = make_subclass("Lcom/dm/sub/B;", base->get_type(), {},
                          /* overrides */ true);
  auto* c = make_subclass("Lcom/dm/sub/C;", base->get_type(), {},
                          /* overrides */ false);

  auto metrics = run_merging({model("Lcom/dm/sub/Base;")});

  EXPECT_FALSE(contains_class(a));
  EXPECT_FALSE(contains_class(b));
  EXPECT_TRUE(contains_class(c));
  EXPECT_EQ(metrics["Dflt_default_method_split_groups"], 1);
  EXPECT_EQ(metrics["Dflt_default_method_dropped"], 1);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});
}

// Base's private reversed() is a direct method, which the reversed() of A and
// B do not override, so they still override Comparator.reversed() and C stays
// apart:
//   abstract class Base { private Comparator reversed() { ... } }
//   class A extends Base implements Comparator { Comparator reversed() {...} }
//   class B extends Base implements Comparator { Comparator reversed() {...} }
//   class C extends Base implements Comparator {}
TEST_F(ClassMergingDefaultMethodTest,
       Dex035SplitsDespiteAPrivateSuperclassMethod) {
  m_input_dex_version = dex_version::kBaseline;
  auto* comparator = DexType::make_type("Ljava/util/Comparator;");
  auto* base = make_subclass("Lcom/dm/priv/Base;", type::java_lang_Object(), {},
                             /* overrides */ false);
  base->set_access(base->get_access() | ACC_ABSTRACT);
  add_method(base, R"(
    (method (private) "Lcom/dm/priv/Base;.reversed:()Ljava/util/Comparator;"
     (
      (load-param-object v0)
      (const v1 0)
      (return-object v1)
     )
    )
  )");
  auto* a = make_subclass("Lcom/dm/priv/A;", base->get_type(), {comparator},
                          /* overrides */ true);
  auto* b = make_subclass("Lcom/dm/priv/B;", base->get_type(), {comparator},
                          /* overrides */ true);
  auto* c = make_subclass("Lcom/dm/priv/C;", base->get_type(), {comparator},
                          /* overrides */ false);

  auto metrics = run_merging({model("Lcom/dm/priv/Base;")});

  EXPECT_FALSE(contains_class(a));
  EXPECT_FALSE(contains_class(b));
  EXPECT_TRUE(contains_class(c));
  EXPECT_EQ(metrics["Dflt_default_method_split_groups"], 1);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});
}

// Base implements Comparator and defines reversed(), so the dispatch falls back
// to Base.reversed(), a method of a class, not of an interface, and nothing is
// split:
//   abstract class Base implements Comparator { Comparator reversed() {...} }
//   class A extends Base { Comparator reversed() { ... } }
//   class B extends Base { Comparator reversed() { ... } }
//   class C extends Base {}
TEST_F(ClassMergingDefaultMethodTest,
       Dex035MergesWhenASuperclassDefinesTheMethod) {
  m_input_dex_version = dex_version::kBaseline;
  auto* comparator = DexType::make_type("Ljava/util/Comparator;");
  auto* base = make_subclass("Lcom/dm/def/Base;", type::java_lang_Object(),
                             {comparator}, /* overrides */ true);
  base->set_access(base->get_access() | ACC_ABSTRACT);
  auto* a = make_subclass("Lcom/dm/def/A;", base->get_type(), {},
                          /* overrides */ true);
  auto* b = make_subclass("Lcom/dm/def/B;", base->get_type(), {},
                          /* overrides */ true);
  auto* c = make_subclass("Lcom/dm/def/C;", base->get_type(), {},
                          /* overrides */ false);

  auto metrics = run_merging({model("Lcom/dm/def/Base;")});

  EXPECT_FALSE(contains_class(a));
  EXPECT_FALSE(contains_class(b));
  EXPECT_FALSE(contains_class(c));
  EXPECT_EQ(metrics.count("Dflt_default_method_split_groups"), 0);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});
}

// When every comparator overrides reversed(), the dispatch needs no fallback,
// so nothing is split.
TEST_F(ClassMergingDefaultMethodTest, Dex035MergesWhenAllOverride) {
  m_input_dex_version = dex_version::kBaseline;
  add_method(m_c,
             ir(kReversedOverride, {{"$CLS", m_c->get_type()->str_copy()}}));

  auto metrics = run_merging({model()});

  EXPECT_FALSE(contains_class(m_a));
  EXPECT_FALSE(contains_class(m_b));
  EXPECT_FALSE(contains_class(m_c));
  EXPECT_EQ(metrics.count("Dflt_default_method_split_groups"), 0);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});
}

// The split compares the whole set of default methods a comparator overrides:
// D and E also override thenComparing(), so they merge apart from A and B, and
// F, which overrides neither method, stays unmerged.
TEST_F(ClassMergingDefaultMethodTest,
       Dex035SplitsByTheSetOfOverriddenDefaultMethods) {
  m_input_dex_version = dex_version::kBaseline;
  add_method(m_c,
             ir(kReversedOverride, {{"$CLS", m_c->get_type()->str_copy()}}));
  auto* d = make_comparator("Lcom/dm/D;", /* overrides */ true);
  auto* e = make_comparator("Lcom/dm/E;", /* overrides */ true);
  for (auto* cls : {d, e}) {
    add_method(cls, ir(kThenComparingOverride,
                       {{"$CLS", cls->get_type()->str_copy()}}));
  }
  auto* f = make_comparator("Lcom/dm/F;", /* overrides */ false);

  auto metrics = run_merging({model()});

  for (const auto* cls : {m_a, m_b, m_c, d, e}) {
    EXPECT_FALSE(contains_class(cls)) << show(cls);
  }
  EXPECT_TRUE(contains_class(f));
  EXPECT_EQ(metrics["Dflt_merger_class_generated"], 2);
  EXPECT_EQ(metrics["Dflt_default_method_split_groups"], 1);
  EXPECT_EQ(metrics["Dflt_default_method_dropped"], 1);
  EXPECT_EQ(interface_invoke_supers(), std::vector<std::string>{});
}
