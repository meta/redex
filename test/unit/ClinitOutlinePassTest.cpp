/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <sstream>
#include <string>
#include <vector>

#include <gtest/gtest.h>
#include <json/value.h>

#include "ClinitOutlinePass.h"
#include "ConfigFiles.h"
#include "DeterministicContainers.h"
#include "DexAccess.h"
#include "DexClass.h"
#include "DexStore.h"
#include "IRAssembler.h"
#include "MethodProfiles.h"
#include "PassManager.h"
#include "ProguardConfiguration.h"
#include "ProguardMap.h"
#include "ProguardMatcher.h"
#include "ProguardParser.h"
#include "ReachableClasses.h"
#include "RedexTest.h"

class ClinitOutlinePassTest : public RedexTest {
 public:
  // Builds a class that models the static initializer of
  //   class C { static final int K;
  //     static { K = f(1) + f(2) + f(3) + f(4); } static int f(int x) ... }
  // applies `rules` with the ProGuard parser and matcher, marks `<clinit>`
  // hot and runs ClinitOutlinePass. Returns the class.
  DexClass* run_on_class_with_rules(const std::string& rules) {
    auto* cls = assembler::class_from_string(R"(
      (class (public) "LC;"
        (field (public static final) "LC;.K:I")
        (method (public static) "LC;.f:(I)I"
          (
            (load-param v0)
            (return v0)
          )
        )
        (method (static constructor) "LC;.<clinit>:()V"
          (
            (const v0 1)
            (invoke-static (v0) "LC;.f:(I)I")
            (move-result v0)
            (const v1 2)
            (invoke-static (v1) "LC;.f:(I)I")
            (move-result v1)
            (add-int v0 v0 v1)
            (const v1 3)
            (invoke-static (v1) "LC;.f:(I)I")
            (move-result v1)
            (add-int v0 v0 v1)
            (const v1 4)
            (invoke-static (v1) "LC;.f:(I)I")
            (move-result v1)
            (add-int v0 v0 v1)
            (sput v0 "LC;.K:I")
            (return-void)
          )
        )
      )
    )");
    Scope scope{cls};
    const ProguardMap pg_map;
    apply_deobfuscated_names({scope}, pg_map);
    keep_rules::ProguardConfiguration pg_config;
    std::istringstream rules_stream(rules);
    keep_rules::proguard_parser::parse(rules_stream, &pg_config);
    EXPECT_TRUE(pg_config.ok);
    keep_rules::process_proguard_rules(pg_map, scope, /* external */ {},
                                       pg_config,
                                       /* keep_all_annotation_classes */ false);

    DexStore store("classes");
    store.add_classes({cls});
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));

    Json::Value json_conf;
    ConfigFiles conf(json_conf);
    conf.parse_global_config();
    UnorderedMap<const DexMethodRef*, method_profiles::Stats> hot;
    hot[cls->get_clinit()] = method_profiles::Stats{};
    conf.get_method_profiles() =
        method_profiles::MethodProfiles::initialize("manual_hot", hot);

    ClinitOutlinePass pass;
    PassManager manager({&pass}, conf, RedexOptions{});
    manager.run_passes(stores, conf);
    return cls;
  }

  static bool is_outlined(const DexClass* cls) {
    const auto& methods = cls->get_dmethods();
    return std::any_of(methods.begin(), methods.end(), [](const DexMethod* m) {
      return m->get_name()->str() == "clinit$outlined";
    });
  }

  static DexField* field_k() {
    return DexField::get_field("LC;.K:I")->as_def();
  }
};

// Without a keep rule, the body moves out of `<clinit>` and `K` loses
// `final`, so the outlined method may store it.
TEST_F(ClinitOutlinePassTest, unkept_field_is_unfinalized) {
  auto* cls = run_on_class_with_rules("");
  EXPECT_TRUE(is_outlined(cls));
  EXPECT_FALSE(is_final(field_k()));
}

// A keep rule without allowshrinking may be serving code Redex does not see,
// such as reflection reading `K`'s modifiers, so `<clinit>` stays in place
// and `K` stays final.
TEST_F(ClinitOutlinePassTest, root_field_stays_final) {
  auto* cls = run_on_class_with_rules("-keep class C { static int K; }");
  ASSERT_TRUE(root(field_k()));
  EXPECT_FALSE(is_outlined(cls));
  EXPECT_TRUE(is_final(field_k()));
}

// `allowobfuscation` lets Redex rename `K`, but reflection may still find it
// without its name, so it stays final too.
TEST_F(ClinitOutlinePassTest, allowobfuscation_field_stays_final) {
  auto* cls = run_on_class_with_rules(
      "-keep,allowobfuscation class C { static int K; }");
  ASSERT_TRUE(root(field_k()));
  ASSERT_TRUE(can_rename(field_k()));
  EXPECT_FALSE(is_outlined(cls));
  EXPECT_TRUE(is_final(field_k()));
}

// A field kept only by `-keepnames` (`-keep,allowshrinking`) is not a root,
// but `keep_allows_changes` is false for it, so it stays final as well.
TEST_F(ClinitOutlinePassTest, keepnames_field_stays_final) {
  auto* cls =
      run_on_class_with_rules("-keep,allowshrinking class C { static int K; }");
  ASSERT_FALSE(root(field_k()));
  ASSERT_FALSE(can_rename(field_k()));
  EXPECT_FALSE(is_outlined(cls));
  EXPECT_TRUE(is_final(field_k()));
}

// A rule with both allowshrinking and allowobfuscation protects `K` no more
// than no rule does, so the pass outlines `<clinit>` and unfinalizes it.
TEST_F(ClinitOutlinePassTest,
       allowshrinking_allowobfuscation_field_is_unfinalized) {
  auto* cls = run_on_class_with_rules(
      "-keep,allowshrinking,allowobfuscation class C { static int K; }");
  ASSERT_TRUE(keep_allows_changes(field_k()));
  EXPECT_TRUE(is_outlined(cls));
  EXPECT_FALSE(is_final(field_k()));
}
