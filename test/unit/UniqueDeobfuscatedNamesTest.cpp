/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <json/value.h>
#include <string>
#include <utility>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexStore.h"
#include "Pass.h"
#include "PassManager.h"
#include "RedexTest.h"

namespace {

class NoOpPass : public Pass {
 public:
  NoOpPass() : Pass("NoOpPass") {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {}
};

struct UniqueDeobfuscatedNamesTest : public RedexTest {
  // A class `name` whose methods `m0`, `m1`, ... and static fields `f0`,
  // `f1`, ... are deobfuscated to the given names.
  static DexClass* make_class(const std::string& name,
                              const std::vector<std::string>& method_names,
                              const std::vector<std::string>& field_names) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC);
    for (size_t i = 0; i < method_names.size(); ++i) {
      auto* method =
          DexMethod::make_method(name + ".m" + std::to_string(i) + ":()V")
              ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                              /* is_virtual */ false);
      method->set_deobfuscated_name(method_names[i]);
      creator.add_method(method);
    }
    for (size_t i = 0; i < field_names.size(); ++i) {
      auto* field = DexField::make_field(name + ".f" + std::to_string(i) + ":I")
                        ->make_concrete(ACC_PUBLIC | ACC_STATIC);
      field->set_deobfuscated_name(field_names[i]);
      creator.add_field(field);
    }
    return creator.create();
  }

  // Runs one pass with the check after each pass over one dex of `classes`.
  static void run(const std::vector<DexClass*>& classes) {
    Json::Value json(Json::objectValue);
    json["check_unique_deobfuscated_names"]["run_after_each_pass"] = true;
    ConfigFiles config(json);
    config.parse_global_config();
    NoOpPass pass;
    PassManager manager({&pass}, config);
    DexStore store("classes");
    store.add_classes(classes);
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);
  }
};

} // namespace

TEST_F(UniqueDeobfuscatedNamesTest, unique_names_pass) {
  EXPECT_NO_FATAL_FAILURE(
      run({make_class("LUnique1;",
                      {"LOrig1;.a:()V", "LOrig1;.b:()V"},
                      {"LOrig1;.x:I", "LOrig1;.y:I"}),
           make_class("LUnique2;", {"LOrig2;.a:()V"}, {"LOrig2;.x:I"})}));
}

// The report names the first method, in scope order, that repeats an earlier
// name, and the earlier one.
TEST_F(UniqueDeobfuscatedNamesTest, duplicate_method_names_fail) {
  auto* first = make_class("LDupM1;", {"LOrigM;.a:()V", "LOrigM;.b:()V"}, {});
  auto* second = make_class(
      "LDupM2;", {"LOrigM;.c:()V", "LOrigM;.b:()V", "LOrigM;.a:()V"}, {});
  EXPECT_EXIT(run({first, second}),
              ::testing::ExitedWithCode(EXIT_FAILURE),
              "ABORT! \\[NoOpPass\\] Duplicate deobfuscated method name: "
              "LOrigM;\\.b:\\(\\)V\nfor LDupM2;\\.m1:\\(\\)V\n vs "
              "LDupM1;\\.m1:\\(\\)V");
}

TEST_F(UniqueDeobfuscatedNamesTest, duplicate_field_names_fail) {
  auto* first = make_class("LDupF1;", {}, {"LOrigF;.x:I", "LOrigF;.y:I"});
  auto* second =
      make_class("LDupF2;", {}, {"LOrigF;.z:I", "LOrigF;.y:I", "LOrigF;.x:I"});
  EXPECT_EXIT(run({first, second}),
              ::testing::ExitedWithCode(EXIT_FAILURE),
              "ABORT! \\[NoOpPass\\] Duplicate deobfuscated field name: "
              "LOrigF;\\.y:I\nfor LDupF2;\\.f1:I\n vs LDupF1;\\.f1:I");
}

// A duplicate method name is reported before any duplicate field name, even
// when the duplicate field comes first in scope order.
TEST_F(UniqueDeobfuscatedNamesTest, duplicate_method_names_are_reported_first) {
  auto* first = make_class("LDupB1;", {"LOrigB;.a:()V"}, {"LOrigB;.x:I"});
  auto* second = make_class("LDupB2;", {}, {"LOrigB;.x:I"});
  auto* third = make_class("LDupB3;", {"LOrigB;.a:()V"}, {});
  EXPECT_EXIT(run({first, second, third}),
              ::testing::ExitedWithCode(EXIT_FAILURE),
              "ABORT! \\[NoOpPass\\] Duplicate deobfuscated method name: "
              "LOrigB;\\.a:\\(\\)V\nfor LDupB3;\\.m0:\\(\\)V\n vs "
              "LDupB1;\\.m0:\\(\\)V");
}
