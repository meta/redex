/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <json/json.h>

#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RenameClassesV2.h"

using ::testing::AllOf;
using ::testing::HasSubstr;
using ::testing::StartsWith;
using ::testing::ThrowsMessage;

namespace {

constexpr const char* kRenamable =
    "Lcom/facebook/redextest/RenameClassesV2Renamable;";
constexpr const char* kReservedPackages =
    "one-letter packages from S to Z hold only the names this pass gives";

// Matches the pass's failure for types in reserved packages that names
// `descriptor`.
auto reserved_package_failure(const char* descriptor) {
  return ThrowsMessage<RedexException>(
      AllOf(HasSubstr(kReservedPackages), HasSubstr(descriptor)));
}

class RenameClassesV2Test : public RedexIntegrationTest {
 protected:
  DexClass* renamable = nullptr;

  void SetUp() override {
    renamable = find_class(*classes, kRenamable);
    ASSERT_NE(renamable, nullptr);
  }

  void run_renamer(const Json::Value& pass_config) {
    Json::Value config;
    config["RenameClassesPassV2"] = pass_config;
    run_passes({new RenameClassesPassV2()}, nullptr, config);
  }

  void add_field_of_type(const char* type_name) {
    auto* field = DexField::make_field(renamable->get_type(),
                                       DexString::make_string("field"),
                                       DexType::make_type(type_name))
                      ->make_concrete(ACC_STATIC);
    renamable->add_field(field);
  }

  // Adds an empty class named `descriptor` to the first dex.
  DexClass* add_class(const char* descriptor) {
    ClassCreator creator(DexType::make_type(descriptor));
    creator.set_super(type::java_lang_Object());
    auto* cls = creator.create();
    stores.at(0).get_dexen().at(0).push_back(cls);
    return cls;
  }
};

TEST_F(RenameClassesV2Test, RenamableClassInRenamedPackageFails) {
  // Renamable classes are rejected too: in a reserved package an input name
  // can equal a generated one.
  add_class("LT/Foo;");
  EXPECT_THAT([&] { run_renamer(Json::objectValue); },
              reserved_package_failure("LT/Foo;"));
  // Nothing was renamed.
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, KeptClassInRenamedPackageFails) {
  constexpr const char* kKept = "LT/Foo;";
  add_class(kKept);
  Json::Value pass_config;
  pass_config["dont_rename_specific"].append(kKept);
  EXPECT_THAT([&] { run_renamer(pass_config); },
              reserved_package_failure(kKept));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, KeptClassInRenamedSubpackageFails) {
  // Neither a renamed class nor shaped like one, but in the reserved package.
  constexpr const char* kKept = "LZ/sub/LongName;";
  add_class(kKept);
  Json::Value pass_config;
  pass_config["dont_rename_specific"].append(kKept);
  EXPECT_THAT([&] { run_renamer(pass_config); },
              reserved_package_failure(kKept));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, ExternalTypeInRenamedPackageFails) {
  // No class defines LS/LongType;, and nothing references it but as an array
  // element type.
  add_field_of_type("[LS/LongType;");
  EXPECT_THAT([&] { run_renamer(Json::objectValue); },
              reserved_package_failure("[LS/LongType;"));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, CodeReferenceInRenamedPackageFails) {
  // Only an instruction references LT/Code;.
  auto* method =
      DexMethod::make_method(std::string(kRenamable) + ".codeRef:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                          assembler::ircode_from_string(R"(
            (
              (const-class "LT/Code;")
              (move-result-pseudo-object v0)
              (return-void)
            )
          )"),
                          /* is_virtual */ false);
  renamable->add_method(method);
  EXPECT_THAT([&] { run_renamer(Json::objectValue); },
              reserved_package_failure("LT/Code;"));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, UnreferencedTypeInRenamedPackageIsFine) {
  DexType::make_type("LT/Unused;");
  run_renamer(Json::objectValue);
  EXPECT_THAT(renamable->str(), StartsWith("LX/"));
}

TEST_F(RenameClassesV2Test, OneLetterPackageBelowTopLevelIsFine) {
  // Only the top-level package is reserved.
  auto* nested = add_class("Lcom/example/T/Foo;");
  run_renamer(Json::objectValue);
  EXPECT_THAT(nested->str(), StartsWith("LX/"));
  EXPECT_THAT(renamable->str(), StartsWith("LX/"));
}

TEST_F(RenameClassesV2Test, KeptClassInOtherOneLetterPackageIsFine) {
  constexpr const char* kKept = "LR/Foo;";
  auto* kept = add_class(kKept);
  Json::Value pass_config;
  pass_config["dont_rename_specific"].append(kKept);
  run_renamer(pass_config);
  EXPECT_EQ(kept->str(), kKept);
  EXPECT_THAT(renamable->str(), StartsWith("LX/"));
}

} // namespace
