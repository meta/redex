/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <fstream>
#include <memory>
#include <sstream>
#include <string>

#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <json/json.h>

#include "Creators.h"
#include "DexClass.h"
#include "DexOutput.h"
#include "DexPosition.h"
#include "IRAssembler.h"
#include "RedexException.h"
#include "RedexResources.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#ifdef HAS_PROTOBUF
#include "BundleTestUtils.h"
#endif
#include "RenameClassesV2.h"

using ::testing::AllOf;
using ::testing::HasSubstr;
using ::testing::Not;
using ::testing::StartsWith;
using ::testing::ThrowsMessage;

namespace {

constexpr const char* kRenamable =
    "Lcom/facebook/redextest/RenameClassesV2Renamable;";
constexpr const char* kReservedPackages =
    "one-letter packages from S to Z hold only the names this pass gives";

// Matches the pass's failure for reserved packages that names `name`: a type
// of the input or a `package_prefix`.
auto reserved_package_failure(const char* name) {
  return ThrowsMessage<RedexException>(
      AllOf(HasSubstr(kReservedPackages), HasSubstr(name)));
}

class RenameClassesV2Test : public RedexIntegrationTest {
 protected:
  DexClass* renamable = nullptr;

  void SetUp() override {
    renamable = find_class(*classes, kRenamable);
    ASSERT_NE(renamable, nullptr);
  }

  // Runs the pass; `apk_dir`, when given, is the config's apk_dir.
  void run_renamer(const Json::Value& pass_config,
                   const std::string& apk_dir = "") {
    Json::Value config;
    config["RenameClassesPassV2"] = pass_config;
    if (!apk_dir.empty()) {
      config["apk_dir"] = apk_dir;
    }
    run_passes({new RenameClassesPassV2()}, nullptr, config);
  }

  void add_field_of_type(const char* type_name) {
    auto* field = DexField::make_field(renamable->get_type(),
                                       DexString::make_string("field"),
                                       DexType::make_type(type_name))
                      ->make_concrete(ACC_STATIC);
    renamable->add_field(field);
  }

  // Writes the first dex as the dex writer of a Redex run does, and returns
  // the class rename map that it wrote.
  std::string write_class_rename_map() {
    auto& dex = stores.at(0).get_dexen().at(0);
    std::unique_ptr<PositionMapper> mapper(PositionMapper::make(""));
    write_classes_to_dex(get_configfiles_out_dir() + "/classes.dex", &dex,
                         std::make_shared<GatheredTypes>(&dex), 0,
                         &stores.at(0).get_name(), 0, *conf, mapper.get(),
                         DebugInfoKind::NoCustomSymbolication, nullptr, nullptr,
                         nullptr, "dex\n035");
    std::ifstream in(conf->metafile("redex-class-rename-map.txt"));
    std::stringstream map;
    map << in.rdbuf();
    return map.str();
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

TEST_F(RenameClassesV2Test, PinnedLetter) {
  add_field_of_type("[Lcom/facebook/redextest/RenameClassesV2Renamable;");
  Json::Value pass_config;
  pass_config["package_letter"] = "Y";
  run_renamer(pass_config);
  EXPECT_THAT(renamable->str(), StartsWith("LY/"));
  EXPECT_THAT(renamable->get_sfields().at(0)->get_type()->str(),
              StartsWith("[LY/"));
}

TEST_F(RenameClassesV2Test, PinnedLetterKeepsClassRenameMapFormat) {
  // A Redex run records every input class's name before the first pass.
  renamable->set_deobfuscated_name(renamable->get_name());
  Json::Value pass_config;
  pass_config["package_letter"] = "W";
  run_renamer(pass_config);
  const auto map = write_class_rename_map();
  // Only class entries and their indented member lines, as with X.
  ASSERT_FALSE(map.empty());
  EXPECT_THAT(map, Not(HasSubstr("#")));
  EXPECT_THAT(map, HasSubstr("com.facebook.redextest.RenameClassesV2Renamable "
                             "-> W."));
}

TEST_F(RenameClassesV2Test, LetterFromMajorVersion) {
  // The sample APK's versionName is "1.0": 'S' + (1 mod 8) is 'T'.
  auto apk_dir = redex::make_tmp_dir("RenameClassesV2Test%%%%%%%%");
  redex::copy_file(get_env("manifest"), apk_dir.path + "/AndroidManifest.xml");
  redex::copy_file(get_env("arsc"), apk_dir.path + "/resources.arsc");
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  run_renamer(pass_config, apk_dir.path);
  EXPECT_THAT(renamable->str(), StartsWith("LT/"));
}

TEST_F(RenameClassesV2Test, LetterFromMajorVersionWithPackagePrefixFails) {
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  pass_config["package_prefix"] = "com/example/sdk/";
  EXPECT_THAT(
      [&] { run_renamer(pass_config); },
      ThrowsMessage<RedexException>(HasSubstr(
          "package_prefix must be empty when package_letter is not X")));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, PinnedLetterWithInputNamedLikeAGeneratedNameFails) {
  // With the letter T, the pass could give LT/0; to another class.
  add_class("LT/0;");
  Json::Value pass_config;
  pass_config["package_letter"] = "T";
  EXPECT_THAT([&] { run_renamer(pass_config); },
              reserved_package_failure("LT/0;"));
  EXPECT_EQ(renamable->str(), kRenamable);
}

class RenameClassesV2CollisionAvoidanceTest
    : public RenameClassesV2Test,
      public ::testing::WithParamInterface<bool> {};

TEST_P(RenameClassesV2CollisionAvoidanceTest, PinnedLetter) {
  Json::Value pass_config;
  pass_config["package_letter"] = "Y";
  pass_config["avoid_type_lookup_table_collisions"] = GetParam();
  run_renamer(pass_config);
  EXPECT_THAT(renamable->str(), StartsWith("LY/"));
}

TEST_P(RenameClassesV2CollisionAvoidanceTest, DefaultLetterWithPackagePrefix) {
  Json::Value pass_config;
  pass_config["package_letter"] = "X";
  pass_config["package_prefix"] = "com/example/sdk/";
  pass_config["avoid_type_lookup_table_collisions"] = GetParam();
  run_renamer(pass_config);
  EXPECT_THAT(renamable->str(), StartsWith("Lcom/example/sdk/X/"));
}

INSTANTIATE_TEST_SUITE_P(WithAndWithout,
                         RenameClassesV2CollisionAvoidanceTest,
                         ::testing::Bool());

TEST_F(RenameClassesV2Test, PinnedLetterWithPackagePrefixFails) {
  Json::Value pass_config;
  pass_config["package_letter"] = "W";
  pass_config["package_prefix"] = "com/example/sdk/";
  EXPECT_THAT(
      [&] { run_renamer(pass_config); },
      ThrowsMessage<RedexException>(HasSubstr(
          "package_prefix must be empty when package_letter is not X")));
  EXPECT_EQ(renamable->str(), kRenamable);
}

// A prefix in a reserved package would make readers of the rename maps take
// its first component for the letter: "W/" with the letter X gives "W.X.0Ab",
// read as W. "X/" gives the right letter but still puts the names in the
// reserved package X.
class RenameClassesV2ReservedPackagePrefixTest
    : public RenameClassesV2Test,
      public ::testing::WithParamInterface<const char*> {};

TEST_P(RenameClassesV2ReservedPackagePrefixTest, Fails) {
  Json::Value pass_config;
  pass_config["package_letter"] = "X";
  pass_config["package_prefix"] = GetParam();
  EXPECT_THAT([&] { run_renamer(pass_config); },
              reserved_package_failure(GetParam()));
  EXPECT_EQ(renamable->str(), kRenamable);
}

INSTANTIATE_TEST_SUITE_P(OneLetterPackages,
                         RenameClassesV2ReservedPackagePrefixTest,
                         ::testing::Values("W/", "X/", "W/sub/"));

// Only a top-level one-letter package from S to Z is reserved: "W" without a
// slash gives the package "WX". "com/facebook/ads/redexgen/" is the prefix
// that a config uses.
class RenameClassesV2OtherPackagePrefixTest
    : public RenameClassesV2Test,
      public ::testing::WithParamInterface<const char*> {};

TEST_P(RenameClassesV2OtherPackagePrefixTest, NamesClassesBelowIt) {
  Json::Value pass_config;
  pass_config["package_letter"] = "X";
  pass_config["package_prefix"] = GetParam();
  run_renamer(pass_config);
  EXPECT_THAT(renamable->str(),
              StartsWith(std::string("L") + GetParam() + "X/"));
}

INSTANTIATE_TEST_SUITE_P(OtherPackages,
                         RenameClassesV2OtherPackagePrefixTest,
                         ::testing::Values("com/W/",
                                           "Wx/",
                                           "W",
                                           "A/",
                                           "com/facebook/ads/redexgen/"));

// The version name cases use bundles, which need protobuf.
#ifdef HAS_PROTOBUF

struct VersionNameCase {
  const char* version_name;
  char letter;
};

class RenameClassesV2VersionNameTest
    : public RenameClassesV2Test,
      public ::testing::WithParamInterface<VersionNameCase> {
 protected:
  redex::TempDir apk_dir;

  // Makes apk_dir a bundle whose base manifest has the given
  // android:versionName.
  void write_bundle_manifest(const std::string& version_name) {
    apk_dir = redex::make_bundle_with_manifest_attributes(
        {redex::version_name_attribute(resources::ANDROID_XML_NAMESPACE,
                                       version_name)});
  }
};

TEST_P(RenameClassesV2VersionNameTest, LetterFromMajorVersion) {
  write_bundle_manifest(GetParam().version_name);
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  run_renamer(pass_config, apk_dir.path);
  EXPECT_EQ(renamable->str().substr(0, 3),
            std::string("L") + GetParam().letter + "/");
}

INSTANTIATE_TEST_SUITE_P(
    MajorVersions,
    RenameClassesV2VersionNameTest,
    ::testing::Values(VersionNameCase{"590.0.0.0.0", 'Y'},
                      VersionNameCase{"591.0.0.0.0", 'Z'},
                      VersionNameCase{"592.0.0.0.0", 'S'},
                      VersionNameCase{"601.0.0.0.0", 'T'},
                      VersionNameCase{"458.999.999.999.999", 'U'},
                      VersionNameCase{"0", 'S'},
                      VersionNameCase{"7", 'Z'},
                      VersionNameCase{"0590.1", 'Y'},
                      VersionNameCase{"11-beta", 'V'},
                      VersionNameCase{"123456789012345678901234567890", 'U'}));

class RenameClassesV2BadVersionNameTest
    : public RenameClassesV2VersionNameTest {};

TEST_P(RenameClassesV2BadVersionNameTest, VersionWithoutMajorFails) {
  write_bundle_manifest(GetParam().version_name);
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  EXPECT_THAT([&] { run_renamer(pass_config, apk_dir.path); },
              ThrowsMessage<RedexException>(
                  HasSubstr("starts with a decimal major version")));
  EXPECT_EQ(renamable->str(), kRenamable);
}

INSTANTIATE_TEST_SUITE_P(NoMajorVersion,
                         RenameClassesV2BadVersionNameTest,
                         ::testing::Values(VersionNameCase{"", 0},
                                           VersionNameCase{"abc", 0},
                                           VersionNameCase{".5", 0},
                                           VersionNameCase{"v590", 0},
                                           VersionNameCase{" 590", 0}));

#endif // HAS_PROTOBUF

TEST_F(RenameClassesV2Test, LetterFromMajorVersionWithoutManifestFails) {
  auto apk_dir = redex::make_tmp_dir("RenameClassesV2Test%%%%%%%%");
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  EXPECT_THAT(
      [&] { run_renamer(pass_config, apk_dir.path); },
      ThrowsMessage<RedexException>(HasSubstr("no literal versionName")));
  EXPECT_EQ(renamable->str(), kRenamable);
}

TEST_F(RenameClassesV2Test, LetterFromMajorVersionWithoutApkDirFails) {
  Json::Value pass_config;
  pass_config["package_letter"] = "from_major_version";
  EXPECT_THAT([&] { run_renamer(pass_config); },
              ThrowsMessage<RedexException>(HasSubstr("no apk_dir")));
  EXPECT_EQ(renamable->str(), kRenamable);
}

} // namespace
