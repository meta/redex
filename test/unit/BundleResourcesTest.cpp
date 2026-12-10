/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <bit>
#include <boost/filesystem.hpp>
#include <fstream>
#include <gmock/gmock.h>
#include <gtest/gtest.h>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#include "BundleResources.h"
#include "BundleTestUtils.h"
#include "RedexResources.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "ResourceValueMergingPass.h"
#include "ResourcesTestDefs.h"
#include "ResourcesValidationHelper.h"
#include "androidfw/ResourceTypes.h"
#include "protores/Resources.pb.h"

using namespace boost::filesystem;
using ::testing::AllOf;
using ::testing::Contains;
using ::testing::Each;
using ::testing::ElementsAre;
using ::testing::Eq;
using ::testing::IsEmpty;
using ::testing::Key;
using ::testing::Not;
using ::testing::SizeIs;

namespace {

ComponentTagInfo find_component_info(const std::vector<ComponentTagInfo>& list,
                                     const std::string& classname) {
  for (const auto& info : list) {
    if (classname == info.classname) {
      return info;
    }
  }
  throw std::runtime_error("Not found: " + classname);
}

void dump_string_reference_set(
    const resources::StringOrReferenceSet& layout_classes) {
  for (const auto& c : UnorderedIterable(layout_classes)) {
    if (c.is_reference()) {
      std::cerr << "LAYOUT CLASS REF: 0x" << std::hex << c.ref << std::dec
                << "\n";
    } else {
      std::cerr << "LAYOUT CLASS: " << c.str << "\n";
    }
  }
}

uint32_t get_resource_id(const std::string& name, BundleResources& resources) {
  auto res_table = resources.load_res_table();
  auto ids = res_table->get_res_ids_by_name(name);
  return *ids.begin();
}

// Returns the kind of primitive stored for `attr_id` by every serialized
// definition of the style named `style_name`.
std::vector<aapt::pb::Primitive::OneofValueCase> get_style_primitive_cases(
    const std::vector<std::string>& resources_pb_paths,
    const std::string& style_name,
    uint32_t attr_id) {
  std::vector<aapt::pb::Primitive::OneofValueCase> cases;
  for (const auto& path : resources_pb_paths) {
    std::ifstream input(path, std::ios::binary);
    aapt::pb::ResourceTable table;
    EXPECT_TRUE(table.ParseFromIstream(&input)) << "Could not parse " << path;
    for (const auto& pb_package : table.package()) {
      for (const auto& pb_type : pb_package.type()) {
        if (pb_type.name() != "style") {
          continue;
        }
        for (const auto& pb_entry : pb_type.entry()) {
          if (pb_entry.name() != style_name) {
            continue;
          }
          for (const auto& config_value : pb_entry.config_value()) {
            for (const auto& style_entry :
                 config_value.value().compound_value().style().entry()) {
              if (style_entry.key().id() == attr_id) {
                cases.push_back(style_entry.item().prim().oneof_value_case());
              }
            }
          }
        }
      }
    }
  }
  return cases;
}

// Reads the float that a resources.pb file stores for attribute `attr_id` of
// style `style_id`, bypassing BundleResources.
std::optional<float> read_style_float_value(const std::string& path,
                                            uint32_t style_id,
                                            uint32_t attr_id) {
  aapt::pb::ResourceTable table;
  std::ifstream in(path, std::ifstream::binary);
  if (!table.ParseFromIstream(&in)) {
    return std::nullopt;
  }
  for (const auto& pkg : table.package()) {
    if (pkg.package_id().id() != (style_id >> 24)) {
      continue;
    }
    for (const auto& type : pkg.type()) {
      if (type.type_id().id() != ((style_id >> 16) & 0xFF)) {
        continue;
      }
      for (const auto& entry : type.entry()) {
        if (entry.entry_id().id() != (style_id & 0xFFFF)) {
          continue;
        }
        for (const auto& config_value : entry.config_value()) {
          const auto& style = config_value.value().compound_value().style();
          for (const auto& style_entry : style.entry()) {
            if (style_entry.key().id() == attr_id &&
                style_entry.item().prim().oneof_value_case() ==
                    aapt::pb::Primitive::kFloatValue) {
              return style_entry.item().prim().float_value();
            }
          }
        }
      }
    }
  }
  return std::nullopt;
}

// Every entry of the table in `path`, keyed by its type name and entry name.
std::map<std::pair<std::string, std::string>, aapt::pb::Entry>
read_entries_by_type_and_name(const std::string& path,
                              aapt::pb::StringPool* source_pool) {
  aapt::pb::ResourceTable table;
  std::ifstream in(path, std::ifstream::binary);
  EXPECT_TRUE(table.ParseFromIstream(&in)) << "Could not parse " << path;
  *source_pool = table.source_pool();
  std::map<std::pair<std::string, std::string>, aapt::pb::Entry> entries;
  for (const auto& pkg : table.package()) {
    for (const auto& type : pkg.type()) {
      for (const auto& entry : type.entry()) {
        entries.emplace(std::make_pair(type.name(), entry.name()), entry);
      }
    }
  }
  return entries;
}
} // namespace

class BundleResourcesTest : public ::testing::Test {
 private:
  redex::TempDir tmp_dir;

 public:
  const std::string& extract_dir;
  BundleResources resources;

  BundleResourcesTest()
      : tmp_dir(redex::make_tmp_dir("BundleResourcesTest%%%%%%%%")),
        extract_dir(tmp_dir.path),
        resources(prepare_resources(tmp_dir)) {}

 private:
  static BundleResources prepare_resources(const redex::TempDir& tmp_dir) {
    boost::filesystem::path p(tmp_dir.path);

    auto res_dir = p / "base";
    create_directories(res_dir);
    redex::copy_file(get_env("test_res_path"),
                     res_dir.string() + "/resources.pb");

    auto manifest_dir = p / "base/manifest";
    create_directories(manifest_dir);
    redex::copy_file(get_env("test_manifest_path"),
                     manifest_dir.string() + "/AndroidManifest.xml");

    auto layout_dir = p / "base/res/layout";
    create_directories(layout_dir);
    auto layout_dest = layout_dir.string() + "/activity_main.xml";
    redex::copy_file(get_env("test_layout_path"), layout_dest);

    return BundleResources{tmp_dir.path};
  }
};

TEST_F(BundleResourcesTest, TestReadManifest) {
  auto result = resources.get_min_sdk();
  EXPECT_EQ(*result, 21);

  auto package_name = resources.get_manifest_package_name();
  EXPECT_STREQ(package_name->c_str(), "com.fb.bundles");

  EXPECT_EQ(resources.get_version_name(), "1.0");
}

using redex::make_bundle_with_manifest_attributes;
using redex::version_name_attribute;

TEST(BundleResources, TestReadVersionNameOnlyInAndroidNamespace) {
  auto custom =
      version_name_attribute("http://schemas.example.com/custom", "591.1.0");
  auto android =
      version_name_attribute(resources::ANDROID_XML_NAMESPACE, "590.1");
  auto both = make_bundle_with_manifest_attributes({custom, android});
  EXPECT_EQ(BundleResources(both.path).get_version_name(), "590.1");
  auto only_custom = make_bundle_with_manifest_attributes({custom});
  EXPECT_EQ(BundleResources(only_custom.path).get_version_name(), std::nullopt);
}

TEST(BundleResources, TestReadVersionNameFromCompiledString) {
  auto android = version_name_attribute(resources::ANDROID_XML_NAMESPACE, "");
  android.mutable_compiled_item()->mutable_str()->set_value("590.1");
  auto tmp_dir = make_bundle_with_manifest_attributes({android});
  EXPECT_EQ(BundleResources(tmp_dir.path).get_version_name(), "590.1");
}

TEST(BundleResources, TestReadCompiledVersionNameAsItIs) {
  for (const std::string& value :
       {std::string("590.1\"rc"), std::string("590.1\\rc"),
        std::string("590\0rc", 6)}) {
    auto android = version_name_attribute(resources::ANDROID_XML_NAMESPACE, "");
    android.mutable_compiled_item()->mutable_str()->set_value(value);
    auto tmp_dir = make_bundle_with_manifest_attributes({android});
    EXPECT_EQ(BundleResources(tmp_dir.path).get_version_name(), value);
  }
}

TEST(BundleResources, TestReadVersionNameBeyondBmp) {
  // A bundle holds strings in standard UTF-8: U+1F600 is F0 9F 98 80.
  const std::string value = "1.0\xF0\x9F\x98\x80";
  auto raw = version_name_attribute(resources::ANDROID_XML_NAMESPACE, value);
  auto raw_dir = make_bundle_with_manifest_attributes({raw});
  EXPECT_EQ(BundleResources(raw_dir.path).get_version_name(), value);
  auto compiled = version_name_attribute(resources::ANDROID_XML_NAMESPACE, "");
  compiled.mutable_compiled_item()->mutable_str()->set_value(value);
  auto compiled_dir = make_bundle_with_manifest_attributes({compiled});
  EXPECT_EQ(BundleResources(compiled_dir.path).get_version_name(), value);
}

TEST(BundleResources, TestReadVersionNameRejectsRawTextAaptWouldChange) {
  for (const char* value :
       {"59\\u00300", "\"590.1\"", "@string/v", "?attr/v", " @string/v"}) {
    auto android =
        version_name_attribute(resources::ANDROID_XML_NAMESPACE, value);
    auto tmp_dir = make_bundle_with_manifest_attributes({android});
    EXPECT_EQ(BundleResources(tmp_dir.path).get_version_name(), std::nullopt)
        << value;
  }
}

TEST(BundleResources, TestReadVersionNameRejectsReference) {
  auto android =
      version_name_attribute(resources::ANDROID_XML_NAMESPACE, "@string/v");
  android.mutable_compiled_item()->mutable_ref()->set_id(0x7f010000);
  auto tmp_dir = make_bundle_with_manifest_attributes({android});
  EXPECT_EQ(BundleResources(tmp_dir.path).get_version_name(), std::nullopt);
}

TEST(BundleResources, TestReadVersionNameWithoutManifest) {
  auto tmp_dir = redex::make_tmp_dir("BundleResourcesTest%%%%%%%%");
  BundleResources resources(tmp_dir.path);
  EXPECT_EQ(resources.get_version_name(), std::nullopt);
}

namespace {
// Returns resources of a bundle whose base module holds only the manifest
// named by the environment variable `manifest_env`.
BundleResources make_bundle_with_manifest(const redex::TempDir& tmp_dir,
                                          const char* manifest_env) {
  auto manifest_dir = path(tmp_dir.path) / "base/manifest";
  create_directories(manifest_dir);
  redex::copy_file(get_env(manifest_env),
                   (manifest_dir / "AndroidManifest.xml").string());
  return BundleResources{tmp_dir.path};
}
} // namespace

TEST(BundleResourcesManifest, ManifestAttributesInOtherNamespacesAreIgnored) {
  {
    auto tmp_dir = redex::make_tmp_dir("BundleResourcesTest%%%%%%%%");
    auto resources = make_bundle_with_manifest(
        tmp_dir, "foreign_attributes_first_manifest_path");
    EXPECT_EQ(resources.get_min_sdk(), std::optional<int32_t>(21));
    EXPECT_EQ(resources.get_manifest_package_name(),
              std::optional<std::string>("com.a"));
    auto manifest_info = resources.get_manifest_class_info();
    EXPECT_EQ(manifest_info.application_classes.size(), 1);
    EXPECT_EQ(manifest_info.application_classes.count("Lcom/a/MyApplication;"),
              1);
    ASSERT_EQ(manifest_info.component_tags.size(), 1);
    const auto& activity = manifest_info.component_tags[0];
    EXPECT_EQ(activity.classname, "Lcom/a/MainActivity;");
    EXPECT_EQ(activity.is_exported, BooleanXMLAttribute::True);
  }
  {
    auto tmp_dir = redex::make_tmp_dir("BundleResourcesTest%%%%%%%%");
    auto resources = make_bundle_with_manifest(
        tmp_dir, "foreign_attributes_only_manifest_path");
    EXPECT_EQ(resources.get_min_sdk(), std::nullopt);
    EXPECT_EQ(resources.get_version_name(), std::nullopt);
    auto manifest_info = resources.get_manifest_class_info();
    EXPECT_EQ(manifest_info.application_classes.size(), 0);
    ASSERT_EQ(manifest_info.component_tags.size(), 1);
    const auto& activity = manifest_info.component_tags[0];
    EXPECT_EQ(activity.classname, "Lcom/a/MainActivity;");
    EXPECT_EQ(activity.is_exported, BooleanXMLAttribute::Undefined);
  }
}

TEST_F(BundleResourcesTest, TestReadManifestClasses) {
  auto manifest_info = resources.get_manifest_class_info();
  auto app_classes = manifest_info.application_classes;
  EXPECT_EQ(app_classes.count("Lcom/fb/bundles/MyApplication;"), 1);
  EXPECT_EQ(app_classes.count("Lcom/fb/bundles/MyAppComponentFactory;"), 1);

  EXPECT_EQ(manifest_info.instrumentation_classes.count(
                "Landroidx/test/runner/AndroidJUnitRunner;"),
            1);

  auto provider = find_component_info(manifest_info.component_tags,
                                      "Lcom/fb/bundles/MyContentProvider;");
  EXPECT_FALSE(provider.has_intent_filters);
  EXPECT_EQ(provider.is_exported, BooleanXMLAttribute::True);
  EXPECT_EQ(provider.permission, "com.fb.bundles.REALLY_SERIOUS");
  EXPECT_EQ(provider.authority_classes.size(), 2);
  EXPECT_EQ(provider.authority_classes.count("Lyo;"), 1);
  EXPECT_EQ(provider.authority_classes.count("Lsup;"), 1);

  auto receiver = find_component_info(manifest_info.component_tags,
                                      "Lcom/fb/bundles/MyReceiver;");
  EXPECT_TRUE(receiver.has_intent_filters);
  EXPECT_EQ(receiver.is_exported, BooleanXMLAttribute::True);
  EXPECT_EQ(receiver.permission, "com.fb.bundles.REALLY_SERIOUS");
  EXPECT_EQ(receiver.authority_classes.size(), 0);

  auto service = find_component_info(manifest_info.component_tags,
                                     "Lcom/fb/bundles/MyIntentService;");
  EXPECT_FALSE(service.has_intent_filters);
  EXPECT_EQ(service.is_exported, BooleanXMLAttribute::False);
  EXPECT_EQ(service.authority_classes.size(), 0);

  auto public_activity = find_component_info(manifest_info.component_tags,
                                             "Lcom/fb/bundles/PublicActivity;");
  EXPECT_FALSE(public_activity.has_intent_filters);
  EXPECT_EQ(public_activity.is_exported, BooleanXMLAttribute::True);
  EXPECT_EQ(public_activity.authority_classes.size(), 0);

  auto private_activity = find_component_info(
      manifest_info.component_tags, "Lcom/fb/bundles/PrivateActivity;");
  EXPECT_FALSE(private_activity.has_intent_filters);
  EXPECT_EQ(private_activity.is_exported, BooleanXMLAttribute::False);
  EXPECT_EQ(private_activity.authority_classes.size(), 0);

  auto main_activity = find_component_info(manifest_info.component_tags,
                                           "Lcom/fb/bundles/MainActivity;");
  EXPECT_TRUE(main_activity.has_intent_filters);
  EXPECT_EQ(main_activity.is_exported, BooleanXMLAttribute::Undefined);
  EXPECT_EQ(main_activity.authority_classes.size(), 0);

  bool found_alias = false;
  for (const auto& info : manifest_info.component_tags) {
    if (info.tag == ComponentTag::ActivityAlias) {
      found_alias = true;
      EXPECT_EQ(info.classname, "Lcom/fb/bundles/PublicActivity;");
    }
  }
  EXPECT_TRUE(found_alias);
}

// Test collecting resource ids from xml attributes.
TEST_F(BundleResourcesTest, TestCollectRidsFromXmlAttrs) {
  auto rids = resources.get_xml_reference_attributes(
      extract_dir + "/base/manifest/AndroidManifest.xml");
  // @string/app_name, @drawable/icon and @style/ThemeA
  EXPECT_EQ(rids.size(), 3);
}

// An app-defined attribute used in a layout must be returned even when its
// value is not a reference, or it looks unreachable.
TEST_F(BundleResourcesTest, TestCollectRidsFromAppDefinedXmlAttrs) {
  auto rids = resources.get_xml_reference_attributes(
      extract_dir + "/base/res/layout/activity_main.xml");
  for (const auto* name :
       {"a_boolean", "fancy_effects", "reverb_type", "dangerous"}) {
    EXPECT_TRUE(rids.contains(get_resource_id(name, resources))) << name;
  }
}

// Test collecting resource ids from xml attributes.
TEST_F(BundleResourcesTest, TestCollectResFilesByRid) {
  auto res_table = resources.load_res_table();

  auto icon_ids = res_table->get_res_ids_by_name("icon");
  EXPECT_EQ(icon_ids.size(), 1);
  auto files = res_table->get_files_by_rid(icon_ids[0]);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "res/drawable-mdpi-v4/icon.png");
  files = res_table->get_files_by_rid(icon_ids[0], ResourcePathType::ZipPath);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "base/res/drawable-mdpi-v4/icon.png")
      << "file path incorrect or base module not appended";

  auto prickly_ids = res_table->get_res_ids_by_name("prickly");
  EXPECT_EQ(prickly_ids.size(), 1);
  files = res_table->get_files_by_rid(prickly_ids[0]);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "res/drawable-mdpi-v4/prickly.png");

  auto padding_right_ids = res_table->get_res_ids_by_name("padding_right");
  EXPECT_EQ(padding_right_ids.size(), 1);
  files = res_table->get_files_by_rid(prickly_ids[0]);
  EXPECT_EQ(files.size(), 1);
}

TEST_F(BundleResourcesTest, ReadLayout) {
  resources::StringOrReferenceSet layout_classes;
  UnorderedSet<std::string> attrs_to_read;
  attrs_to_read.emplace(ONCLICK_ATTRIBUTE);
  std::unordered_multimap<std::string, resources::StringOrReference>
      attribute_values;
  resources.collect_layout_classes_and_attributes_for_file(
      get_env("test_layout_path"),
      attrs_to_read,
      &layout_classes,
      &attribute_values);
  dump_string_reference_set(layout_classes);
  EXPECT_EQ(layout_classes.size(), 3);
  EXPECT_EQ(count_strings(layout_classes, "com.fb.bundles.WickedCoolButton"),
            1);
  EXPECT_EQ(count_strings(layout_classes, "com.fb.bundles.NiftyViewGroup"), 1);
  auto ref_id = get_resource_id("indirection", resources);
  EXPECT_EQ(count_refs(layout_classes, ref_id), 1);

  auto method_names =
      string_values_for_key(attribute_values, "android:onClick");
  EXPECT_EQ(method_names.size(), 2);
  EXPECT_EQ(method_names.count("performBar"), 1);
  EXPECT_EQ(method_names.count("performFoo"), 1);

  // Parse another file with slightly different form.
  resources::StringOrReferenceSet more_classes;
  std::unordered_multimap<std::string, resources::StringOrReference>
      more_attribute_values;
  resources.collect_layout_classes_and_attributes_for_file(
      get_env("another_layout_path"),
      {},
      &more_classes,
      &more_attribute_values);
  EXPECT_EQ(more_classes.size(), 5);
  EXPECT_EQ(count_strings(more_classes, "com.facebook.BananaView"), 1);
  EXPECT_EQ(count_strings(more_classes,
                          "androidx.fragment.app.FragmentContainerView"),
            1);
  EXPECT_EQ(count_strings(more_classes, "com.facebook.SomeFragment"), 1);
  EXPECT_EQ(count_strings(more_classes, "com.facebook.AnotherFragment"), 1);
  EXPECT_EQ(count_strings(more_classes, "com.facebook.CoolView"), 1);
}

TEST_F(BundleResourcesTest, ReadLayoutResolveRefs) {
  UnorderedSet<std::string> layout_classes;
  UnorderedSet<std::string> attrs_to_read;
  attrs_to_read.emplace(ONCLICK_ATTRIBUTE);
  std::unordered_multimap<std::string, std::string> attribute_values;
  resources.collect_layout_classes_and_attributes(
      attrs_to_read, &layout_classes, &attribute_values);

  EXPECT_EQ(layout_classes.size(), 4);
  EXPECT_EQ(attribute_values.size(), 2);

  // One reference should have been resolved to two possible classes.
  EXPECT_EQ(layout_classes.count("A"), 1);
  EXPECT_EQ(layout_classes.count("B"), 1);
  EXPECT_EQ(layout_classes.count("com.fb.bundles.WickedCoolButton"), 1);
  EXPECT_EQ(layout_classes.count("com.fb.bundles.NiftyViewGroup"), 1);
}

TEST_F(BundleResourcesTest, RenameLayout) {
  std::map<std::string, std::string> rename_map;
  rename_map.emplace("com.fb.bundles.WickedCoolButton", "X.001");
  rename_map.emplace("com.fb.bundles.NiftyViewGroup", "X.002");
  resources.rename_classes_in_layouts(rename_map);

  // Read the file again to see it take effect
  resources::StringOrReferenceSet layout_classes;
  UnorderedSet<std::string> attrs_to_read;
  std::unordered_multimap<std::string, resources::StringOrReference>
      attribute_values;
  resources.collect_layout_classes_and_attributes_for_file(
      extract_dir + "/base/res/layout/activity_main.xml",
      attrs_to_read,
      &layout_classes,
      &attribute_values);
  dump_string_reference_set(layout_classes);
  EXPECT_EQ(layout_classes.size(), 3);
  EXPECT_EQ(count_strings(layout_classes, "X.001"), 1);
  EXPECT_EQ(count_strings(layout_classes, "X.002"), 1);
  auto ref_id = get_resource_id("indirection", resources);
  EXPECT_EQ(count_refs(layout_classes, ref_id), 1);
}

TEST_F(BundleResourcesTest, ReadResource) {
  auto res_table = resources.load_res_table();
  auto padding_left_ids = res_table->get_res_ids_by_name("padding_left");
  EXPECT_EQ(padding_left_ids.size(), 1);
  auto module_name =
      reinterpret_cast<ResourcesPbFile*>(res_table.get())
          ->resolve_module_name_for_resource_id(padding_left_ids[0]);
  EXPECT_STREQ("base", module_name.c_str());
  const auto& id_to_name = res_table->id_to_name;
  auto obtain_resource_name_back = id_to_name.at(padding_left_ids[0]);
  EXPECT_EQ(obtain_resource_name_back, "padding_left");
  auto bg_grey = res_table->get_res_ids_by_name("bg_grey");
  EXPECT_EQ(bg_grey.size(), 1);
  obtain_resource_name_back = id_to_name.at(bg_grey[0]);
  EXPECT_EQ(obtain_resource_name_back, "bg_grey");
  UnorderedSet<std::string> types = {"drawable"};
  auto drawable_type_id = res_table->get_types_by_name(types);
  EXPECT_EQ(drawable_type_id.size(), 1);
  std::unordered_set<std::string> drawable_res_names;
  for (const auto& pair : id_to_name) {
    auto id = pair.first;
    if (drawable_type_id.count(id & TYPE_MASK_BIT) != 0u) {
      drawable_res_names.emplace(pair.second);
    }
  }
  EXPECT_EQ(drawable_res_names.size(), 5);
  EXPECT_EQ(drawable_res_names.count("icon"), 1);
  EXPECT_EQ(drawable_res_names.count("js_referenced_icon"), 1);
  EXPECT_EQ(drawable_res_names.count("prickly"), 1);
  EXPECT_EQ(drawable_res_names.count("x_icon"), 1);
  EXPECT_EQ(drawable_res_names.count("x_prickly"), 1);

  auto padding_right_ids = res_table->get_res_ids_by_name("padding_right");
  EXPECT_EQ(padding_right_ids.size(), 1);
  EXPECT_EQ(res_table->resource_value_identical(padding_left_ids[0],
                                                padding_right_ids[0]),
            true);

  auto unused_dimen_2_ids = res_table->get_res_ids_by_name("unused_dimen_2");
  EXPECT_EQ(unused_dimen_2_ids.size(), 1);
  EXPECT_EQ(res_table->resource_value_identical(padding_left_ids[0],
                                                unused_dimen_2_ids[0]),
            true);

  auto margin_top_ids = res_table->get_res_ids_by_name("margin_top");
  EXPECT_EQ(margin_top_ids.size(), 1);
  EXPECT_EQ(res_table->resource_value_identical(padding_left_ids[0],
                                                margin_top_ids[0]),
            false);

  auto prickly_ids = res_table->get_res_ids_by_name("prickly");
  EXPECT_EQ(prickly_ids.size(), 1);
  EXPECT_EQ(
      res_table->resource_value_identical(padding_left_ids[0], prickly_ids[0]),
      false);

  auto foo_ids = res_table->get_res_ids_by_name("foo");
  EXPECT_EQ(foo_ids.size(), 1);
  auto bar_ids = res_table->get_res_ids_by_name("bar");
  EXPECT_EQ(bar_ids.size(), 1);
  auto far_ids = res_table->get_res_ids_by_name("far");
  EXPECT_EQ(far_ids.size(), 1);
  auto baz_ids = res_table->get_res_ids_by_name("baz");
  EXPECT_EQ(baz_ids.size(), 1);
  auto boo_ids = res_table->get_res_ids_by_name("boo");
  EXPECT_EQ(boo_ids.size(), 1);

  EXPECT_EQ(res_table->resource_value_identical(foo_ids[0], bar_ids[0]), true);
  EXPECT_EQ(res_table->resource_value_identical(bar_ids[0], far_ids[0]), false);
  EXPECT_EQ(res_table->resource_value_identical(baz_ids[0], boo_ids[0]), false);

  const auto& res_table_pb = dynamic_cast<ResourcesPbFile*>(res_table.get());
  const auto& id_to_configvalue = res_table_pb->get_res_id_to_configvalue();
  EXPECT_EQ(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(padding_left_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(padding_right_ids[0])));
  EXPECT_EQ(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(padding_left_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(unused_dimen_2_ids[0])));
  EXPECT_NE(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(padding_left_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(margin_top_ids[0])));
  EXPECT_NE(
      res_table_pb->get_hash_from_values(
          id_to_configvalue.at(padding_left_ids[0])),
      res_table_pb->get_hash_from_values(id_to_configvalue.at(prickly_ids[0])));
  EXPECT_EQ(
      res_table_pb->get_hash_from_values(id_to_configvalue.at(foo_ids[0])),
      res_table_pb->get_hash_from_values(id_to_configvalue.at(bar_ids[0])));
  EXPECT_NE(
      res_table_pb->get_hash_from_values(id_to_configvalue.at(far_ids[0])),
      res_table_pb->get_hash_from_values(id_to_configvalue.at(bar_ids[0])));
  EXPECT_NE(
      res_table_pb->get_hash_from_values(id_to_configvalue.at(baz_ids[0])),
      res_table_pb->get_hash_from_values(id_to_configvalue.at(boo_ids[0])));

  auto style_not_sorted_ids = res_table->get_res_ids_by_name("StyleNotSorted");
  EXPECT_EQ(style_not_sorted_ids.size(), 1);
  auto style_sorted_ids = res_table->get_res_ids_by_name("StyleSorted");
  EXPECT_EQ(style_sorted_ids.size(), 1);
  EXPECT_EQ(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(style_not_sorted_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(style_sorted_ids[0])));

  auto theme_different_a_ids =
      res_table->get_res_ids_by_name("ThemeDifferentA");
  EXPECT_EQ(theme_different_a_ids.size(), 1);
  auto theme_different_b_ids =
      res_table->get_res_ids_by_name("ThemeDifferentB");
  EXPECT_EQ(theme_different_b_ids.size(), 1);
  EXPECT_NE(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(theme_different_a_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(theme_different_b_ids[0])));

  auto same_attribute_a_ids = res_table->get_res_ids_by_name("SameAttributeA");
  EXPECT_EQ(same_attribute_a_ids.size(), 1);
  auto same_attribute_b_ids = res_table->get_res_ids_by_name("SameAttributeB");
  EXPECT_EQ(same_attribute_b_ids.size(), 1);
  EXPECT_EQ(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(same_attribute_a_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(same_attribute_b_ids[0])));

  auto same_styleable_a_ids = res_table->get_res_ids_by_name("SameStyleableA");
  EXPECT_EQ(same_styleable_a_ids.size(), 1);
  auto same_styleable_b_ids = res_table->get_res_ids_by_name("SameStyleableB");
  EXPECT_EQ(same_styleable_b_ids.size(), 1);
  EXPECT_NE(res_table_pb->get_hash_from_values(
                id_to_configvalue.at(same_styleable_a_ids[0])),
            res_table_pb->get_hash_from_values(
                id_to_configvalue.at(same_styleable_b_ids[0])));
}

TEST_F(BundleResourcesTest, WriteResource) {
  auto res_table = resources.load_res_table();
  auto padding_left_ids = res_table->get_res_ids_by_name("padding_left");
  EXPECT_EQ(padding_left_ids.size(), 1);
  auto padding_left_id = padding_left_ids[0];
  auto padding_right_ids = res_table->get_res_ids_by_name("padding_right");
  EXPECT_EQ(padding_right_ids.size(), 1);
  auto padding_right_id = padding_right_ids[0];
  auto unused_dimen_1_ids = res_table->get_res_ids_by_name("unused_dimen_1");
  EXPECT_EQ(unused_dimen_1_ids.size(), 1);
  auto unused_dimen_1_id = unused_dimen_1_ids[0];
  auto unused_dimen_2_ids = res_table->get_res_ids_by_name("unused_dimen_2");
  EXPECT_EQ(unused_dimen_2_ids.size(), 1);
  auto unused_dimen_2_id = unused_dimen_2_ids[0];

  res_table->delete_resource(unused_dimen_1_id);
  res_table->delete_resource(unused_dimen_2_id);
  std::map<uint32_t, uint32_t> to_replace;
  to_replace[padding_left_id] = unused_dimen_1_id;
  to_replace[padding_right_id] = unused_dimen_2_id;

  res_table->remap_res_ids_and_serialize({extract_dir + "/base/resources.pb"},
                                         to_replace);
  auto res_table_new = resources.load_res_table();

  EXPECT_EQ(res_table_new->get_res_ids_by_name("unused_dimen_2").size(), 0);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("unused_dimen_1").size(), 0);
  padding_left_ids = res_table_new->get_res_ids_by_name("padding_left");
  EXPECT_EQ(padding_left_ids.size(), 1);
  EXPECT_EQ(padding_left_ids[0], unused_dimen_1_id);
  padding_right_ids = res_table_new->get_res_ids_by_name("padding_right");
  EXPECT_EQ(padding_right_ids.size(), 1);
  EXPECT_EQ(padding_right_ids[0], unused_dimen_2_id);
}

// Moves the last `dimen` and the last `style` to new types, as
// SplitResourceTablesPass does when it splits a type. Each moved entry keeps
// everything aapt2 wrote for it, including the source each value names in the
// table's source pool and its `<add-resource>` declaration.
TEST_F(BundleResourcesTest, SplitTypeKeepsSources) {
  const auto path = extract_dir + "/base/resources.pb";
  {
    aapt::pb::ResourceTable table;
    std::ifstream in(path, std::ifstream::binary);
    ASSERT_TRUE(table.ParseFromIstream(&in));
    for (auto& pkg : *table.mutable_package()) {
      for (auto& type : *pkg.mutable_type()) {
        if (type.name() != "dimen" && type.name() != "style") {
          continue;
        }
        for (auto& entry : *type.mutable_entry()) {
          entry.mutable_allow_new()->mutable_source()->set_path_idx(1);
        }
      }
    }
    std::ofstream out(path, std::ofstream::binary | std::ofstream::trunc);
    ASSERT_TRUE(table.SerializeToOstream(&out));
  }
  aapt::pb::StringPool source_pool;
  auto entries_before = read_entries_by_type_and_name(path, &source_pool);

  auto res_table = resources.load_res_table();
  std::vector<std::string> type_names;
  res_table->get_type_names(&type_names);
  auto new_type_idx = static_cast<uint8_t>(type_names.size() + 1);
  std::map<uint32_t, uint32_t> old_to_new;
  std::vector<std::pair<std::string, std::string>> moved;
  for (const std::string type_name : {"dimen", "style"}) {
    auto type_ids =
        res_table->get_types_by_name(UnorderedSet<std::string>{type_name});
    ASSERT_EQ(type_ids.size(), 1);
    auto type_id = *unordered_any(type_ids);
    uint32_t last_id = 0;
    for (auto id : res_table->sorted_res_ids) {
      if ((id & TYPE_MASK_BIT) == type_id) {
        last_id = id;
      }
    }
    ASSERT_NE(last_id, 0);
    std::vector<android::ResTable_config> configs;
    res_table->get_configurations(APPLICATION_PACKAGE, type_name, &configs);
    std::vector<android::ResTable_config*> config_ptrs;
    config_ptrs.reserve(configs.size());
    for (auto& config : configs) {
      config_ptrs.emplace_back(&config);
    }
    auto new_type_name = type_name + ".2";
    res_table->define_type(APPLICATION_PACKAGE, new_type_idx, new_type_name,
                           config_ptrs, {last_id});
    res_table->delete_resource(last_id);
    old_to_new.emplace(last_id, PACKAGE_RESID_START |
                                    (new_type_idx << TYPE_INDEX_BIT_SHIFT));
    moved.emplace_back(type_name, res_table->id_to_name.at(last_id));
    new_type_idx++;
  }
  res_table->remap_res_ids_and_serialize({path}, old_to_new);

  aapt::pb::StringPool source_pool_after;
  auto entries_after = read_entries_by_type_and_name(path, &source_pool_after);
  EXPECT_EQ(source_pool_after.data(), source_pool.data());
  for (const auto& [type_name, entry_name] : moved) {
    SCOPED_TRACE(type_name + "/" + entry_name);
    auto before = entries_before.at({type_name, entry_name});
    auto after = entries_after.at({type_name + ".2", entry_name});
    EXPECT_EQ(entries_after.count({type_name, entry_name}), 0);
    ASSERT_GT(before.config_value_size(), 0);
    ASSERT_EQ(after.config_value_size(), before.config_value_size());
    for (int i = 0; i < before.config_value_size(); i++) {
      // The input names a real source; its index survives the move.
      ASSERT_NE(before.config_value(i).value().source().path_idx(), 0);
      EXPECT_EQ(after.config_value(i).value().source().path_idx(),
                before.config_value(i).value().source().path_idx());
    }
    EXPECT_TRUE(after.has_allow_new());
    // Only the entry id differs. Compared serialized, not as text: text
    // format builds protobuf's descriptors, and building them aborts in the
    // ASAN test build.
    before.clear_entry_id();
    after.clear_entry_id();
    EXPECT_EQ(after.SerializeAsString(), before.SerializeAsString());
  }
}

TEST_F(BundleResourcesTest, ChangeResourceIdInLayout) {
  auto res_table = resources.load_res_table();
  auto margin_top_ids = res_table->get_res_ids_by_name("margin_top");
  EXPECT_EQ(margin_top_ids.size(), 1);
  auto margin_top_id = margin_top_ids[0];
  auto padding_right_ids = res_table->get_res_ids_by_name("padding_right");
  EXPECT_EQ(padding_right_ids.size(), 1);
  auto padding_right_id = padding_right_ids[0];
  auto prickly_ids = res_table->get_res_ids_by_name("prickly");
  EXPECT_EQ(prickly_ids.size(), 1);
  auto prickly_id = prickly_ids[0];
  auto icon_ids = res_table->get_res_ids_by_name("icon");
  EXPECT_EQ(icon_ids.size(), 1);
  auto icon_id = icon_ids[0];
  std::map<uint32_t, uint32_t> kept_to_remapped_ids;
  kept_to_remapped_ids[prickly_id] = icon_id;
  kept_to_remapped_ids[margin_top_id] = padding_right_id;
  auto changed = resources.remap_xml_reference_attributes(
      extract_dir + "/base/res/layout/activity_main.xml", kept_to_remapped_ids);
  EXPECT_EQ(changed, 4);
}

TEST_F(BundleResourcesTest, ObfuscateResourcesName) {
  auto res_table = resources.load_res_table();
  auto color1_ids = res_table->get_res_ids_by_name("bg_grey");
  EXPECT_EQ(color1_ids.size(), 1);
  auto color1_id = color1_ids[0];
  auto color2_ids = res_table->get_res_ids_by_name("keep_me_unused_color");
  EXPECT_EQ(color2_ids.size(), 1);
  auto color2_id = color2_ids[0];
  auto color3_ids = res_table->get_res_ids_by_name("prickly_green");
  EXPECT_EQ(color3_ids.size(), 1);
  auto color3_id = color3_ids[0];
  auto hex_or_file2_ids = res_table->get_res_ids_by_name("hex_or_file2");
  EXPECT_EQ(hex_or_file2_ids.size(), 1);
  auto hex_or_file2_id = hex_or_file2_ids[0];
  auto hex_or_file_ids = res_table->get_res_ids_by_name("hex_or_file");
  EXPECT_EQ(hex_or_file_ids.size(), 1);
  auto hex_or_file_id = hex_or_file_ids[0];
  auto duplicate_name_ids = res_table->get_res_ids_by_name("duplicate_name");
  EXPECT_EQ(duplicate_name_ids.size(), 3);
  auto dimen1_ids = res_table->get_res_ids_by_name("unused_dimen_2");
  EXPECT_EQ(dimen1_ids.size(), 1);
  auto dimen1_id = dimen1_ids[0];

  auto icon_ids = res_table->get_res_ids_by_name("icon");
  EXPECT_EQ(icon_ids.size(), 1);
  auto files = res_table->get_files_by_rid(icon_ids[0]);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "res/drawable-mdpi-v4/icon.png");
  files = res_table->get_files_by_rid(icon_ids[0], ResourcePathType::ZipPath);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "base/res/drawable-mdpi-v4/icon.png");

  UnorderedSet<std::string> types = {"color"};
  auto type_ids = res_table->get_types_by_name(types);
  UnorderedSet<uint32_t> shifted_allow_type_ids;
  for (const auto& type_id : UnorderedIterable(type_ids)) {
    shifted_allow_type_ids.emplace(type_id >> TYPE_INDEX_BIT_SHIFT);
  }
  std::map<std::string, std::string> filepath_old_to_new;
  filepath_old_to_new["base/res/drawable-mdpi-v4/icon.png"] = "base/res/a.png";
  res_table->obfuscate_resource_and_serialize(
      resources.find_resources_files(), filepath_old_to_new,
      shifted_allow_type_ids, {"keep_me_unused_"}, {});

  auto res_table_new = resources.load_res_table();

  EXPECT_EQ(res_table_new->get_res_ids_by_name("bg_grey").size(), 0);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("prickly_green").size(), 0);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("keep_me_unused_color").size(),
            1);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("unused_dimen_2").size(), 1);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("hex_or_file").size(), 0);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("hex_or_file2").size(), 0);
  EXPECT_EQ(res_table_new->get_res_ids_by_name("duplicate_name").size(), 2);
  EXPECT_EQ(res_table_new->get_res_ids_by_name(RESOURCE_NAME_REMOVED).size(),
            7);
  const auto& id_to_name = res_table_new->id_to_name;
  EXPECT_EQ(id_to_name.at(color1_id), RESOURCE_NAME_REMOVED);
  EXPECT_EQ(id_to_name.at(color3_id), RESOURCE_NAME_REMOVED);
  EXPECT_EQ(id_to_name.at(hex_or_file2_id), RESOURCE_NAME_REMOVED);
  EXPECT_EQ(id_to_name.at(hex_or_file_id), RESOURCE_NAME_REMOVED);
  EXPECT_EQ(id_to_name.at(color2_id), "keep_me_unused_color");
  EXPECT_EQ(id_to_name.at(dimen1_id), "unused_dimen_2");

  icon_ids = res_table_new->get_res_ids_by_name("icon");
  EXPECT_EQ(icon_ids.size(), 1);
  files = res_table_new->get_files_by_rid(icon_ids[0]);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "res/a.png");
  files =
      res_table_new->get_files_by_rid(icon_ids[0], ResourcePathType::ZipPath);
  EXPECT_EQ(files.size(), 1);
  EXPECT_EQ(*files.begin(), "base/res/a.png");
}

// Passes renumber resource ids in every file find_all_xml_files lists, so it
// lists the manifest and the files resources name, and leaves out a file that
// no resource names, such as one a removed resource left behind.
TEST_F(BundleResourcesTest, FindAllXmlFilesLeavesOutLeftoverFiles) {
  redex::copy_file(get_env("test_layout_path"),
                   extract_dir + "/base/res/layout/leftover.xml");
  auto xml_files = resources.find_all_xml_files();
  std::set<std::string> file_names;
  for (const auto& file : UnorderedIterable(xml_files)) {
    file_names.emplace(path(file).filename().string());
  }
  EXPECT_THAT(file_names,
              ElementsAre("AndroidManifest.xml", "activity_main.xml"));
}

TEST_F(BundleResourcesTest, GetConfigurations) {
  auto res_table = resources.load_res_table();
  EXPECT_EQ(res_table->package_count(), 1);
  std::vector<android::ResTable_config> configs;
  res_table->get_configurations(APPLICATION_PACKAGE, "color", &configs);
  EXPECT_EQ(configs.size(), 2);
  EXPECT_STREQ(configs[0].toString().c_str(), "");
  EXPECT_STREQ(configs[1].toString().c_str(), "night");
  configs.clear();
  res_table->get_configurations(APPLICATION_PACKAGE, "dimen", &configs);
  EXPECT_EQ(configs.size(), 2);
  EXPECT_STREQ(configs[0].toString().c_str(), "");
  EXPECT_STREQ(configs[1].toString().c_str(), "land");
  configs.clear();
  res_table->get_configurations(APPLICATION_PACKAGE, "nope", &configs);
  EXPECT_EQ(configs.size(), 0);
}

TEST_F(BundleResourcesTest, GetConfigsWithValue) {
  auto res_table = resources.load_res_table();
  EXPECT_EQ(res_table->package_count(), 1);
  auto config_set = res_table->get_configs_with_values(0x7f04000f);
  EXPECT_EQ(config_set.size(), 1);
  EXPECT_STREQ(config_set.begin()->toString().c_str(), "land");

  auto another_set = res_table->get_configs_with_values(0x7f030002);
  EXPECT_EQ(another_set.size(), 2);
  auto it = another_set.begin();
  EXPECT_STREQ(it->toString().c_str(), "");
  it++;
  EXPECT_STREQ(it->toString().c_str(), "night");
}

TEST_F(BundleResourcesTest, GetOverlayableRootIds) {
  auto res_table = resources.load_res_table();
  // Check the correct ids are returned as roots.
  auto overlayables = res_table->get_overlayable_id_roots();
  EXPECT_EQ(overlayables.size(),
            sample_app::EXPECTED_OVERLAYABLE_RESOURCES.size());
  for (auto& name : sample_app::EXPECTED_OVERLAYABLE_RESOURCES) {
    EXPECT_TRUE(is_overlayable(name, res_table.get()))
        << name << " is not overlayable!";
  }
}

// A bundle without resources, such as one holding only code, has no resource
// types, so every type query finds none.
TEST(BundleResourcesWithoutResources, TypeQueriesFindNoTypes) {
  auto tmp_dir = redex::make_tmp_dir("BundleResourcesTest%%%%%%%%");
  auto manifest_dir = path(tmp_dir.path) / "base/manifest";
  create_directories(manifest_dir);
  redex::copy_file(get_env("test_manifest_path"),
                   manifest_dir.string() + "/AndroidManifest.xml");
  BundleResources resources(tmp_dir.path);
  auto res_table = resources.load_res_table();

  EXPECT_THAT(res_table->get_types_by_name(UnorderedSet<std::string>{"raw"}),
              IsEmpty());
  EXPECT_THAT(res_table->get_types_by_name_prefixes({"string"}), IsEmpty());
  std::vector<std::string> type_names;
  res_table->get_type_names(&type_names);
  EXPECT_THAT(type_names, IsEmpty());
}

TEST_F(BundleResourcesTest, TestNames) {
  auto res_table = resources.load_res_table();
  EXPECT_TRUE(res_table->is_type_named(0x1, "array"));
  EXPECT_TRUE(res_table->is_type_named(0x2, "attr"));
}

TEST_F(BundleResourcesTest, WalkReferences) {
  auto res_table = resources.load_res_table();
  validate_walk_references_for_resource(res_table.get());
}

TEST_F(BundleResourcesTest, TestRemoveStyleAttribute) {
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  auto style_map = res_table->get_style_map();

  std::vector<std::string> theme_names = {"CustomText.Prickly",
                                          "CustomText.Unused", "CustomText",
                                          "ChooseMe", "ChildWithParentAttr"};
  std::vector<resources::StyleModificationSpec::Modification> modifications;
  UnorderedMap<uint32_t, UnorderedSet<uint32_t>> original_attributes;
  UnorderedMap<uint32_t, uint32_t> style_id_to_remove_attr;

  for (const auto& theme_name : theme_names) {
    auto style_ids = res_table->get_res_ids_by_name(theme_name);
    EXPECT_THAT(style_ids, SizeIs(1));
    uint32_t style_id = style_ids[0];

    EXPECT_THAT(style_map, Contains(Key(style_id)))
        << "Style ID 0x" << std::hex << style_id << std::dec
        << " not found in style map";

    const std::vector<resources::StyleResource>& style_resources =
        style_map[style_id];
    EXPECT_THAT(style_resources, Not(IsEmpty()))
        << "No style resources found for " << theme_name;

    for (const auto& attr_pair : style_resources[0].attributes) {
      original_attributes[style_id].insert(attr_pair.first);
    }

    uint32_t attr_id = style_resources[0].attributes.begin()->first;
    EXPECT_THAT(attr_id, Not(Eq(0)))
        << "No attributes found in the style " << theme_name;

    style_id_to_remove_attr[style_id] = attr_id;
    modifications.emplace_back(style_id, attr_id);
  }

  res_table->apply_attribute_removals_and_additions(modifications, paths);

  auto new_res_table = resources.load_res_table();
  resources::StyleMap updated_style_map = new_res_table->get_style_map();

  for (const auto& mod : modifications) {
    uint32_t resource_id = mod.resource_id;
    uint32_t attr_id = mod.attribute_id.value();

    EXPECT_THAT(updated_style_map, Contains(Key(resource_id)))
        << "Style ID 0x" << std::hex << resource_id << std::dec
        << " not found in style map";

    const std::vector<resources::StyleResource>& new_style_resources =
        updated_style_map[resource_id];
    EXPECT_THAT(new_style_resources, SizeIs(1));

    EXPECT_THAT(new_style_resources[0].attributes, Not(Contains(Key(attr_id))))
        << "Attribute 0x" << std::hex << attr_id << std::dec
        << " was not removed from style 0x" << std::hex << resource_id;

    UnorderedSet<uint32_t> expected_attributes =
        original_attributes[resource_id];
    expected_attributes.erase(attr_id);

    UnorderedSet<uint32_t> actual_attributes;
    for (const auto& attr_pair : new_style_resources[0].attributes) {
      actual_attributes.insert(attr_pair.first);
    }

    EXPECT_THAT(actual_attributes, Eq(expected_attributes))
        << "Attributes after removal don't match expected set for style 0x"
        << std::hex << resource_id << std::dec;
  }
}

TEST_F(BundleResourcesTest, TestAddStyleAttribute) {
  using Value = resources::StyleResource::Value;
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  auto style_map = res_table->get_style_map();

  std::vector<resources::StyleModificationSpec::Modification> modifications;
  UnorderedMap<uint32_t, UnorderedSet<uint32_t>> original_attributes;

  struct StyleModData {
    std::string theme_name;
    uint32_t attr_id;
    Value attr_value;

    StyleModData(std::string name, uint32_t id, Value&& value)
        : theme_name(std::move(name)),
          attr_id(id),
          attr_value(std::move(value)) {}
  };

  const std::vector<StyleModData> style_modifications = {
      {"CustomText.Prickly", kEnabledAttrId,
       Value(android::Res_value::TYPE_INT_BOOLEAN, 1u)},
      {"CustomText.Unused", kTextStyleAttrId,
       Value(android::Res_value::TYPE_STRING,
             std::string("Test String Value"))},
      {"CustomText", kTextColorAttrId,
       Value(android::Res_value::TYPE_REFERENCE, 0x7f030001)},
      {"ChooseMe", kBackgroundAttrId,
       Value(android::Res_value::TYPE_INT_COLOR_ARGB8, 0xFF0000FF)},
      {"ChildWithParentAttr", kTextSize,
       Value(android::Res_value::TYPE_INT_COLOR_ARGB8, 0xFFFF0000)},
      {"CustomText.Prickly", kFloatAttrId,
       Value(android::Res_value::TYPE_FLOAT, 0x3F800000)},
      {"CustomText.Unused", kDimensionAttrId,
       Value(android::Res_value::TYPE_DIMENSION, 0x00000064)},
      {"CustomText", kFractionAttrId,
       Value(android::Res_value::TYPE_FRACTION, 0x00000032)}};

  for (const auto& mod : style_modifications) {
    auto style_ids = res_table->get_res_ids_by_name(mod.theme_name);
    EXPECT_THAT(style_ids, SizeIs(1));
    uint32_t style_id = style_ids[0];

    modifications.emplace_back(style_id, mod.attr_id, mod.attr_value);
  }

  res_table->apply_attribute_removals_and_additions(modifications, paths);

  auto new_res_table = resources.load_res_table();
  resources::StyleMap updated_style_map = new_res_table->get_style_map();

  for (const auto& mod : modifications) {
    uint32_t resource_id = mod.resource_id;
    uint32_t attr_id = mod.attribute_id.value();

    EXPECT_THAT(updated_style_map, Contains(Key(resource_id)))
        << "Style ID 0x" << std::hex << resource_id << std::dec
        << " not found in style map";

    const std::vector<resources::StyleResource>& new_style_resources =
        updated_style_map[resource_id];
    EXPECT_THAT(new_style_resources, Not(IsEmpty()))
        << "No style resources found for resource ID 0x" << std::hex
        << resource_id;

    EXPECT_THAT(new_style_resources[0].attributes, Contains(Key(attr_id)))
        << "Attribute 0x" << std::hex << attr_id << std::dec
        << " was not added to style 0x" << std::hex << resource_id;

    const auto& added_attr = new_style_resources[0].attributes.at(attr_id);

    if (attr_id == kEnabledAttrId) {
      EXPECT_EQ(added_attr.get_data_type(),
                android::Res_value::TYPE_INT_BOOLEAN);
      EXPECT_TRUE(added_attr.get_value_bytes() != 0);
    }

    if (attr_id == kTextStyleAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_STRING);
      EXPECT_TRUE(added_attr.get_value_string().has_value());
      EXPECT_EQ(added_attr.get_value_string().value(), "Test String Value");
    } else if (attr_id == kTextColorAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_REFERENCE);
      EXPECT_EQ(added_attr.get_value_bytes(), 0x7f030001);
    } else if (attr_id == kBackgroundAttrId) {
      EXPECT_EQ(added_attr.get_data_type(),
                android::Res_value::TYPE_INT_COLOR_ARGB8);
      EXPECT_EQ(added_attr.get_value_bytes(), 0xFF0000FF);
    } else if (attr_id == kTextSize) {
      EXPECT_EQ(added_attr.get_data_type(),
                android::Res_value::TYPE_INT_COLOR_ARGB8);
      EXPECT_EQ(added_attr.get_value_bytes(), 0xFFFF0000);
    } else if (attr_id == kFloatAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_FLOAT);
      EXPECT_EQ(added_attr.get_value_bytes(), 0x3F800000);
    } else if (attr_id == kDimensionAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_DIMENSION);
      EXPECT_EQ(added_attr.get_value_bytes(), 0x00000064);
    } else if (attr_id == kFractionAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_FRACTION);
      EXPECT_EQ(added_attr.get_value_bytes(), 0x00000032);
    }

    for (uint32_t original_attr_id :
         UnorderedIterable(original_attributes[resource_id])) {
      EXPECT_THAT(new_style_resources[0].attributes,
                  Contains(Key(original_attr_id)))
          << "Original attribute 0x" << std::hex << original_attr_id << std::dec
          << " is missing from style 0x" << std::hex << resource_id;
    }
  }
}

TEST_F(BundleResourcesTest, TestAddNullAndEmptyStyleAttributes) {
  using Value = resources::StyleResource::Value;
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  uint32_t style_id = res_table->get_res_ids_by_name("CustomText").at(0);

  // @empty and @null both have TYPE_NULL and differ only in their data.
  std::vector<resources::StyleModificationSpec::Modification> modifications;
  modifications.emplace_back(style_id, kFloatAttrId,
                             Value(android::Res_value::TYPE_NULL,
                                   android::Res_value::DATA_NULL_EMPTY));
  modifications.emplace_back(style_id, kDimensionAttrId,
                             Value(android::Res_value::TYPE_NULL,
                                   android::Res_value::DATA_NULL_UNDEFINED));
  res_table->apply_attribute_removals_and_additions(modifications, paths);

  // A Primitive with no value set also reads back as @null, so check what was
  // written before reading it back.
  EXPECT_THAT(get_style_primitive_cases(paths, "CustomText", kFloatAttrId),
              AllOf(Not(IsEmpty()), Each(aapt::pb::Primitive::kEmptyValue)));
  EXPECT_THAT(get_style_primitive_cases(paths, "CustomText", kDimensionAttrId),
              AllOf(Not(IsEmpty()), Each(aapt::pb::Primitive::kNullValue)));

  auto updated_style_map = resources.load_res_table()->get_style_map();
  const auto& attributes = updated_style_map.at(style_id).at(0).attributes;

  const auto& empty_attr = attributes.at(kFloatAttrId);
  EXPECT_EQ(empty_attr.get_data_type(), android::Res_value::TYPE_NULL);
  EXPECT_EQ(empty_attr.get_value_bytes(), android::Res_value::DATA_NULL_EMPTY);

  const auto& null_attr = attributes.at(kDimensionAttrId);
  EXPECT_EQ(null_attr.get_data_type(), android::Res_value::TYPE_NULL);
  EXPECT_EQ(null_attr.get_value_bytes(),
            android::Res_value::DATA_NULL_UNDEFINED);
}

class BundleResourcesFloatStyleTest
    : public BundleResourcesTest,
      public ::testing::WithParamInterface<uint32_t> {};

TEST_P(BundleResourcesFloatStyleTest, TestAddFloatStyleAttribute) {
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  ASSERT_THAT(paths, SizeIs(1));
  auto style_ids = res_table->get_res_ids_by_name("CustomText.Prickly");
  ASSERT_THAT(style_ids, SizeIs(1));
  const uint32_t style_id = style_ids[0];

  const uint32_t expected_bits = GetParam();
  std::vector<resources::StyleModificationSpec::Modification> modifications;
  modifications.emplace_back(
      style_id,
      kFloatAttrId,
      resources::StyleResource::Value(android::Res_value::TYPE_FLOAT,
                                      expected_bits));
  res_table->apply_attribute_removals_and_additions(modifications, paths);

  auto written_value = read_style_float_value(paths[0], style_id, kFloatAttrId);
  ASSERT_TRUE(written_value.has_value());
  EXPECT_EQ(std::bit_cast<uint32_t>(*written_value), expected_bits);

  auto style_map = resources.load_res_table()->get_style_map();
  const auto& attributes = style_map.at(style_id).at(0).attributes;
  ASSERT_THAT(attributes, Contains(Key(kFloatAttrId)));
  const auto& attr = attributes.at(kFloatAttrId);
  EXPECT_EQ(attr.get_data_type(), android::Res_value::TYPE_FLOAT);
  EXPECT_EQ(attr.get_value_bytes(), expected_bits);
}

INSTANTIATE_TEST_SUITE_P(FloatValues,
                         BundleResourcesFloatStyleTest,
                         ::testing::Values(0x3f000000u, // 0.5f
                                           0x3f400000u, // 0.75f
                                           0xbf000000u, // -0.5f
                                           0x80000000u)); // -0.0f

TEST_F(BundleResourcesTest, TestRemoveAndAddStyleAttributes) {
  using Value = resources::StyleResource::Value;
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  auto style_map = res_table->get_style_map();

  std::vector<resources::StyleModificationSpec::Modification> modifications;
  UnorderedMap<uint32_t, UnorderedSet<uint32_t>> original_attributes;

  struct TestData {
    std::string style_name;
    uint32_t remove_attr_id;
    uint32_t add_attr_id;
    Value add_value;
  };

  auto get_style_id = [&](const std::string& name) {
    auto ids = res_table->get_res_ids_by_name(name);
    EXPECT_THAT(ids, SizeIs(1));
    return ids[0];
  };

  auto get_first_attr = [&](uint32_t style_id) {
    return style_map[style_id][0].attributes.begin()->first;
  };

  uint32_t prickly_id = get_style_id("CustomText.Prickly");
  uint32_t unused_id = get_style_id("CustomText.Unused");
  uint32_t custom_id = get_style_id("CustomText");

  const std::vector<TestData> test_data = {
      {"CustomText.Prickly", get_first_attr(prickly_id), kEnabledAttrId,
       Value(android::Res_value::TYPE_INT_BOOLEAN, 1u)},
      {"CustomText.Unused", get_first_attr(unused_id), kTextStyleAttrId,
       Value(android::Res_value::TYPE_STRING, std::string("New String"))},
      {"CustomText", get_first_attr(custom_id), kTextColorAttrId,
       Value(android::Res_value::TYPE_REFERENCE, 0x7f030002)}};

  for (const auto& [style_id, style_resources] : style_map) {
    if (!style_resources.empty()) {
      for (const auto& [attr_id, _] : style_resources[0].attributes) {
        original_attributes[style_id].insert(attr_id);
      }
    }
  }

  for (const auto& data : test_data) {
    uint32_t style_id = get_style_id(data.style_name);
    modifications.emplace_back(style_id, data.remove_attr_id);
    modifications.emplace_back(style_id, data.add_attr_id, data.add_value);
  }

  res_table->apply_attribute_removals_and_additions(modifications, paths);

  auto new_res_table = resources.load_res_table();
  auto updated_style_map = new_res_table->get_style_map();

  for (const auto& data : test_data) {
    uint32_t style_id = get_style_id(data.style_name);
    const auto& attributes = updated_style_map[style_id][0].attributes;

    EXPECT_THAT(attributes, Not(Contains(Key(data.remove_attr_id))))
        << "Attribute not removed from " << data.style_name;
    EXPECT_THAT(attributes, Contains(Key(data.add_attr_id)))
        << "Attribute not added to " << data.style_name;

    const auto& added_attr = attributes.at(data.add_attr_id);
    if (data.add_attr_id == kEnabledAttrId) {
      EXPECT_EQ(added_attr.get_data_type(),
                android::Res_value::TYPE_INT_BOOLEAN);
      EXPECT_TRUE(added_attr.get_value_bytes() != 0);
    } else if (data.add_attr_id == kTextStyleAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_STRING);
      EXPECT_EQ(added_attr.get_value_string().value(), "New String");
    } else if (data.add_attr_id == kTextColorAttrId) {
      EXPECT_EQ(added_attr.get_data_type(), android::Res_value::TYPE_REFERENCE);
      EXPECT_EQ(added_attr.get_value_bytes(), 0x7f030002);
    }

    UnorderedSet<uint32_t> expected_attrs = original_attributes[style_id];
    expected_attrs.erase(data.remove_attr_id);
    expected_attrs.insert(data.add_attr_id);

    UnorderedSet<uint32_t> actual_attrs;
    for (const auto& [attr_id, _] : attributes) {
      actual_attrs.insert(attr_id);
    }

    EXPECT_THAT(actual_attrs, Eq(expected_attrs))
        << "Attribute set mismatch for " << data.style_name;
  }
}

TEST_F(BundleResourcesTest, TestResourceExists) {
  auto directory = resources.get_directory();
  auto res_pb_file_path = directory + "/base/resources.pb";
  auto res_table = resources.load_res_table();

  {
    UnorderedSet<uint32_t> resource_ids;
    std::vector<std::string> names = {"ChooseMe", "ParentWithAttr",
                                      "IDontExist"};

    for (const auto& name : names) {
      auto ids = res_table->get_res_ids_by_name(name);
      if (ids.empty()) {
        resource_ids.insert(0x12345678);
      } else {
        resource_ids.insert(ids[0]);
      }
    }

    assert_resources_in_at_most_one_file(resource_ids, {res_pb_file_path});
  }

  {
    UnorderedSet<uint32_t> resource_ids;
    std::vector<std::string> names = {
        "ChooseMe",
        "ParentWithAttr",
    };

    for (const auto& name : names) {
      auto ids = res_table->get_res_ids_by_name(name);
      EXPECT_THAT(ids, SizeIs(1));
      resource_ids.insert(ids[0]);
    }

    assert_resources_in_at_most_one_file(resource_ids, {res_pb_file_path});
  }
}
void verify_attributes(const resources::StyleResource::AttrMap& attributes,
                       const std::vector<uint32_t>& expected) {
  for (uint32_t attr_id : expected) {
    EXPECT_THAT(attributes, Contains(Key(attr_id)))
        << "Attribute 0x" << std::hex << attr_id << std::dec
        << " was not found in style";
  }
  EXPECT_EQ(attributes.size(), expected.size());
}

TEST_F(BundleResourcesTest, TestApplyStyleMerges) {
  ResourceValueMergingPass pass;

  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  auto style_info = res_table->load_style_info();

  auto app_theme_light_id =
      res_table->get_res_ids_by_name("AppTheme.Light").at(0);
  auto app_theme_light_blue_id =
      res_table->get_res_ids_by_name("AppTheme.Light.Blue").at(0);
  auto app_theme_light_blue_no_action_bar_id =
      res_table->get_res_ids_by_name("AppTheme.Light.Blue.NoActionBar").at(0);

  const std::vector<uint32_t> light_attributes = {kTextColorAttrId,
                                                  kBackgroundAttrId};
  const std::vector<uint32_t> blue_attributes = {kColorPrimaryAttrId,
                                                 kColorAccent};
  const std::vector<uint32_t> no_action_bar_attributes = {kWindowNoTitle,
                                                          kWindowActionBar};

  // First merge: AppTheme.Light into its children
  std::vector<uint32_t> resources_to_merge = {app_theme_light_id};
  auto modifications = pass.get_parent_and_attribute_modifications_for_merging(
      style_info, resources_to_merge);

  res_table->apply_style_merges({modifications}, paths);

  res_table = resources.load_res_table();
  style_info = res_table->load_style_info();

  // Verify that AppTheme.Light.Blue now contains both its own attributes and
  // Light's attributes
  auto blue_style =
      res_table->get_style_map().at(app_theme_light_blue_id).at(0);

  std::vector<uint32_t> expected_blue_attributes = blue_attributes;
  expected_blue_attributes.insert(expected_blue_attributes.end(),
                                  light_attributes.begin(),
                                  light_attributes.end());

  verify_attributes(blue_style.attributes, expected_blue_attributes);

  // Second merge: AppTheme.Light.Blue into its children
  resources_to_merge = {app_theme_light_blue_id};
  modifications = pass.get_parent_and_attribute_modifications_for_merging(
      style_info, resources_to_merge);

  res_table->apply_style_merges({modifications}, paths);

  // Verify that NoActionBar now contains all attributes from the hierarchy
  auto no_action_bar_style = resources.load_res_table()
                                 ->get_style_map()
                                 .at(app_theme_light_blue_no_action_bar_id)
                                 .at(0);

  std::vector<uint32_t> expected_no_action_bar_attributes =
      no_action_bar_attributes;
  expected_no_action_bar_attributes.insert(
      expected_no_action_bar_attributes.end(),
      blue_attributes.begin(),
      blue_attributes.end());
  expected_no_action_bar_attributes.insert(
      expected_no_action_bar_attributes.end(),
      light_attributes.begin(),
      light_attributes.end());
  verify_attributes(no_action_bar_style.attributes,
                    expected_no_action_bar_attributes);
}

TEST_F(BundleResourcesTest, TestApplyStyleChained) {
  ResourceValueMergingPass pass;

  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();
  auto style_info = res_table->load_style_info();

  auto app_theme_light_id =
      res_table->get_res_ids_by_name("AppTheme.Light").at(0);
  auto app_theme_light_blue_id =
      res_table->get_res_ids_by_name("AppTheme.Light.Blue").at(0);
  auto app_theme_light_blue_no_action_bar_id =
      res_table->get_res_ids_by_name("AppTheme.Light.Blue.NoActionBar").at(0);

  const std::vector<uint32_t> light_attributes = {kTextColorAttrId,
                                                  kBackgroundAttrId};
  const std::vector<uint32_t> blue_attributes = {kColorPrimaryAttrId,
                                                 kColorAccent};
  const std::vector<uint32_t> no_action_bar_attributes = {kWindowNoTitle,
                                                          kWindowActionBar};

  // Merge both Light and Light.Blue in one operation
  std::vector<uint32_t> resources_to_merge = {app_theme_light_id,
                                              app_theme_light_blue_id};
  auto modifications = pass.get_parent_and_attribute_modifications_for_merging(
      style_info, resources_to_merge);

  res_table->apply_style_merges({modifications}, paths);

  res_table = resources.load_res_table();
  style_info = res_table->load_style_info();

  // Verify that NoActionBar now contains all attributes from the hierarchy
  auto no_action_bar_style = res_table->get_style_map()
                                 .at(app_theme_light_blue_no_action_bar_id)
                                 .at(0);

  std::vector<uint32_t> expected_no_action_bar_attributes =
      no_action_bar_attributes;
  expected_no_action_bar_attributes.insert(
      expected_no_action_bar_attributes.end(),
      blue_attributes.begin(),
      blue_attributes.end());
  expected_no_action_bar_attributes.insert(
      expected_no_action_bar_attributes.end(),
      light_attributes.begin(),
      light_attributes.end());
  verify_attributes(no_action_bar_style.attributes,
                    expected_no_action_bar_attributes);
}

TEST_F(BundleResourcesTest, TestAddStyles) {
  auto res_table = resources.load_res_table();
  const auto& paths = resources.find_resources_files();

  std::vector<std::string> styles = {"ChooseMe",
                                     "ParentWithAttr",
                                     "ChildWithParentAttr",
                                     "CustomText",
                                     "CustomText.Prickly",
                                     "CustomText.Unused",
                                     "ThemeParent",
                                     "ThemeA",
                                     "ThemeB",
                                     "ThemeUnused",
                                     "DupTheme1",
                                     "DupTheme2",
                                     "StyleNotSorted",
                                     "StyleSorted",
                                     "ThemeDifferentA",
                                     "ThemeDifferentB",
                                     "AmbiguousParent",
                                     "AmbiguousSmall",
                                     "AmbiguousBig",
                                     "SimpleParent1",
                                     "SimpleParent2",
                                     "Confusing",
                                     "Unclear",
                                     "AppTheme",
                                     "AppTheme.Light",
                                     "AppTheme.Light.Blue",
                                     "AppTheme.Light.Blue.NoActionBar"};

  uint32_t new_style_id = 0;
  for (const auto& name : styles) {
    auto ids = res_table->get_res_ids_by_name(name);
    for (const auto id : ids) {
      new_style_id = std::max(new_style_id, id);
    }
  }
  new_style_id++;
  resources::StyleModificationSpec::Modification new_style_mod(new_style_id);

  res_table->add_styles({new_style_mod}, paths);

  auto new_res_table = resources.load_res_table();
  auto style_map = new_res_table->get_style_map();

  EXPECT_THAT(style_map, Contains(Key(new_style_id)))
      << "New style with ID 0x" << std::hex << new_style_id << std::dec
      << " was not created";

  const auto& style_resources = style_map.at(new_style_id);
  EXPECT_THAT(style_resources, SizeIs(1));
  EXPECT_EQ(style_resources[0].parent, 0)
      << "New style should have no parent (0)";
  EXPECT_TRUE(style_resources[0].attributes.empty())
      << "New style should have no attributes";
}
