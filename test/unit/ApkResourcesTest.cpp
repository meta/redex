/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <fstream>
#include <iterator>
#include <set>
#include <sstream>

#include <boost/filesystem/directory.hpp>
#include <boost/filesystem/operations.hpp>
#include <boost/filesystem/path.hpp>
#include <gtest/gtest.h>

#include "ApkResources.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DedupResources.h"
#include "DexAnnotation.h"
#include "DexClass.h"
#include "GlobalConfig.h"
#include "IRAssembler.h"
#include "OptimizeResources.h"
#include "PassManager.h"
#include "ReachableResources.h"
#include "RedexMappedFile.h"
#include "RedexResources.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "ResourceValueMergingPass.h"
#include "ResourcesTestDefs.h"
#include "ResourcesValidationHelper.h"
#include "SplitResourceTables.h"
#include "Styles.h"
#include "androidfw/ResourceTypes.h"
#include "arsc/TestStructures.h"
#include "utils/Serialize.h"

using namespace boost::filesystem;

namespace {
// Make a temp dir and copy of input manifest file. Used to allow test cases
// to modify the file without interfering with other runs of the test.
void setup_resources_and_run(
    const std::function<void(const std::string& extract_dir, ApkResources*)>&
        callback) {
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  boost::filesystem::path p(tmp_dir.path);
  redex::copy_file(get_env("test_manifest_path"),
                   (p / "AndroidManifest.xml").string());
  redex::copy_file(get_env("test_res_path"), (p / "resources.arsc").string());

  auto layout_dir = p / "res/layout";
  create_directories(layout_dir);
  auto layout_dest = layout_dir.string() + "/activity_main.xml";
  redex::copy_file(get_env("test_layout_path"), layout_dest);

  auto raw_dir = p / "res/raw/";
  create_directories(raw_dir);

  path test_raw_path(get_env("test_raw_path"));
  for (const auto& entry :
       boost::filesystem::directory_iterator(test_raw_path)) {
    auto file = entry.path().filename().string();
    auto file_dest = raw_dir.string() + file;
    auto file_source = entry.path().string();
    redex::copy_file(file_source, file_dest);
  }

  ApkResources resources(tmp_dir.path);
  callback(tmp_dir.path, &resources);
}

// Moves every file the resource table names to a short path directly under
// res/ and points the table at it, as the resource path shortening of Android
// build tools does: res/raw/keep_resources1.xml becomes, say, res/3.xml.
void shorten_resource_paths(const std::string& extract_dir) {
  ApkResources resources(extract_dir);
  auto res_table = resources.load_res_table();
  std::map<std::string, std::string> old_to_new;
  for (auto id : res_table->sorted_res_ids) {
    for (const auto& file : res_table->get_files_by_rid(id)) {
      if (!old_to_new.contains(file)) {
        auto short_path = std::string(RES_DIRECTORY) + "/" +
                          std::to_string(old_to_new.size()) +
                          path(file).extension().string();
        old_to_new.emplace(file, std::move(short_path));
      }
    }
  }
  for (const auto& [old_path, new_path] : old_to_new) {
    auto old_file = path(extract_dir) / old_path;
    if (exists(old_file)) {
      rename(old_file, path(extract_dir) / new_path);
    }
  }
  res_table->obfuscate_resource_and_serialize(resources.find_resources_files(),
                                              old_to_new, {}, {}, {});
}

// Moves the last resource of type raw to a new type named raw.2, as
// SplitResourceTablesPass does when it splits a type, and returns its file.
std::string split_last_raw_resource(const std::string& extract_dir) {
  ApkResources resources(extract_dir);
  auto res_table = resources.load_res_table();
  auto raw_types =
      res_table->get_types_by_name(UnorderedSet<std::string>{"raw"});
  auto raw_type = *unordered_any(raw_types);
  uint32_t last_raw_id = 0;
  for (auto id : res_table->sorted_res_ids) {
    if ((id & TYPE_MASK_BIT) == raw_type) {
      last_raw_id = id;
    }
  }
  auto file = res_table->get_files_by_rid(last_raw_id).at(0);
  std::vector<std::string> type_names;
  res_table->get_type_names(&type_names);
  auto new_type_idx = static_cast<uint8_t>(type_names.size() + 1);
  std::vector<android::ResTable_config> configs;
  res_table->get_configurations(APPLICATION_PACKAGE, "raw", &configs);
  std::vector<android::ResTable_config*> config_ptrs;
  config_ptrs.reserve(configs.size());
  for (auto& config : configs) {
    config_ptrs.emplace_back(&config);
  }
  res_table->define_type(APPLICATION_PACKAGE, new_type_idx, "raw.2",
                         config_ptrs, {last_raw_id});
  res_table->delete_resource(last_raw_id);
  uint32_t new_id =
      PACKAGE_RESID_START | (new_type_idx << TYPE_INDEX_BIT_SHIFT);
  res_table->remap_res_ids_and_serialize(resources.find_resources_files(),
                                         {{last_raw_id, new_id}});
  return extract_dir + "/" + file;
}

std::string read_file(const std::string& file_path) {
  std::ifstream in(file_path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

const UnorderedSet<std::string> EXPECTED_KEEP_RESOURCES{
    "CronetProviderClassName", "FooProviderClassName",
    "BarProviderClassName",    "AnakinProviderClassName",
    "YodaProviderClassName",   "PadmeProviderClassName",
    "NabooProviderClassName",  "ObiWanProviderClassName"};

DexStoresVector make_empty_stores() {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({});
  stores.emplace_back(store);
  return stores;
}

// Runs OptimizeResourcesPass, configured by pass_config, on the APK extracted
// to extract_dir.
void run_optimize_resources(const std::string& extract_dir,
                            const Json::Value& pass_config) {
  auto out_dir = redex::make_tmp_dir("ApkResourcesTestOut%%%%%%%%");
  create_directories(path(out_dir.path) / "meta");
  Json::Value json;
  json["apk_dir"] = extract_dir;
  json["redex"]["passes"].append("OptimizeResourcesPass");
  json["OptimizeResourcesPass"] = pass_config;
  ConfigFiles config(json, out_dir.path);
  config.parse_global_config();
  OptimizeResourcesPass pass;
  PassManager manager({&pass}, config);
  auto stores = make_empty_stores();
  manager.run_passes(stores, config);
}

// Asserts that the given loaded resources.arsc file has an overlayable entry
// with two policies.
#define ASSERT_OVERLAYABLES(res_table)                                         \
  ({                                                                           \
    auto _arsc_file = (ResourcesArscFile*)(res_table).get();                   \
    auto& _table_parser = _arsc_file->get_table_snapshot().get_parsed_table(); \
    EXPECT_EQ(_table_parser.m_package_overlayables.size(), 1)                  \
        << "Package expected to have two <overlayable> elements!";             \
    EXPECT_EQ(_table_parser.m_package_overlayables.begin()->second.size(), 2)  \
        << "Package expected to have two <overlayable> elements!";             \
  })
} // namespace

TEST(ApkResources, TestReadManifest) {
  setup_resources_and_run(
      [&](const std::string& /*extract_dir*/, ApkResources* resources) {
        auto result = resources->get_min_sdk();
        EXPECT_EQ(*result, 21);

        auto package_name = resources->get_manifest_package_name();
        EXPECT_STREQ(package_name->c_str(), "com.fb.bundles");

        EXPECT_EQ(resources->get_version_name(), "1.0");
      });
}

namespace {
// Runs `callback` on an APK directory holding only the manifest named by the
// environment variable `manifest_env`.
void run_with_manifest(const char* manifest_env,
                       const std::function<void(ApkResources*)>& callback) {
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  redex::copy_file(get_env(manifest_env),
                   (path(tmp_dir.path) / "AndroidManifest.xml").string());
  ApkResources resources(tmp_dir.path);
  callback(&resources);
}
} // namespace

TEST(ApkResources, ManifestAttributesInOtherNamespacesAreIgnored) {
  run_with_manifest(
      "foreign_attributes_first_manifest_path", [](ApkResources* resources) {
        EXPECT_EQ(resources->get_min_sdk(), std::optional<int32_t>(21));
        EXPECT_EQ(resources->get_manifest_package_name(),
                  std::optional<std::string>("com.a"));
        auto manifest_info = resources->get_manifest_class_info();
        EXPECT_EQ(manifest_info.application_classes.size(), 1);
        EXPECT_EQ(
            manifest_info.application_classes.count("Lcom/a/MyApplication;"),
            1);
        ASSERT_EQ(manifest_info.component_tags.size(), 1);
        const auto& activity = manifest_info.component_tags[0];
        EXPECT_EQ(activity.classname, "Lcom/a/MainActivity;");
        EXPECT_EQ(activity.is_exported, BooleanXMLAttribute::True);
      });
  run_with_manifest(
      "foreign_attributes_only_manifest_path", [](ApkResources* resources) {
        EXPECT_EQ(resources->get_min_sdk(), std::nullopt);
        EXPECT_EQ(resources->get_version_name(), std::nullopt);
        auto manifest_info = resources->get_manifest_class_info();
        EXPECT_EQ(manifest_info.application_classes.size(), 0);
        ASSERT_EQ(manifest_info.component_tags.size(), 1);
        const auto& activity = manifest_info.component_tags[0];
        EXPECT_EQ(activity.classname, "Lcom/a/MainActivity;");
        EXPECT_EQ(activity.is_exported, BooleanXMLAttribute::Undefined);
      });
}

namespace {

// Edits the start tags, end tags and attributes of a binary XML file in place.
class XmlEditor : public arsc::SimpleXmlParser {
 public:
  std::function<void(XmlEditor&, android::ResXMLTree_attrExt*)> on_start_tag =
      [](XmlEditor&, android::ResXMLTree_attrExt*) {};
  std::function<void(XmlEditor&, android::ResXMLTree_endElementExt*)>
      on_end_tag = [](XmlEditor&, android::ResXMLTree_endElementExt*) {};
  std::function<void(
      XmlEditor&, android::ResXMLTree_attrExt*, android::ResXMLTree_attribute*)>
      on_attribute = [](XmlEditor&,
                        android::ResXMLTree_attrExt*,
                        android::ResXMLTree_attribute*) {};

  // The string at `ref` in the file's string pool.
  std::string str(const android::ResStringPool_ref& ref) {
    return str(dtohl(ref.index));
  }
  std::string str(uint32_t index) {
    return arsc::get_string_from_pool(global_strings(), index);
  }

  // Overwrites the `pos`th character of the short string at `index` in the
  // file itself; global_strings() is a copy.
  void set_char(uint32_t index, size_t pos, char16_t c) {
    auto* base = reinterpret_cast<char*>(m_pool);
    auto* offsets =
        reinterpret_cast<uint32_t*>(base + dtohs(m_pool->header.headerSize));
    char* chars = base + dtohl(m_pool->stringsStart) + dtohl(offsets[index]);
    if (global_strings().isUTF8()) {
      // One byte each for the UTF-16 and UTF-8 lengths of a short string.
      chars[2 + pos] = static_cast<char>(c);
    } else {
      // One unit for the length of a short string.
      reinterpret_cast<char16_t*>(chars)[1 + pos] = htods(c);
    }
  }

  bool visit_global_strings(android::ResStringPool_header* pool) override {
    m_pool = pool;
    return arsc::SimpleXmlParser::visit_global_strings(pool);
  }

  // The index of `s` in the file's string pool, which must hold it.
  uint32_t index_of(const std::string& s) {
    android::String16 s16(s.c_str());
    ssize_t index = global_strings().indexOfString(s16.string(), s16.size());
    EXPECT_GE(index, 0) << "no string " << s;
    return htodl(static_cast<uint32_t>(index));
  }

  bool visit_start_tag(android::ResXMLTree_node* node,
                       android::ResXMLTree_attrExt* extension) override {
    on_start_tag(*this, extension);
    return arsc::SimpleXmlParser::visit_start_tag(node, extension);
  }
  bool visit_end_tag(android::ResXMLTree_node* node,
                     android::ResXMLTree_endElementExt* extension) override {
    on_end_tag(*this, extension);
    return arsc::SimpleXmlParser::visit_end_tag(node, extension);
  }
  bool visit_attribute(android::ResXMLTree_node* node,
                       android::ResXMLTree_attrExt* extension,
                       android::ResXMLTree_attribute* attribute) override {
    on_attribute(*this, extension, attribute);
    return arsc::SimpleXmlParser::visit_attribute(node, extension, attribute);
  }

  // Copies the sample APK's binary manifest into `dir`, edited in place.
  void edit_sample_manifest(const std::string& dir) {
    auto manifest = dir + "/AndroidManifest.xml";
    redex::copy_file(get_env("test_manifest_path"), manifest);
    auto file = RedexMappedFile::open(manifest, /* read_only= */ false);
    ASSERT_TRUE(visit(file.data(), file.size()));
  }

 private:
  android::ResStringPool_header* m_pool{nullptr};
};

} // namespace

TEST(ApkResources, TestReadVersionNameWithoutRawText) {
  // aapt keeps an attribute's raw text only optionally; the typed value holds
  // the compiled string.
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  XmlEditor editor;
  editor.on_attribute = [](XmlEditor& e, android::ResXMLTree_attrExt*,
                           android::ResXMLTree_attribute* attribute) {
    if (e.str(attribute->name) == "versionName") {
      attribute->rawValue.index = htodl(static_cast<uint32_t>(-1));
    }
  };
  editor.edit_sample_manifest(tmp_dir.path);
  EXPECT_EQ(ApkResources(tmp_dir.path).get_version_name(), "1.0");
}

TEST(ApkResources, TestReadVersionNameKeepsEmbeddedNul) {
  // "1.0" becomes "1", U+0000, "0" in place in the file's string pool.
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  XmlEditor editor;
  editor.on_attribute = [](XmlEditor& e, android::ResXMLTree_attrExt*,
                           android::ResXMLTree_attribute* attribute) {
    if (e.str(attribute->name) == "versionName") {
      ASSERT_EQ(e.str(attribute->typedValue.data), "1.0");
      e.set_char(dtohl(attribute->typedValue.data), 1, 0);
    }
  };
  editor.edit_sample_manifest(tmp_dir.path);
  EXPECT_EQ(ApkResources(tmp_dir.path).get_version_name(),
            std::string("1\0"
                        "0",
                        3));
}

TEST(ApkResources, TestReadVersionNameBeyondBmp) {
  // "1.0" becomes "1.0" followed by U+1F600, in a UTF-8 pool as aapt writes
  // it: modified UTF-8, where U+1F600 is the two three-byte surrogates
  // ED A0 BD ED B8 80. The version name comes back in standard UTF-8, as a
  // bundle holds it.
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  std::optional<uint32_t> version_idx;
  XmlEditor editor;
  editor.on_attribute = [&](XmlEditor& e, android::ResXMLTree_attrExt*,
                            android::ResXMLTree_attribute* attribute) {
    if (e.str(attribute->name) == "versionName") {
      version_idx = dtohl(attribute->typedValue.data);
    }
  };
  editor.edit_sample_manifest(tmp_dir.path);
  ASSERT_TRUE(version_idx.has_value());
  const auto& pool = editor.global_strings();
  ASSERT_EQ(arsc::get_string_from_pool(pool, *version_idx), "1.0");
  arsc::ResStringPoolBuilder builder(android::ResStringPool_header::UTF8_FLAG);
  for (size_t i = 0; i < pool.size(); ++i) {
    if (i == *version_idx) {
      builder.add_string(std::string("1.0\xED\xA0\xBD\xED\xB8\x80"));
    } else {
      builder.add_string(pool, i);
    }
  }
  auto manifest = tmp_dir.path + "/AndroidManifest.xml";
  std::string bytes;
  {
    std::ifstream in(manifest, std::ios::binary);
    bytes.assign(std::istreambuf_iterator<char>(in), {});
  }
  android::Vector<char> out;
  arsc::replace_xml_string_pool(
      reinterpret_cast<android::ResChunk_header*>(bytes.data()), bytes.size(),
      builder, &out);
  {
    std::ofstream os(manifest, std::ios::binary | std::ios::trunc);
    os.write(out.array(), static_cast<std::streamsize>(out.size()));
  }
  EXPECT_EQ(ApkResources(tmp_dir.path).get_version_name(),
            "1.0\xF0\x9F\x98\x80");
}

TEST(ApkResources, TestReadVersionNameOnlyFromRootElement) {
  // The root element's versionName loses its namespace, and the first child,
  // <instrumentation android:name=... >, becomes
  // <manifest android:versionName=... >.
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  XmlEditor editor;
  size_t start_tags = 0;
  editor.on_start_tag = [&](XmlEditor& e,
                            android::ResXMLTree_attrExt* extension) {
    if (++start_tags == 2) {
      ASSERT_EQ(e.str(extension->name), "instrumentation");
      extension->name.index = e.index_of("manifest");
    }
  };
  editor.on_end_tag = [](XmlEditor& e,
                         android::ResXMLTree_endElementExt* extension) {
    if (e.str(extension->name) == "instrumentation") {
      extension->name.index = e.index_of("manifest");
    }
  };
  editor.on_attribute = [&](XmlEditor& e, android::ResXMLTree_attrExt*,
                            android::ResXMLTree_attribute* attribute) {
    if (start_tags == 1 && e.str(attribute->name) == "versionName") {
      attribute->ns.index = htodl(static_cast<uint32_t>(-1));
    } else if (start_tags == 2 && e.str(attribute->name) == "name") {
      attribute->name.index = e.index_of("versionName");
    }
  };
  editor.edit_sample_manifest(tmp_dir.path);
  EXPECT_EQ(ApkResources(tmp_dir.path).get_version_name(), std::nullopt);
}

TEST(ApkResources, TestReadVersionNameWithoutManifest) {
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  ApkResources resources(tmp_dir.path);
  EXPECT_EQ(resources.get_version_name(), std::nullopt);
}

TEST(ApkResources, ReadLayoutResolveRefs) {
  setup_resources_and_run(
      [&](const std::string& /* unused */, ApkResources* resources) {
        UnorderedSet<std::string> layout_classes;
        UnorderedSet<std::string> attrs_to_read;
        attrs_to_read.emplace(ONCLICK_ATTRIBUTE);
        std::unordered_multimap<std::string, std::string> attribute_values;
        resources->collect_layout_classes_and_attributes(
            attrs_to_read, &layout_classes, &attribute_values);

        EXPECT_EQ(layout_classes.size(), 4);
        EXPECT_EQ(attribute_values.size(), 2);

        // One reference should have been resolved to two possible classes.
        EXPECT_EQ(layout_classes.count("A"), 1);
        EXPECT_EQ(layout_classes.count("B"), 1);
        EXPECT_EQ(layout_classes.count("com.fb.bundles.WickedCoolButton"), 1);
        EXPECT_EQ(layout_classes.count("com.fb.bundles.NiftyViewGroup"), 1);
      });
}

TEST(ApkResources, TestReadingWritingOverlays) {
  setup_resources_and_run([&](const std::string& temp_dir_path,
                              ApkResources* resources) {
    // Stash the original for comparisons.
    auto arsc_path =
        (boost::filesystem::path(temp_dir_path) / "resources.arsc").string();
    redex::copy_file(arsc_path, arsc_path + ".orig");
    auto res_table = resources->load_res_table();
    ASSERT_OVERLAYABLES(res_table);
    // Check the correct ids are returned as roots.
    auto overlayables = res_table->get_overlayable_id_roots();
    EXPECT_EQ(overlayables.size(),
              sample_app::EXPECTED_OVERLAYABLE_RESOURCES.size());
    for (auto& name : sample_app::EXPECTED_OVERLAYABLE_RESOURCES) {
      EXPECT_TRUE(is_overlayable(name, res_table.get()))
          << name << " is not overlayable!";
    }
    // Make a remapping that doesn't change anything, just to ensure builder
    // code is emitting the same file as was given.
    std::map<uint32_t, uint32_t> no_change_remapping;
    for (auto id : res_table->sorted_res_ids) {
      no_change_remapping.emplace(id, id);
    }
    res_table->remap_res_ids_and_serialize({}, no_change_remapping);
    EXPECT_TRUE(redex::are_files_equal(arsc_path, arsc_path + ".orig"))
        << "Round trip serialization is not equivalent!";
  });
}

TEST(ApkResources, TestRemappingOverlays) {
  setup_resources_and_run([&](const std::string& temp_dir_path,
                              ApkResources* resources) {
    // Stash the original for comparisons.
    auto arsc_path =
        (boost::filesystem::path(temp_dir_path) / "resources.arsc").string();
    auto arsc_size = boost::filesystem::file_size(arsc_path);
    auto res_table = resources->load_res_table();
    ASSERT_OVERLAYABLES(res_table);
    // Make a remapping that changes the last value in the binary file.
    std::map<uint32_t, uint32_t> remapping;
    for (auto id : res_table->sorted_res_ids) {
      remapping.emplace(id, id);
    }
    auto id = res_table->name_to_ids["yummy_orange"][0];
    constexpr uint32_t expected_value = 0x7f999999;
    remapping[id] = expected_value;
    res_table->remap_res_ids_and_serialize({}, remapping);
    // Verify the remapping took effect, which should rewrite the last 4 bytes
    // of the file.
    auto mapped_file = RedexMappedFile::open(arsc_path);
    auto* id_ptr =
        (uint32_t*)(mapped_file.const_data() + arsc_size - sizeof(uint32_t));
    EXPECT_EQ(*id_ptr, expected_value) << "Last ID was not remapped!";
  });
}

TEST(ApkResources, TestDeleteOverlayableIds) {
  // Make a hypothetical .arsc file with 3 dimensions, two of which are
  // overlayable. In a few steps the overlayable ids will be deleted, to verify
  // the overlayable header and policy shrinks, and is removed entirely.
  //
  // According to aapt2, it looks like the following:
  //
  // Binary APK
  // Package name=foo id=7f
  //   type dimen id=01 entryCount=3
  //     resource 0x7f010000 dimen/one
  //       () 10.000000dp
  //     resource 0x7f010001 dimen/two OVERLAYABLE
  //       () 20.000000dp
  //     resource 0x7f010002 dimen/three OVERLAYABLE
  //       () 30.000000dp
  auto global_strings_builder = std::make_shared<arsc::ResStringPoolBuilder>(
      android::ResStringPool_header::UTF8_FLAG);
  auto key_strings_builder = std::make_shared<arsc::ResStringPoolBuilder>(
      android::ResStringPool_header::UTF8_FLAG);
  key_strings_builder->add_string("one");
  key_strings_builder->add_string("two");
  key_strings_builder->add_string("three");
  auto type_strings_builder = std::make_shared<arsc::ResStringPoolBuilder>(0);
  type_strings_builder->add_string("dimen");

  auto package_builder =
      std::make_shared<arsc::ResPackageBuilder>(&foo_package);
  package_builder->set_key_strings(key_strings_builder);
  package_builder->set_type_strings(type_strings_builder);

  auto table_builder = std::make_shared<arsc::ResTableBuilder>();
  table_builder->set_global_strings(global_strings_builder);
  table_builder->add_package(package_builder);

  // dimen
  std::vector<android::ResTable_config*> dimen_configs{&default_config};
  std::vector<uint32_t> dimen_flags{0, 0, 0};
  auto dimen_type_definer = std::make_shared<arsc::ResTableTypeDefiner>(
      foo_package.id,
      1,
      dimen_configs,
      dimen_flags,
      false /* enable_canonical_entries */,
      false /* enable_sparse_encoding */);
  package_builder->add_type(dimen_type_definer);

  // Add the three entries
  EntryAndValue one(0, android::Res_value::TYPE_DIMENSION, 0xa01 /* 10dp */);
  EntryAndValue two(1, android::Res_value::TYPE_DIMENSION, 0x1401 /* 20dp */);
  EntryAndValue three(2, android::Res_value::TYPE_DIMENSION, 0x1e01 /* 30dp */);
  dimen_type_definer->add(&default_config, &one);
  dimen_type_definer->add(&default_config, &two);
  dimen_type_definer->add(&default_config, &three);

  // Basic info to describe two overlayable ids.
  uint32_t initial_ids[2] = {0x7f010001, 0x7f010002};
  uint32_t policy_size =
      sizeof(android::ResTable_overlayable_policy_header) + sizeof(initial_ids);

  android::ResTable_overlayable_policy_header policy{};
  policy.header.type = android::RES_TABLE_OVERLAYABLE_POLICY_TYPE;
  policy.header.headerSize =
      sizeof(android::ResTable_overlayable_policy_header);
  policy.header.size = policy_size;
  policy.entry_count = 2;
  policy.policy_flags = android::ResTable_overlayable_policy_header::SIGNATURE;

  android::ResTable_overlayable_header overlayable{};
  overlayable.header.type = android::RES_TABLE_OVERLAYABLE_TYPE;
  overlayable.header.headerSize = sizeof(android::ResTable_overlayable_header);
  overlayable.header.size =
      sizeof(android::ResTable_overlayable_header) + policy_size;
  overlayable.name[0] = 'y';
  overlayable.name[1] = 'o';

  arsc::OverlayInfo overlay_info(&overlayable);
  overlay_info.policies.emplace(&policy, initial_ids);
  package_builder->add_overlay(overlay_info);

  android::Vector<char> table_data;
  table_builder->serialize(&table_data);

  // Simple function to assert the number of overlayable related headers parsed.
  auto run_verify = [](ResourceTableFile* res_table,
                       size_t overlayable_count,
                       size_t policy_count,
                       const std::vector<uint32_t>& expected_ids) {
    auto* arsc_table = dynamic_cast<ResourcesArscFile*>(res_table);
    auto& parsed_table = arsc_table->get_table_snapshot().get_parsed_table();
    auto& parsed_overlays_map =
        parsed_table.m_package_overlayables.begin()->second;
    EXPECT_EQ(parsed_overlays_map.size(), overlayable_count)
        << "Incorrect size of overlayable headers";
    if (overlayable_count > 0) {
      auto* header = parsed_overlays_map.begin()->first;
      auto& parsed_info = parsed_overlays_map.begin()->second;
      EXPECT_EQ(parsed_info.policies.size(), policy_count)
          << "Incorrect size of policy headers";
      auto* policy_header = parsed_info.policies.begin()->first;
      EXPECT_EQ(policy_header->entry_count, expected_ids.size())
          << "Incorrect number of overlayable ids!";
      EXPECT_EQ(policy_header->header.size,
                sizeof(android::ResTable_overlayable_policy_header) +
                    expected_ids.size() * sizeof(uint32_t))
          << "Policy header size is incorrect.";
      EXPECT_EQ(header->header.size,
                sizeof(android::ResTable_overlayable_header) +
                    policy_header->header.size)
          << "Overlayable header size is incorrect.";
      auto* parsed_ids = parsed_info.policies.begin()->second;
      for (size_t i = 0; i < expected_ids.size(); i++) {
        EXPECT_EQ(parsed_ids[i], expected_ids[i])
            << "Incorrect ID at index " << i;
      }
    }
  };

  // Parse the above file and start deleting from it.
  auto tmp_dir = redex::make_tmp_dir("ApkResourcesTest%%%%%%%%");
  boost::filesystem::path tmp_path(tmp_dir.path);
  arsc::write_bytes_to_file(table_data, (tmp_path / "resources.arsc").string());

  // Base state
  {
    ApkResources resources(tmp_dir.path);
    auto res_table = resources.load_res_table();
    run_verify(res_table.get(), 1, 1, {0x7f010001, 0x7f010002});

    // Delete 0x7f010002
    res_table->delete_resource(0x7f010002);
    std::map<uint32_t, uint32_t> remapping{{0x7f010000, 0x7f010000},
                                           {0x7f010001, 0x7f010001}};
    res_table->remap_res_ids_and_serialize({}, remapping);
  }

  // After first deletion, file should look like this:
  //
  // Binary APK
  // Package name=foo id=7f
  //   type dimen id=01 entryCount=2
  //     resource 0x7f010000 dimen/one
  //       () 10.000000dp
  //     resource 0x7f010001 dimen/two OVERLAYABLE
  //       () 20.000000dp
  {
    ApkResources resources(tmp_dir.path);
    auto res_table = resources.load_res_table();
    run_verify(res_table.get(), 1, 1, {0x7f010001});

    // Delete 0x7f010001
    res_table->delete_resource(0x7f010001);
    std::map<uint32_t, uint32_t> remapping{{0x7f010000, 0x7f010000}};
    res_table->remap_res_ids_and_serialize({}, remapping);
  }

  // After second deletion, file should look like this:
  //
  // Binary APK
  // Package name=foo id=7f
  //   type dimen id=01 entryCount=1
  //     resource 0x7f010000 dimen/one
  //       () 10.000000dp
  {
    ApkResources resources(tmp_dir.path);
    auto res_table = resources.load_res_table();
    run_verify(res_table.get(), 0, 0, {});
  }
}

TEST(ApkResources, TestReachableRoots) {
  std::unordered_set<std::string> expected_resource_roots{
      "keep_me_unused_color", "keep_me_unused_str", "red", "welcome", "plate"};
  setup_resources_and_run(
      [&](const std::string& temp_dir_path, ApkResources* resources) {
        ResourceConfig global_resources_config;
        resources::ReachabilityOptions options;
        options.assume_reachable_prefixes.emplace_back("keep_me_");
        options.assume_reachable_names.insert("red");
        options.assume_reachable_names.insert("welcome");
        options.assume_reachable_names.insert("plate");
        auto res_table = resources->load_res_table();
        resources::ReachableResources reachable_resources(
            temp_dir_path, global_resources_config, options);
        // For this test, no roots from code are applicable.
        DexStoresVector stores = make_empty_stores();
        auto roots = reachable_resources.get_resource_roots(stores, {});
        for (const auto& name : expected_resource_roots) {
          auto expected_id = res_table->name_to_ids.at(name).at(0);
          EXPECT_EQ(roots.count(expected_id), 1)
              << name << " (0x" << std::hex << expected_id << std::dec
              << ") should have been returned as a reachable root!";
        }
      });
}

TEST(ApkResources, TestKeepResources) {
  setup_resources_and_run(
      [&](const std::string& /* unused */, ApkResources* resources) {
        auto keep_resources_found = resources->get_all_keep_resources();
        EXPECT_EQ(EXPECTED_KEEP_RESOURCES, keep_resources_found);
      });
}

// Keep lists in raw files are still read after path shortening moves them out
// of res/raw/.
TEST(ApkResources, TestKeepResourcesWithShortenedPaths) {
  setup_resources_and_run(
      [&](const std::string& extract_dir, ApkResources* resources) {
        shorten_resource_paths(extract_dir);
        auto keep_resources_found = resources->get_all_keep_resources();
        EXPECT_EQ(EXPECTED_KEEP_RESOURCES, keep_resources_found);
      });
}

// Passes renumber resource ids in every file find_all_xml_files returns, so it
// must leave out raw files wherever path shortening put them.
TEST(ApkResources, FindAllXmlFilesLeavesOutShortenedRawFiles) {
  setup_resources_and_run(
      [&](const std::string& extract_dir, ApkResources* resources) {
        shorten_resource_paths(extract_dir);
        auto res_table = resources->load_res_table();
        auto raw_id = res_table->name_to_ids.at("keep_resources2").at(0);
        auto raw_file =
            extract_dir + "/" + res_table->get_files_by_rid(raw_id).at(0);
        auto layout_id = res_table->name_to_ids.at("activity_main").at(0);
        auto layout_file =
            extract_dir + "/" + res_table->get_files_by_rid(layout_id).at(0);
        auto xml_files = resources->find_all_xml_files();
        EXPECT_EQ(xml_files.count(raw_file), 0) << raw_file;
        EXPECT_EQ(xml_files.count(layout_file), 1) << layout_file;
      });
}

TEST(ApkResources, TestNames) {
  setup_resources_and_run(
      [&](const std::string& /* unused */, ApkResources* resources) {
        auto res_table = resources->load_res_table();
        EXPECT_TRUE(res_table->is_type_named(0x1, "array"));
        EXPECT_TRUE(res_table->is_type_named(0x2, "attr"));
      });
}

TEST(ApkResources, WalkReferences) {
  setup_resources_and_run(
      [&](const std::string& /* unused */, ApkResources* resources) {
        auto res_table = resources->load_res_table();
        validate_walk_references_for_resource(res_table.get());
      });
}

TEST(ApkResources, StyleAnalysis) {
  setup_resources_and_run(
      [&](const std::string& temp_dir_path, ApkResources* resources) {
        auto res_table = resources->load_res_table();
        std::vector<std::string> ambiguous_style_names{
            "AmbiguousBig", "AmbiguousParent", "AmbiguousSmall", "Confusing",
            "DupTheme1",    "DupTheme2",       "NightParent",    "Unclear"};

        DexStoresVector stores = make_empty_stores();
        resources::ReachabilityOptions options;
        UnorderedSet<uint32_t> additional_roots;
        ResourceConfig global_resource_config;
        StyleAnalysis style_analysis(temp_dir_path,
                                     global_resource_config,
                                     options,
                                     stores,
                                     {},
                                     additional_roots);
        auto ambiguous = style_analysis.ambiguous_styles();
        EXPECT_EQ(ambiguous.size(), ambiguous_style_names.size());
        for (auto& name : ambiguous_style_names) {
          auto id = res_table->name_to_ids.at(name).at(0);
          EXPECT_EQ(ambiguous.count(id), 1)
              << "Resource " << name << " should be marked as ambiguous";
        }
      });
}

class ApkResourcesCodeRootsTest : public RedexTest {};

// A static-get method handle of an R field reads the resource id, so the
// resource is a root like one whose field an sget reads. The method handle is
// tool-generated bytecode.
TEST_F(ApkResourcesCodeRootsTest, RFieldReadThroughMethodHandleIsRoot) {
  setup_resources_and_run(
      [&](const std::string& temp_dir_path, ApkResources* resources) {
        ResourceConfig global_resources_config;
        resources::ReachabilityOptions options;
        auto res_table = resources->load_res_table();
        auto get_roots = [&](DexStoresVector& stores) {
          resources::ReachableResources reachable_resources(
              temp_dir_path, global_resources_config, options);
          return reachable_resources.get_resource_roots(stores, {});
        };
        auto stores_without_code = make_empty_stores();
        auto roots_without_code = get_roots(stores_without_code);
        const auto& ids = res_table->sorted_res_ids;
        auto it = std::find_if(ids.begin(), ids.end(), [&](uint32_t id) {
          return roots_without_code.count(id) == 0;
        });
        ASSERT_NE(it, ids.end());
        uint32_t id = *it;

        ClassCreator r_creator(DexType::make_type("Lcom/example/R$color;"));
        r_creator.set_super(type::java_lang_Object());
        r_creator.set_access(ACC_PUBLIC | ACC_FINAL);
        auto* r_field =
            DexField::make_field("Lcom/example/R$color;.unused:I")
                ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                                DexEncodedValue::zero_for_type(type::_int()));
        r_field->get_static_value()->value(id);
        r_creator.add_field(r_field);

        ClassCreator user_creator(DexType::make_type("Lcom/example/User;"));
        user_creator.set_super(type::java_lang_Object());
        user_creator.add_method(assembler::method_from_string(R"(
      (method (public static) "Lcom/example/User;.handle:()Ljava/lang/invoke/MethodHandle;"
        (
          (const-method-handle static-get "Lcom/example/R$color;.unused:I")
          (move-result-pseudo-object v0)
          (return-object v0)
        )
      )
    )"));

        DexStoresVector stores;
        DexStore store("classes");
        store.add_classes({r_creator.create(), user_creator.create()});
        stores.emplace_back(std::move(store));
        auto roots = get_roots(stores);
        EXPECT_EQ(roots.count(id), 1);
      });
}

// With `check_string_for_name` and `assume_id_inlined`, a resource whose name
// or id a string of code spells out, or whose id an integer of code holds, is a
// root, since code can look the resource up by it. The strings and integers
// among the bootstrap arguments of a call site count like those of other
// instructions.
TEST_F(ApkResourcesCodeRootsTest, CallSiteArgumentsAreRoots) {
  setup_resources_and_run([&](const std::string& temp_dir_path,
                              ApkResources* resources) {
    ResourceConfig global_resources_config;
    resources::ReachabilityOptions options;
    options.check_string_for_name = true;
    options.assume_id_inlined = true;
    auto res_table = resources->load_res_table();
    auto get_roots = [&](DexStoresVector& stores) {
      resources::ReachableResources reachable_resources(
          temp_dir_path, global_resources_config, options);
      return reachable_resources.get_resource_roots(stores, {});
    };
    auto stores_without_code = make_empty_stores();
    auto roots_without_code = get_roots(stores_without_code);
    // Four resources that are not roots without code: one named by its
    // name, one by its id in a string, and two by their ids as an int and as
    // a long.
    std::string name;
    uint32_t named_id{0};
    for (const auto& [resource_name, ids] : res_table->name_to_ids) {
      if (ids.size() == 1 && roots_without_code.count(ids[0]) == 0) {
        name = resource_name;
        named_id = ids[0];
        break;
      }
    }
    ASSERT_FALSE(name.empty());
    const auto& sorted_ids = res_table->sorted_res_ids;
    auto it =
        std::find_if(sorted_ids.begin(), sorted_ids.end(), [&](uint32_t id) {
          return id != named_id && roots_without_code.count(id) == 0;
        });
    ASSERT_NE(it, sorted_ids.end());
    uint32_t spelled_id = *it;
    auto it2 = std::find_if(std::next(it), sorted_ids.end(), [&](uint32_t id) {
      return id != named_id && roots_without_code.count(id) == 0;
    });
    ASSERT_NE(it2, sorted_ids.end());
    uint32_t integer_id = *it2;
    auto it3 = std::find_if(std::next(it2), sorted_ids.end(), [&](uint32_t id) {
      return id != named_id && roots_without_code.count(id) == 0;
    });
    ASSERT_NE(it3, sorted_ids.end());
    uint32_t long_id = *it3;

    ClassCreator user_creator(DexType::make_type("Lcom/example/User;"));
    user_creator.set_super(type::java_lang_Object());
    auto* use = assembler::method_from_string(R"(
      (method (public static) "Lcom/example/User;.use:()V"
        (
          (invoke-static () "Lcom/example/User;.placeholder:()V")
          (return-void)
        )
      )
    )");
    user_creator.add_method(use);
    std::vector<std::unique_ptr<DexEncodedValue>> args;
    args.emplace_back(new DexEncodedValueString(DexString::make_string(name)));
    args.emplace_back(new DexEncodedValueString(
        DexString::make_string(std::to_string(spelled_id))));
    args.emplace_back(new DexEncodedValuePrimitive(DEVT_INT, integer_id));
    args.emplace_back(new DexEncodedValuePrimitive(DEVT_LONG, long_id));
    redex::make_invoke_custom(use->get_code(), "run", "()V", std::move(args));

    DexStoresVector stores;
    DexStore store("classes");
    store.add_classes({user_creator.create()});
    stores.emplace_back(std::move(store));
    auto roots = get_roots(stores);
    EXPECT_EQ(roots.count(named_id), 1);
    EXPECT_EQ(roots.count(spelled_id), 1);
    EXPECT_EQ(roots.count(integer_id), 1);
    EXPECT_EQ(roots.count(long_id), 1);
  });
}

// A file stays raw when SplitResourceTablesPass moves its resource from type
// raw to a type such as raw.2: passes leave it out of compiled XML and still
// read its keep list.
TEST(ApkResources, RawFilesOfSplitRawTypesStayRaw) {
  setup_resources_and_run(
      [&](const std::string& extract_dir, ApkResources* resources) {
        auto raw_file = split_last_raw_resource(extract_dir);
        auto xml_files = resources->find_all_xml_files();
        EXPECT_EQ(xml_files.count(raw_file), 0) << raw_file;
        EXPECT_EQ(EXPECTED_KEEP_RESOURCES, resources->get_all_keep_resources());
      });
}

// A file stays raw when a resource of another type, such as an array item,
// names it too.
TEST(ApkResources, FilesThatRawResourcesNameStayRaw) {
  setup_resources_and_run([&](const std::string& extract_dir,
                              ApkResources* resources) {
    std::string raw_path;
    {
      auto res_table = resources->load_res_table();
      auto raw_id = res_table->name_to_ids.at("keep_resources2").at(0);
      raw_path = res_table->get_files_by_rid(raw_id).at(0);
      auto layout_id = res_table->name_to_ids.at("activity_main").at(0);
      auto layout_path = res_table->get_files_by_rid(layout_id).at(0);
      res_table->obfuscate_resource_and_serialize(
          resources->find_resources_files(), {{layout_path, raw_path}}, {}, {},
          {});
    }
    auto files = resources->load_res_table()->get_resource_files();
    EXPECT_EQ(files.raw.count(raw_path), 1) << raw_path;
    EXPECT_EQ(files.compiled.count(raw_path), 0) << raw_path;
    auto raw_file = extract_dir + "/" + raw_path;
    EXPECT_EQ(resources->find_all_xml_files().count(raw_file), 0) << raw_file;
  });
}

class ApkResourcesPassTest : public RedexTest {};

// A resource that only a tools:keep list keeps survives every pass that
// computes resource reachability, not just the first one, whether or not
// that pass deletes the files of the resources it removes.
TEST_F(ApkResourcesPassTest, KeepListsHoldAcrossPasses) {
  for (bool delete_unused_files : {false, true}) {
    setup_resources_and_run([&](const std::string& extract_dir,
                                ApkResources* resources) {
      {
        std::ofstream keep_file(extract_dir + "/res/raw/keep_resources1.xml");
        keep_file << "<resources "
                     "xmlns:tools=\"http://schemas.android.com/tools\" "
                     "tools:keep=\"@string/unused_str\" />";
      }
      Json::Value pass_config;
      pass_config["delete_unused_files"] = delete_unused_files;
      run_optimize_resources(extract_dir, pass_config);
      ASSERT_EQ(resources->load_res_table()->name_to_ids.count("unused_str"),
                1);

      run_optimize_resources(extract_dir, pass_config);
      EXPECT_EQ(resources->load_res_table()->name_to_ids.count("unused_str"), 1)
          << "delete_unused_files=" << delete_unused_files;
    });
  }
}

// A reachable raw XML file is plain text wherever its path puts it, so
// renumbering resource ids leaves it as it is.
TEST_F(ApkResourcesPassTest, OptimizeResourcesLeavesRawFilesAlone) {
  setup_resources_and_run([&](const std::string& extract_dir,
                              ApkResources* resources) {
    shorten_resource_paths(extract_dir);
    std::string raw_file;
    {
      auto res_table = resources->load_res_table();
      auto raw_id = res_table->name_to_ids.at("keep_resources2").at(0);
      raw_file = extract_dir + "/" + res_table->get_files_by_rid(raw_id).at(0);
    }
    ASSERT_EQ(raw_file.find("/res/raw/"), std::string::npos);
    auto raw_contents = read_file(raw_file);
    ASSERT_FALSE(raw_contents.empty());

    Json::Value pass_config;
    pass_config["assume_reachable_prefixes"].append("keep_resources");
    run_optimize_resources(extract_dir, pass_config);

    EXPECT_EQ(read_file(raw_file), raw_contents);
  });
}

// OptimizeResourcesPass leaves the files of the resources it removes behind
// unless delete_unused_files is set. No resource names such a file any more,
// so passes leave it alone, a raw one under res/raw/ too.
TEST_F(ApkResourcesPassTest, FindAllXmlFilesLeavesOutLeftoverFiles) {
  setup_resources_and_run([&](const std::string& extract_dir,
                              ApkResources* resources) {
    run_optimize_resources(extract_dir, Json::objectValue);
    auto leftover_file = extract_dir + "/res/raw/keep_resources1.xml";
    ASSERT_TRUE(exists(leftover_file));
    ASSERT_EQ(resources->load_res_table()->name_to_ids.count("keep_resources1"),
              0);
    auto xml_files = resources->find_all_xml_files();
    EXPECT_EQ(xml_files.count(leftover_file), 0) << leftover_file;
  });
}

// A string value can spell the path of a file that no resource names, such as
// a raw file that a removed resource left behind. Passes leave that file alone.
TEST_F(ApkResourcesPassTest, OptimizeResourcesLeavesUnnamedFilesAlone) {
  setup_resources_and_run(
      [&](const std::string& extract_dir, ApkResources* resources) {
        Json::Value pass_config;
        pass_config["assume_reachable_prefixes"].append("keep_me");
        run_optimize_resources(extract_dir, pass_config);
        const std::string leftover_path = "res/raw/keep_resources1.xml";
        auto leftover_file = extract_dir + "/" + leftover_path;
        ASSERT_TRUE(exists(leftover_file));
        {
          auto res_table = resources->load_res_table();
          ASSERT_EQ(res_table->name_to_ids.count("keep_resources1"), 0);
          std::vector<std::string> values;
          res_table->resolve_string_values_for_resource_reference(
              res_table->name_to_ids.at("keep_me_unused_str").at(0), &values);
          ASSERT_EQ(values.size(), 1);
          res_table->obfuscate_resource_and_serialize(
              resources->find_resources_files(),
              {{values.at(0), leftover_path}}, {}, {}, {});
        }
        auto leftover_contents = read_file(leftover_file);

        run_optimize_resources(extract_dir, pass_config);

        EXPECT_EQ(read_file(leftover_file), leftover_contents);
      });
}

namespace {

// In instrumented builds (`cleanup_r_class_rewriting` off), an R class
// <clinit> may call app code. Here the call comes after the store, so the
// array the field holds at the end of the <clinit> is unknown:
//
//   public final class R$styleable {
//     public static int[] ids;
//     static {
//       int[] a = {0x7f010000};
//       ids = a;
//       Hook.track();
//     }
//   }
//
// Without the array's ids, which resources the code uses is unknown, so
// `pass`, which changes resources based on the R class arrays, changes
// nothing.
void expect_unknown_r_class_array_declines(Pass* pass) {
  setup_resources_and_run([&](const std::string& temp_dir_path,
                              ApkResources* /* unused */) {
    auto* hook_cls = assembler::class_from_string(R"(
      (class (public) "Lcom/example/Hook;"
        (method (public static) "Lcom/example/Hook;.track:()V"
          (
            (return-void)
          )
        )
      )
    )");
    auto* r_cls = assembler::class_from_string(R"(
      (class (public final) "Lcom/example/R$styleable;"
        (field (public static) "Lcom/example/R$styleable;.ids:[I")
        (method (static constructor) "Lcom/example/R$styleable;.<clinit>:()V"
          (
            (const v0 1)
            (new-array v0 "[I")
            (move-result-pseudo-object v1)
            (fill-array-data v1 #4 (7f010000))
            (sput-object v1 "Lcom/example/R$styleable;.ids:[I")
            (invoke-static () "Lcom/example/Hook;.track:()V")
            (return-void)
          )
        )
      )
    )");
    auto* clinit_code = r_cls->get_clinit()->get_code();
    const auto clinit_before = assembler::to_string(clinit_code);
    const auto arsc_path = temp_dir_path + "/resources.arsc";
    const auto arsc_before = read_file(arsc_path);

    DexStoresVector stores;
    DexStore store("classes");
    store.add_classes({hook_cls, r_cls});
    stores.emplace_back(std::move(store));

    Json::Value json_conf;
    json_conf["apk_dir"] = temp_dir_path;
    json_conf["redex"]["passes"].append(pass->name());
    ConfigFiles conf(json_conf);
    conf.parse_global_config();
    conf.get_global_config()
        .get_config_by_name<ResourceConfig>("resources")
        ->cleanup_r_class_rewriting = false;
    auto out_dir = redex::make_tmp_dir("ApkResourcesTestOut%%%%%%%%");
    boost::filesystem::create_directories(
        boost::filesystem::path(out_dir.path) / "meta");
    conf.set_outdir(out_dir.path);

    PassManager manager({pass}, conf);
    manager.run_passes(stores, conf);

    const auto& pass_info = manager.get_pass_info();
    ASSERT_EQ(pass_info.size(), 1);
    EXPECT_EQ(pass_info.front().metrics.at("skipped_for_unknown_r_class_array"),
              1);
    EXPECT_EQ(assembler::to_string(clinit_code), clinit_before);
    EXPECT_EQ(read_file(arsc_path), arsc_before);
  });
}

} // namespace

TEST_F(ApkResourcesCodeRootsTest, UnknownRClassArrayDeclinesOptimizeResources) {
  OptimizeResourcesPass pass;
  expect_unknown_r_class_array_declines(&pass);
}

TEST_F(ApkResourcesCodeRootsTest, UnknownRClassArrayDeclinesDedupResources) {
  DedupResourcesPass pass;
  expect_unknown_r_class_array_declines(&pass);
}

TEST_F(ApkResourcesCodeRootsTest,
       UnknownRClassArrayDeclinesSplitResourceTables) {
  SplitResourceTablesPass pass;
  expect_unknown_r_class_array_declines(&pass);
}

TEST_F(ApkResourcesCodeRootsTest,
       UnknownRClassArrayDeclinesResourceValueMerging) {
  ResourceValueMergingPass pass;
  expect_unknown_r_class_array_declines(&pass);
}

namespace {

struct OptimizeResourcesOutcome {
  // The names of the resources left in the table.
  std::set<std::string> names;
  int64_t skipped_for_unknown_r_class_array{0};
  // Whether resources.arsc is byte for byte what it was before the pass.
  bool arsc_unchanged{false};
};

// Runs `pass` on a copy of the sample resources, with the given classes as the
// app's code and `customized_r_classes` configured as customized R classes.
OptimizeResourcesOutcome run_pass_on_sample_resources(
    Pass* pass,
    const Scope& classes,
    const std::vector<std::string>& customized_r_classes = {}) {
  OptimizeResourcesOutcome outcome;
  setup_resources_and_run([&](const std::string& temp_dir_path,
                              ApkResources* /* unused */) {
    DexStoresVector stores;
    DexStore store("classes");
    store.add_classes(classes);
    stores.emplace_back(std::move(store));

    auto arsc_path = temp_dir_path + "/resources.arsc";
    auto arsc_before = read_file(arsc_path);
    Json::Value json;
    json["apk_dir"] = temp_dir_path;
    json["redex"]["passes"].append(pass->name());
    for (const auto& name : customized_r_classes) {
      json["resources"]["customized_r_classes"].append(name);
    }
    ConfigFiles config(json);
    config.parse_global_config();
    auto out_dir = redex::make_tmp_dir("ResourcePassOut%%%%%%%%");
    create_directories(boost::filesystem::path(out_dir.path) / "meta");
    config.set_outdir(out_dir.path);
    PassManager manager({pass}, config);
    manager.run_passes(stores, config);

    const auto& metrics = manager.get_pass_info().at(0).metrics;
    auto it = metrics.find(resources::METRIC_SKIPPED_FOR_UNKNOWN_R_CLASS_ARRAY);
    if (it != metrics.end()) {
      outcome.skipped_for_unknown_r_class_array = it->second;
    }
    outcome.arsc_unchanged = read_file(arsc_path) == arsc_before;
    ApkResources after(temp_dir_path);
    auto res_table = after.load_res_table();
    for (const auto& [name, _] : res_table->name_to_ids) {
      outcome.names.insert(name);
    }
  });
  return outcome;
}

OptimizeResourcesOutcome run_optimize_resources(
    const Scope& classes,
    const std::vector<std::string>& customized_r_classes = {}) {
  OptimizeResourcesPass pass;
  return run_pass_on_sample_resources(&pass, classes, customized_r_classes);
}

// A class parsed from `def` after replacing each "@ID@" with `id` in hex.
DexClass* class_with_id(std::string def, uint32_t id) {
  std::ostringstream hex;
  hex << std::hex << id;
  for (auto pos = def.find("@ID@"); pos != std::string::npos;
       pos = def.find("@ID@")) {
    def.replace(pos, 4, hex.str());
  }
  return assembler::class_from_string(def);
}

// Reads the first element of R$id.ids, the only reference to its resource.
DexClass* make_user_class() {
  return assembler::class_from_string(R"(
    (class (public) "Lcom/fb/bundles/User;"
      (method (public static) "Lcom/fb/bundles/User;.first:()I"
        (
          (sget-object "Lcom/fb/bundles/R$id;.ids:[I")
          (move-result-pseudo-object v0)
          (const v1 0)
          (aget v0 v1)
          (move-result-pseudo v2)
          (return v2)
        )
      )
    )
  )");
}

constexpr const char* R_COLOR_COPYING_ID_X = R"(
  (class (public final) "Lcom/fb/bundles/R$color;"
    (field (public static) "Lcom/fb/bundles/R$color;.y:I")
    (method (static constructor) "Lcom/fb/bundles/R$color;.<clinit>:()V"
      (
        (sget "Lcom/fb/bundles/R$id;.x:I")
        (move-result-pseudo v0)
        (sput v0 "Lcom/fb/bundles/R$color;.y:I")
        (return-void)
      )
    )
  )
)";

constexpr const char* R_ATTR = R"(
  (class (public final) "Lcom/fb/bundles/R$attr;"
    (field (public static) "Lcom/fb/bundles/R$attr;.z:I")
  )
)";

// R.id and R.color copy each other's int field, and R.id.ids is {id}.
Scope make_r_class_cycle_without_root(uint32_t id) {
  auto* r_id = class_with_id(R"(
    (class (public final) "Lcom/fb/bundles/R$id;"
      (field (public static) "Lcom/fb/bundles/R$id;.x:I")
      (field (public static final) "Lcom/fb/bundles/R$id;.ids:[I")
      (method (static constructor) "Lcom/fb/bundles/R$id;.<clinit>:()V"
        (
          (sget "Lcom/fb/bundles/R$color;.y:I")
          (move-result-pseudo v0)
          (sput v0 "Lcom/fb/bundles/R$id;.x:I")
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (@ID@))
          (sput-object v2 "Lcom/fb/bundles/R$id;.ids:[I")
          (return-void)
        )
      )
    )
  )",
                             id);
  return {r_id, assembler::class_from_string(R_COLOR_COPYING_ID_X)};
}
} // namespace

class OptimizeResourcesRClassArraysTest : public RedexTest {
 public:
  // A resource that OptimizeResourcesPass deletes when no code references it.
  std::pair<uint32_t, std::string> find_unreferenced_resource() {
    std::map<uint32_t, std::string> id_to_name;
    setup_resources_and_run(
        [&](const std::string& /* unused */, ApkResources* resources) {
          id_to_name = resources->load_res_table()->id_to_name;
        });
    auto kept = run_optimize_resources({}).names;
    for (const auto& [id, name] : id_to_name) {
      if (kept.count(name) == 0) {
        return {id, name};
      }
    }
    always_assert_log(false, "Every resource is kept without code");
    return {};
  }
};

// Synthetic example:
//   class R { static class id { static int[] ids = {ID}; } }
//   class User { static int first() { return R.id.ids[0]; } }
// The array is the only reference to the resource, which keeps it.
TEST_F(OptimizeResourcesRClassArraysTest, ResourceInRClassArrayIsKept) {
  auto [id, name] = find_unreferenced_resource();
  auto* r_id = class_with_id(R"(
    (class (public final) "Lcom/fb/bundles/R$id;"
      (field (public static final) "Lcom/fb/bundles/R$id;.ids:[I")
      (method (static constructor) "Lcom/fb/bundles/R$id;.<clinit>:()V"
        (
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (@ID@))
          (sput-object v2 "Lcom/fb/bundles/R$id;.ids:[I")
          (return-void)
        )
      )
    )
  )",
                             id);

  auto outcome = run_optimize_resources({r_id, make_user_class()});

  EXPECT_EQ(outcome.names.count(name), 1) << name;
  EXPECT_EQ(outcome.skipped_for_unknown_r_class_array, 0);
}

// Synthetic example of customized R classes, which the app writes:
//   class R {
//     static class id { static int x = R.color.y; static int[] ids = {ID}; }
//     static class color { static int y = R.id.x; }
//   }
// Both R classes depend on each other and on nothing else, so the arrays of
// neither can be read in initialization order. The pass must not delete the
// resource that only the array references.
TEST_F(OptimizeResourcesRClassArraysTest,
       CustomizedRClassCycleWithoutRootLeavesResourcesAlone) {
  auto [id, name] = find_unreferenced_resource();
  auto classes = make_r_class_cycle_without_root(id);
  classes.push_back(make_user_class());

  auto outcome = run_optimize_resources(
      classes, {"Lcom/fb/bundles/R$id;", "Lcom/fb/bundles/R$color;"});

  EXPECT_EQ(outcome.names.count(name), 1) << name;
  EXPECT_EQ(outcome.skipped_for_unknown_r_class_array, 1);
  EXPECT_TRUE(outcome.arsc_unchanged);
}

// Synthetic example:
//   class R {
//     static class attr { static int z; }
//     static class id {
//       static int x = R.attr.z + R.color.y;
//       static int[] ids = {ID};
//     }
//     static class color { static int y = R.id.x; }
//   }
// The cycle is reachable from R.attr. aapt2 and Buck never generate R classes
// that read each other, so the pass aborts.
TEST_F(OptimizeResourcesRClassArraysTest, GeneratedRClassInitCycleAborts) {
  auto id = find_unreferenced_resource().first;
  auto* r_id = class_with_id(R"(
    (class (public final) "Lcom/fb/bundles/R$id;"
      (field (public static) "Lcom/fb/bundles/R$id;.x:I")
      (field (public static final) "Lcom/fb/bundles/R$id;.ids:[I")
      (method (static constructor) "Lcom/fb/bundles/R$id;.<clinit>:()V"
        (
          (sget "Lcom/fb/bundles/R$attr;.z:I")
          (move-result-pseudo v0)
          (sget "Lcom/fb/bundles/R$color;.y:I")
          (move-result-pseudo v3)
          (add-int v0 v0 v3)
          (sput v0 "Lcom/fb/bundles/R$id;.x:I")
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (@ID@))
          (sput-object v2 "Lcom/fb/bundles/R$id;.ids:[I")
          (return-void)
        )
      )
    )
  )",
                             id);
  auto* r_color = assembler::class_from_string(R_COLOR_COPYING_ID_X);
  auto* r_attr = assembler::class_from_string(R_ATTR);

  EXPECT_THROW(
      run_optimize_resources({r_attr, r_id, r_color, make_user_class()}),
      RedexException);
}

// Synthetic example:
//   class R {
//     static class id { static int[] ids; }
//     static class styleable { static { id.ids = new int[] {ID}; } }
//   }
// R.id has no <clinit>: the initializer of another R class stores the array.
TEST_F(OptimizeResourcesRClassArraysTest,
       ArrayStoredOutsideItsClinitLeavesResourcesAlone) {
  auto [id, name] = find_unreferenced_resource();
  auto* r_id = assembler::class_from_string(R"(
    (class (public final) "Lcom/fb/bundles/R$id;"
      (field (public static) "Lcom/fb/bundles/R$id;.ids:[I")
    )
  )");
  auto* r_styleable = class_with_id(R"(
    (class (public final) "Lcom/fb/bundles/R$styleable;"
      (method (static constructor) "Lcom/fb/bundles/R$styleable;.<clinit>:()V"
        (
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (@ID@))
          (sput-object v2 "Lcom/fb/bundles/R$id;.ids:[I")
          (return-void)
        )
      )
    )
  )",
                                    id);

  auto outcome = run_optimize_resources({r_id, r_styleable, make_user_class()});

  EXPECT_EQ(outcome.names.count(name), 1) << name;
  EXPECT_EQ(outcome.skipped_for_unknown_r_class_array, 1);
}

// Synthetic example of code that stores R.id.ids through a setter method handle
// that the <clinit> of R.id creates:
//   class R { static class id { static int[] ids = {0};
//     static { Holder.setter = <static-put handle of R.id.ids>; } } }
//   class Setter {
//     static void set() { Holder.setter.invokeExact(new int[] {ID}); }
//   }
// The array R.id.ids holds after set() runs is not in the <clinit>.
TEST_F(OptimizeResourcesRClassArraysTest,
       ArrayStoredThroughMethodHandleLeavesResourcesAlone) {
  auto [id, name] = find_unreferenced_resource();
  auto* holder = assembler::class_from_string(R"(
    (class (public) "Lcom/fb/bundles/Holder;"
      (field (public static) "Lcom/fb/bundles/Holder;.setter:Ljava/lang/invoke/MethodHandle;")
    )
  )");
  auto* r_id = assembler::class_from_string(R"(
    (class (public final) "Lcom/fb/bundles/R$id;"
      (field (public static) "Lcom/fb/bundles/R$id;.ids:[I")
      (method (static constructor) "Lcom/fb/bundles/R$id;.<clinit>:()V"
        (
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (0))
          (sput-object v2 "Lcom/fb/bundles/R$id;.ids:[I")
          (const-method-handle static-put "Lcom/fb/bundles/R$id;.ids:[I")
          (move-result-pseudo-object v0)
          (sput-object v0 "Lcom/fb/bundles/Holder;.setter:Ljava/lang/invoke/MethodHandle;")
          (return-void)
        )
      )
    )
  )");
  auto* setter = class_with_id(R"(
    (class (public) "Lcom/fb/bundles/Setter;"
      (method (public static) "Lcom/fb/bundles/Setter;.set:()V"
        (
          (sget-object "Lcom/fb/bundles/Holder;.setter:Ljava/lang/invoke/MethodHandle;")
          (move-result-pseudo-object v0)
          (const v1 1)
          (new-array v1 "[I")
          (move-result-pseudo-object v2)
          (fill-array-data v2 #4 (@ID@))
          (invoke-polymorphic (v0 v2) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "([I)V")
          (return-void)
        )
      )
    )
  )",
                               id);

  auto outcome =
      run_optimize_resources({holder, r_id, setter, make_user_class()});

  EXPECT_EQ(outcome.names.count(name), 1) << name;
  EXPECT_EQ(outcome.skipped_for_unknown_r_class_array, 1);
}
