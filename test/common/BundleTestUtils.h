/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <fstream>
#include <string>
#include <vector>

#include <boost/filesystem.hpp>
#include <gtest/gtest.h>

#include "RedexResources.h"
#include "RedexTestUtils.h"
#include "protores/Resources.pb.h"

namespace redex {

// Makes a temporary app bundle directory whose base module's manifest root
// element is <manifest> with `attributes`.
inline TempDir make_bundle_with_manifest_attributes(
    const std::vector<aapt::pb::XmlAttribute>& attributes) {
  auto tmp_dir = make_tmp_dir("BundleTest%%%%%%%%");
  // Marks the directory as a bundle for create_resource_reader.
  std::ofstream(tmp_dir.path + "/BundleConfig.pb").close();
  auto manifest_dir = boost::filesystem::path(tmp_dir.path) / "base/manifest";
  boost::filesystem::create_directories(manifest_dir);
  aapt::pb::XmlNode node;
  node.mutable_element()->set_name("manifest");
  for (const auto& attribute : attributes) {
    *node.mutable_element()->add_attribute() = attribute;
  }
  std::ofstream out((manifest_dir / "AndroidManifest.xml").string(),
                    std::ios::binary);
  EXPECT_TRUE(node.SerializeToOstream(&out));
  return tmp_dir;
}

// An android:versionName attribute in `namespace_uri` whose raw text is
// `value`, with no compiled item.
inline aapt::pb::XmlAttribute version_name_attribute(
    const std::string& namespace_uri, const std::string& value) {
  aapt::pb::XmlAttribute attribute;
  attribute.set_namespace_uri(namespace_uri);
  attribute.set_name("versionName");
  attribute.set_value(value);
  return attribute;
}

} // namespace redex
