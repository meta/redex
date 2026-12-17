/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "LibraryJars.h"

#include <sstream>

#include <boost/filesystem.hpp>

#include "GlobalConfig.h"
#include "JarLoader.h"
#include "JsonWrapper.h"
#include "Macros.h"
#include "Trace.h"

namespace library_jars {

std::set<std::string> collect(
    const std::vector<std::string>& proguard_library_jars,
    const std::vector<std::string>& jar_paths) {
  std::set<std::string> jars{proguard_library_jars.begin(),
                             proguard_library_jars.end()};
  constexpr char kDelim =
#if IS_WINDOWS
      ';';
#else
      ':';
#endif
  for (const auto& jar_path : jar_paths) {
    std::istringstream in_stream(jar_path);
    std::string val;
    while (std::getline(in_stream, val, kDelim)) {
      jars.emplace(val);
    }
  }
  return jars;
}

std::vector<std::string> load(const std::set<std::string>& jars,
                              const Json::Value& config,
                              Scope* external_classes) {
  // GlobalConfig is not bound yet when redex-all loads the jars.
  JarLoaderConfig jar_conf{};
  if (config.isMember("jar_loader")) {
    jar_conf.parse_config(
        JsonWrapper(config.get("jar_loader", Json::nullValue)));
  }
  jar_loader::duplicate_allowed_hook_t allowed_fn =
      jar_loader::default_duplicate_allow_fn;
  if (!jar_conf.legacy_mode) {
    allowed_fn = [&](const DexClass* c, const std::string& /* jar_name */) {
      auto sv = c->get_name()->str();
      for (const auto& prefix : jar_conf.allowed_prefixes) {
        if (sv.substr(0, prefix.size()) == prefix) {
          return true;
        }
      }
      return false;
    };
  }
  std::vector<std::string> loaded;
  for (const auto& library_jar : jars) {
    TRACE(MAIN, 1, "LIBRARY JAR: %s", library_jar.c_str());
    load_jar_file(DexLocation::make_location("", library_jar), external_classes,
                  /*attr_hook=*/nullptr, allowed_fn);
    loaded.push_back(boost::filesystem::absolute(library_jar).string());
  }
  return loaded;
}

} // namespace library_jars
