/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <set>
#include <string>
#include <vector>

#include <json/value.h>

#include "DexClass.h"

/*
 * The library jars of a Redex run, as redex-all collects and loads them, for
 * tools that must see the same classes redex-all sees.
 */
namespace library_jars {

/*
 * Return the sorted set of jar path strings. The ProGuard parser has already
 * split `proguard_library_jars`. Each `jar_paths` entry comes from `-j` or
 * `--jarpath` and can contain several paths separated by `:` (`;` on Windows).
 */
std::set<std::string> collect(
    const std::vector<std::string>& proguard_library_jars,
    const std::vector<std::string>& jar_paths);

/*
 * Loads `jars` as redex-all does. Call it after loading the app's dexes and
 * reading the duplicate-class allowlist
 * (`dup_classes::read_dup_class_allowlist`). Each jar loads in the order of
 * `jars`; when two jars define a class, the first definition stays. If
 * `external_classes` is non-null, the new external classes are appended to it;
 * a null pointer still loads them. A jar never replaces an app class. If the
 * duplicate is known, skip the jar definition. For other app/jar conflicts,
 * `config`'s `jar_loader` policy decides whether loading may continue. Returns
 * each jar's absolute path, in that order. Opening a jar that cannot be read
 * throws; invalid class data or a disallowed duplicate fails an assertion.
 */
std::vector<std::string> load(const std::set<std::string>& jars,
                              const Json::Value& config,
                              Scope* external_classes);

} // namespace library_jars
