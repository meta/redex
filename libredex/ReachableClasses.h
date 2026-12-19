/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "JsonWrapper.h"

struct ReachableClassesConfig {
  std::string apk_dir;
  std::vector<std::string> reflected_package_names;
  UnorderedSet<std::string> prune_unexported_components;
  bool compute_xml_reachability = true;
  bool analyze_native_lib_reachability = true;
  std::vector<std::string> keep_methods;
  std::vector<std::string> json_serde_supercls;
  std::vector<std::string> fbjni_json_files;

  ReachableClassesConfig() {}

  explicit ReachableClassesConfig(const JsonWrapper& config) {
    config.get("apk_dir", "", apk_dir);
    config.get("keep_packages", {}, reflected_package_names);

    config.get("compute_xml_reachability", true, compute_xml_reachability);
    config.get("prune_unexported_components", {}, prune_unexported_components);
    config.get("analyze_native_lib_reachability", true,
               analyze_native_lib_reachability);

    config.get("keep_methods", {}, keep_methods);
    config.get("json_serde_supercls", {}, json_serde_supercls);
    config.get("fbjni_json_files", {}, fbjni_json_files);
  }
};

void init_reachable_classes(const Scope& scope,
                            const ReachableClassesConfig& config);

void recompute_reachable_from_xml_layouts(const Scope& scope,
                                          const std::string& apk_dir);

// `can_delete` and `root` read the keep state, which method handles do not
// set: a decision on input that holds handles (dex 038/039) asks
// `method::MethodHandlePins`.
template <class DexMember>
inline bool can_delete(DexMember* member) {
  return !member->is_external() && member->rstate.can_delete();
}

template <class DexMember>
inline bool root(DexMember* member) {
  return !can_delete(member);
}

template <class DexMember>
inline bool can_rename(DexMember* member) {
  return !member->is_external() && member->rstate.can_rename();
}

/**
 * Whether keep rules let an optimization change `member` in any way beyond
 * deleting or renaming it: change a field's type or a method's signature,
 * move it to another class, or change its modifiers (such as making it
 * `final` or `private`). They do when they let Redex both delete and rename
 * it. A pass that only deletes a member asks `can_delete`; one that only
 * renames it asks `can_rename`. Making a member public needs no check: L13
 * allows it. Whether the member's references allow the change is up to the
 * caller.
 *
 * L08 and L16 say what keep rules protect: except as L06 allows, a member
 * kept without `allowshrinking`, even one kept with `allowobfuscation`, keeps
 * its type (for a method, its parameter and return types) and, for a field,
 * `final`, for as long as it exists, so no pass may replace or merge away a
 * class named in that type in a way that changes it. Reflection may find such
 * a member without its name, for example among `getDeclaredFields()`, and
 * depend on its type or modifiers. A rule without `allowshrinking` that keeps
 * only members protects them while their class exists; it does not keep the
 * class itself from removal, and L06 says when merging may merge such a
 * class.
 *
 * This is false for a member kept only by `-keepnames`, which L08 and L16
 * would let Redex change, since it allows shrinking: Redex is stricter there
 * than those liberties, as `method::can_change_signature` already is.
 */
template <class DexMember>
inline bool keep_allows_changes(const DexMember* member) {
  return can_delete(member) && can_rename(member);
}

template <class DexMember>
inline bool can_rename_if_also_renaming_xml(DexMember* member) {
  return member->rstate.can_rename_if_also_renaming_xml();
}

template <class DexMember>
inline bool has_keep(DexMember* member) {
  return member->rstate.has_keep();
}

inline bool is_serde(const DexClass* member) {
  return member->rstate.is_serde();
}

inline bool marked_by_string(const DexClass* member) {
  return member->rstate.is_referenced_by_string();
}

inline bool assumenosideeffects(const DexMethod* member) {
  return member->rstate.assumenosideeffects();
}
