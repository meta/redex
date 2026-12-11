/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

struct SingleImplConfig {
  std::vector<std::string> allowlist;
  std::vector<std::string> package_allowlist;
  std::vector<std::string> blocklist;
  std::vector<std::string> package_blocklist;
  std::vector<std::string> anno_blocklist;
  bool intf_anno;
  bool meth_anno;
  bool field_anno;
  bool rename_on_collision;
  bool filter_proguard_special_interfaces;
};

// Relies on L08: merges an interface, even one kept only with allowshrinking,
// into its only implementation and retypes its uses.
class SingleImplPass : public Pass {
 public:
  SingleImplPass() : Pass("SingleImplPass") {}

  std::string get_config_doc() override {
    return "Removes interfaces that exactly one class declares it implements "
           "(directly or through a subinterface), rewriting field and method "
           "signatures and code to use that class and turning calls to the "
           "interface's methods into `invoke-virtual`; it repeats for up to "
           "eight rounds. Interfaces protected by keep rules, or used in "
           "ways the pass cannot rewrite such as native method signatures or "
           "method handles, are left alone. Use keep rules for interfaces "
           "your app looks up by reflection.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  void bind_config() override {
    bind("allowlist", {}, m_pass_config.allowlist,
         "When non-empty, only interfaces whose original type descriptor "
         "starts with one of these prefixes (for example `Lcom/example/` "
         "or `Lcom/example/Api;`) may be removed. Matching is the same as "
         "for `package_allowlist`, and when both lists are set an "
         "interface must match both.");
    bind("package_allowlist", {}, m_pass_config.package_allowlist,
         "When non-empty, only interfaces whose original type descriptor "
         "starts with one of these prefixes (for example `Lcom/example/`) "
         "may be removed. It matches exactly like `allowlist`, and when "
         "both lists are set an interface must match both.");
    bind("blocklist", {}, m_pass_config.blocklist,
         "Interfaces whose original type descriptor starts with any of "
         "these prefixes (for example `Lcom/example/Api;` or "
         "`Lcom/google/gson/`) are never removed. It matches exactly like "
         "`package_blocklist`; matching either list keeps the interface.");
    bind("package_blocklist", {}, m_pass_config.package_blocklist,
         "Interfaces whose original type descriptor starts with any of "
         "these prefixes (for example `Lcom/google/gson/`) are never "
         "removed. It matches exactly like `blocklist`; matching either "
         "list keeps the interface.");
    bind("anno_blocklist", {}, m_pass_config.anno_blocklist,
         "Interfaces annotated with any of these annotation types, given "
         "as full type descriptors such as `Lcom/example/Keep;`, are never "
         "removed. Only annotations still present on the interface when "
         "the pass runs are seen.");
    bind("type_annotations", true, m_pass_config.intf_anno,
         "Rewrites `EnclosingClass` annotations that name a removed "
         "interface to name its implementation. If the implementation is "
         "itself nested inside that interface, its nesting annotations are "
         "adjusted to take the interface's place so it does not enclose "
         "itself.");
    bind("method_annotations", true, m_pass_config.meth_anno,
         "Rewrites `EnclosingMethod` annotations that point at a method of "
         "a removed interface (such as a default method declaring a local "
         "or anonymous class) so they point at the method that replaces "
         "it.");
    bind("field_annotations", true, m_pass_config.field_anno);
    bind("rename_on_collision", false, m_pass_config.rename_on_collision,
         "If substituting the implementation would make a method signature "
         "collide with an existing method, rename every non-constructor "
         "method whose signature mentions the interface, and their "
         "references, then check again instead of keeping the interface. "
         "The interface is still kept if any of those methods cannot be "
         "renamed or a collision remains; field collisions are never "
         "resolved this way.");
    bind("filter_proguard_special_interfaces",
         false,
         m_pass_config.filter_proguard_special_interfaces,
         "Also keeps interfaces that the ProGuard mapping file lists as "
         "the declared type of a field whose original name ends in `$` and "
         "exactly eight hex digits, a heuristic guard against verify "
         "errors after ProGuard merged interfaces. Without a mapping file "
         "it has no effect.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  // count of removed interfaces
  size_t removed_count{0};

  // count of invoke-interface changed to invoke-virtual
  static size_t s_invoke_intf_count;

 private:
  SingleImplConfig m_pass_config;
};
