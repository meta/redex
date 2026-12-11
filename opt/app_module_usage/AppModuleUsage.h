/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <map>
#include <set>
#include <string>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "Pass.h"
#include "ReflectionAnalysis.h"

namespace app_module_usage {
using StoresReferenced =
    UnorderedMap<DexStore*, bool /* used_only_reflectively */>;
using MethodStoresReferenced =
    InsertOnlyConcurrentMap<DexMethod*, StoresReferenced>;

using Violations = std::map<std::string /* entrypoint */,
                            std::set<std::string /* module name */>>;
} // namespace app_module_usage

class AppModuleUsagePass : public Pass {
 public:
  AppModuleUsagePass() : Pass("AppModuleUsagePass") {}

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  std::string get_config_doc() override {
    return trim(R"(
`AppModuleUsagePass` generates a report of violations of unannotated app
module references. The `@UsesAppModule` annotation should be present and
contain the name of the module at the entrypoint of an app module, or there
is a violation. By default the pass crashes on an occurence of a violation.

When configured to continue with `crash_with_violations` set to false a
report of all violations is output at
"redex-app-module-annotation-violations.csv". Each line of the violation
report is the full descriptor of the unannotated entrypoint to a module,
followed by the name of the module.

By enabling `output_module_use` the pass also generates
"redex-app-module-usage.csv" mapping methods to all the app modules used by
each method, and "redex-app-module-count.csv" mapping app modules to the
number of places it's referenced.
    )");
  }

  void bind_config() override {
    bind("uses_app_module_annotation_descriptor",
         DexType::get_type("Lcom/facebook/redex/annotations/UsesAppModule;"),
         m_uses_app_module_annotation,
         "Type descriptor of the annotation whose `value` is an array of "
         "allowed module names. Put it on the referencing method or field, "
         "its class, or an enclosing class. If Redex cannot resolve the "
         "annotation type, it warns and skips the check.");
    bind("preexisting_violations_filepath", "",
         m_preexisting_violations_filepath,
         "Path to a baseline file in the same format as the violations "
         "report (per line, a field or method descriptor followed by "
         "comma-separated module names); the listed entrypoint-module "
         "pairs are not counted as violations, so existing violations can "
         "be accepted while new ones are still reported. Module names that "
         "no longer exist are ignored, and a file that cannot be opened "
         "only prints a warning.");
    bind("output_module_use", true, m_output_module_use,
         "Writes `redex-app-module-usage.txt` to list each method's "
         "detected uses of other non-root modules, marking reflection-only "
         "uses. `redex-app-module-count.csv` counts methods with direct or "
         "reflection-only use of each referenced module. The violations "
         "report is independent.");
    bind("crash_with_violations", false, m_crash_with_violations,
         "When true, fails the build after writing the report if it finds "
         "a violation not excused by the "
         "`uses_app_module_annotation_descriptor` annotation or by "
         "`preexisting_violations_filepath`. When false, violations are "
         "reported without failing the build.");
  }

  // Entrypoint for the AppModuleUsagePass pass
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  // Returns the names of the modules annotated as used by the given entrypoint
  template <typename T>
  static UnorderedSet<std::string_view> get_modules_used(
      T* entrypoint, const DexType* annotation_type);

 private:
  void load_preexisting_violations(DexStoresVector&);

  app_module_usage::MethodStoresReferenced analyze_method_xstore_references(
      const Scope& scope);

  InsertOnlyConcurrentMap<DexField*, DexStore*> analyze_field_xstore_references(
      const Scope& scope);

  // Returns number of violations.
  unsigned gather_violations(
      const app_module_usage::MethodStoresReferenced& method_store_refs,
      const InsertOnlyConcurrentMap<DexField*, DexStore*>& field_store_refs,
      app_module_usage::Violations& violations) const;

  // returns true if the given entrypoint name is allowed to use the given store
  bool access_excused_due_to_preexisting(const std::string& entrypoint_name,
                                         DexStore* store_used) const;
  bool access_granted_by_annotation(DexMethod* method, DexStore* target) const;
  bool access_granted_by_annotation(DexField* field, DexStore* target) const;
  bool access_granted_by_annotation(DexClass* cls, DexStore* target) const;

  // Map of violations from entrypoint names to the names of stores used
  // by the entrypoint
  UnorderedMap<std::string, UnorderedSet<DexStore*>> m_preexisting_violations;

  // To quickly look up wich DexStore ("module") a DexType is from
  InsertOnlyConcurrentMap<const DexType*, DexStore*> m_type_store_map;

  bool m_output_module_use;
  bool m_crash_with_violations;
  const DexType* m_uses_app_module_annotation;
  std::string m_preexisting_violations_filepath;
};
