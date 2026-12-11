/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

/*
 * Resource Value Inlining pass: optimization pass, which analyzes code
 * and resource information to represent application logic in an equivalent but
 * with a more efficient execution. Uses static analysis techniques to
 * understand data flow into the Android SDK methods, and analyzes UI data
 * structures to find the resource values that are constant.
 * Relies on L05: a replaced or removed call no longer throws
 * NullPointerException on a null Resources receiver.
 */

#pragma once

#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "IRInstruction.h"
#include "Pass.h"
#include "RedexResources.h"

/* Struct to hold all the information about resource values that can be possibly
 * inlined
 */
struct InlinableOptimization {
  IRInstruction* insn;
  std::variant<resources::InlinableValue, std::string> inlinable;
};

using MethodTransformsMap =
    InsertOnlyConcurrentMap<DexMethod*, std::vector<InlinableOptimization>>;

class ResourcesInliningPass : public Pass {
 public:
  ResourcesInliningPass() : Pass("ResourcesInliningPass") {}

  std::string get_config_doc() override {
    return "Replaces calls to `Resources.getBoolean`, `getColor`, "
           "`getInteger` and `getString` on a known constant ID with the "
           "value, for resources selected by `resource_type_names` or "
           "`resource_entry_names` that have a simple value defined only in "
           "the default configuration. Calls to `getResourceName` and "
           "`getResourceEntryName` on a known ID become the name the "
           "resource has when this pass runs, regardless of those options.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
        {RenameClass, Preserves},
    };
  }

  void bind_config() override {
    bind("resource_type_names", {}, m_resource_type_names,
         "Resource types, by exact name (for example `bool`, `color`, "
         "`integer`), whose constant lookups may be replaced by their "
         "values. Empty, together with an empty `resource_entry_names`, "
         "means no values are inlined.");
    bind("resource_entry_names", {}, m_resource_entry_names,
         "Individual resources, written as `type/name` (for example "
         "`string/app_title`), whose values may be inlined in addition to "
         "the types in `resource_type_names`; does not affect inlining of "
         "resource names.");
  }

  // Runs the pass on the given Scope
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  static UnorderedMap<uint32_t, resources::InlinableValue>
  filter_inlinable_resources(
      ResourceTableFile* res_table,
      const UnorderedMap<uint32_t, resources::InlinableValue>&
          inlinable_resources,
      const UnorderedSet<std::string>& resource_type_names,
      const UnorderedSet<std::string>& resource_entry_names);

  /* This method collects, in optimizable methods, the candidate invoke-virtual
   * instructions whose resource id argument constant propagation knows, of
   * these supported API calls:
   * - android.content.res.Resources.getBoolean(int), getColor(int),
   *   getInteger(int) and getString(int), when the id is one of the given
   *   inlinable resources; the rewrite later also requires the value's type
   *   to fit the call;
   * - android.content.res.Resources.getResourceEntryName(int), when
   *   `id_to_name` knows the id, and getResourceName(int), which also needs
   *   `package_name` and an entry of `type_names` for the id's type id
   *   ("package:type/entry").
   */
  static MethodTransformsMap find_transformations(
      const Scope&,
      const UnorderedMap<uint32_t, resources::InlinableValue>&,
      const std::map<uint32_t, std::string>& id_to_name,
      const std::vector<std::string>& type_names,
      const std::optional<std::string>& package_name);

  static void inline_resource_values_dex(
      DexMethod* method,
      const std::vector<InlinableOptimization>& insn_inlinable,
      PassManager& mgr);

  UnorderedSet<std::string> m_resource_type_names;
  UnorderedSet<std::string> m_resource_entry_names;
};
