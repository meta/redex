/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "GlobalConfig.h"
#include "Pass.h"
#include "RedexResources.h"
#include "Trace.h"

namespace opt_res {

// Allows for declaring custom logic to mark certain resource IDs as reachable.
// Implement a subclass (which will be registered in super class constructor) to
// get a callback during OptimizeResourcesPass's configure / run pass.
//
// This is meant to work like the PassRegistry, where static initialization of a
// plugin subclass will insert itself into a registery (to be consumed by
// OptimizeResourcesPass).
class ReachableResourcesPlugin {
 public:
  explicit ReachableResourcesPlugin(std::string name);
  virtual void configure(ConfigFiles& /* conf */) {}
  // Given the directory holding the unpacked input zip, and a list of resource
  // names to their corresponding ids, return a list of resource IDs that should
  // be considered reachable.
  virtual UnorderedSet<uint32_t> get_reachable_resources(
      const std::string& /*unpack_dir*/,
      const std::map<std::string, std::vector<uint32_t>>& /*name_to_ids*/)
      const {
    return {};
  }
  virtual ~ReachableResourcesPlugin() {}
  const std::string& get_name() const { return m_name; }

 private:
  const std::string m_name;
};

struct ReachableResourcesPluginRegistry {
  static ReachableResourcesPluginRegistry& get();
  void register_plugin(ReachableResourcesPlugin* plugin);
  void configure_plugins(ConfigFiles& conf);
  std::vector<ReachableResourcesPlugin*> get_plugins() const;

 private:
  /**
   * Singleton.  Private/deleted constructors.
   */
  ReachableResourcesPluginRegistry() {}
  ReachableResourcesPluginRegistry(const ReachableResourcesPluginRegistry&) =
      delete;
  ReachableResourcesPluginRegistry& operator=(
      const ReachableResourcesPluginRegistry&) = delete;

  std::vector<ReachableResourcesPlugin*> m_registered_plugins;
};
} // namespace opt_res

/**
 * Finds resource entries that are unlikely to be accessed by the application
 * and removes them. This is meant to reduce the file size of resources.arsc
 * entries, delete any associated files with dead resource table entries, and
 * increase the likelihood of uncovering more dead bytecode (i.e. allow classes
 * referenced by .xml layouts that are dead to actually be removed - see
 * LayoutReachabilityPass for that).
 *
 * CONFIGURING:
 * Resource names that are accessed dynamically (i.e. though
 * android.content.res.Resources) should be specified as kept in the pass
 * configuration. For more involved logic that needs to happen to keep certain
 * resources, implement a ReachableResourcesPlugin subclass.
 *
 * It is also recommended to enable "finalize_resource_table" in the resources
 * global config, so that dead structures in the resource table (i.e. strings)
 * can be pruned once after all resource optimizations are done.
 *
 * ASSUMPTIONS:
 * Resource values referneced from AndroidManifest.xml will be kept, as well as
 * references from animation xml files (todo: document why for the latter).
 *
 * CONSTRAINTS:
 * This pass is quite old, and it expects to be run against fairly unoptimized
 * bytecode. As a result, correct operation requires careful pass ordering.
 *
 * This pass must be run before InstructionSequenceOutlinerPass and
 * ReduceArrayLiteralsPass.
 *
 * "assume_id_inlined" below, if false means that this
 * pass can compact resource table entries, and it MUST NOT be run after any
 * tool has inlined resource identifiers into const opcodes. When false, the
 * pass will use sget opcodes on R class fields to discover which resources are
 * used. False value means this pass must happen before FinalInlinePassV2. If
 * set to true, this pass can run later in the pass order, but it will not
 * adjust any resource identifier values and instead leave holes in the
 * resources.arsc file (this results in meaningful cleanup to the
 * datastructures, i.e. removing string data and stuff but can leave the
 * resulting file with empty/redundant space making it take up more disk space
 * than ideal).
 */
class OptimizeResourcesPass : public Pass {
 public:
  OptimizeResourcesPass() : Pass("OptimizeResourcesPass") {}

  std::string get_config_doc() override {
    return "Removes resource table entries not reachable from code, "
           "`AndroidManifest.xml`, `tools:keep` names in raw resource XML, "
           "overlayable entries or configured roots, following references "
           "through the table and resource XML. By default it then compacts "
           "the remaining IDs in R classes, the visited XML files and the "
           "table, and lists removed entries in "
           "`redex-removed-resources.txt`. Run it before R field values are "
           "inlined unless `assume_id_inlined` is set.";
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

  explicit OptimizeResourcesPass(const std::string& name) : Pass(name) {}

  void bind_config() override {
    bind("delete_unused_files", false, m_delete_unused_files,
         "Also deletes files used only by removed entries; files shared "
         "with a kept entry stay. A following `LayoutReachabilityPass` "
         "recomputes which classes are still referenced from layouts, so "
         "later passes can remove classes kept only by deleted files.");
    bind("assume_reachable_prefixes", {}, m_options.assume_reachable_prefixes,
         "Resource names, without the type, starting with any of these "
         "prefixes are kept along with everything they reference; use it "
         "for resources looked up by name at runtime. `DedupResourcesPass` "
         "also protects names matching the prefixes of the last instance "
         "of this pass.");
    bind("disallowed_types", {}, m_options.disallowed_types,
         "Resource types, by exact name (for example `raw`), whose entries "
         "are all kept and treated as roots, so everything they reference "
         "is kept too.");
    bind("assume_id_inlined", false, m_options.assume_id_inlined,
         "Enable this when R field values may already be inlined: existing "
         "resource IDs found in instruction literals, digits inside "
         "strings, `int[]` array data or values of accessed primitive "
         "static fields also count as references. Unused entries are "
         "emptied in place instead of renumbering the rest, which keeps "
         "embedded constants valid but leaves gaps in the resource table.");
    bind("check_string_for_name", false, m_options.check_string_for_name,
         "Treats a string in a bytecode instruction that equals a resource "
         "name (without the type) as a reference to every resource with "
         "that name, to protect `Resources.getIdentifier` lookups. "
         "Conservative: unrelated strings that happen to match also keep "
         "resources alive.");
  }

  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  std::unique_ptr<Pass> clone(const std::string& new_name) const override {
    return std::make_unique<OptimizeResourcesPass>(new_name);
  }

  const std::vector<std::string>& assume_reachable_prefixes() const {
    return m_options.assume_reachable_prefixes;
  }

  static void report_metric(TraceModule trace_module,
                            const std::string& metric_name,
                            size_t metric_value,
                            PassManager& mgr);

 private:
  bool m_delete_unused_files;

 protected:
  resources::ReachabilityOptions m_options;
};
