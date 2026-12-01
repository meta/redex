/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>

#include "DeterministicContainers.h"
#include "Pass.h"

/**
 * This Pass will generate a resource id to resource name file at beginning.
 *
 * Then, depending on pass settings it can:
 * - Anonymize resource names by setting resource names to "(name removed)".
 * - Shorten file paths in the zip and resource table for certain file types.
 * - Manipulate binary xml files to remove string pool data unlikely to be used.

 * NOTE: This pass may increase the size of the resource table, under the
 * assumption that a full cleanup is later done via the
 * "finalize_resource_table" global option. This later finalize step will
 * actually remove strings that become unused as a result of this pass (and
 * other passes).
 */
class ObfuscateResourcesPass : public Pass {
 public:
  ObfuscateResourcesPass() : Pass("ObfuscateResourcesPass") {}

  std::string get_config_doc() override {
    return "Can replace resource entry names with `(name removed)`, shorten "
           "resource file paths and blank attribute names in compiled XML; "
           "it first records the original ID-to-name map in "
           "`resid_to_name.json`, and overlayable entries keep their names. "
           "When shortening APK file paths, run it after passes that scan "
           "`res/`, since renamed files move to `r/`. Enable the global "
           "`finalize_resource_table` option to drop strings that become "
           "unused in an APK resource table.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoInitClassInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {NoUnreachableInstructions, Preserves},
        {RenameClass, Preserves},
    };
  }

  void bind_config() override {
    // Resource type names (i.e. color, dimen, etc) that may have the names of
    // entries in that type removed (replaced with a dummy value).
    bind("allow_types_prefixes", {}, m_name_obfuscation_allowed_types,
         "Resource types whose entry names `obfuscate_resource_name` "
         "replaces, matched as prefixes of the type name (for example "
         "`string`, `layout`). Empty means no names are anonymized unless "
         "`obfuscate_id_name` is on.");
    // Exceptions to the above config, any resource name in an allowed type
    // starting with a prefix will be kept.
    bind("keep_resource_prefixes", {}, m_keep_resource_name_prefixes,
         "Resource names starting with any of these prefixes keep their "
         "names when name anonymization is on; list resources the app "
         "looks up by name at runtime.");
    // We might want to avoid changing certain file's path
    bind("do_not_obfuscate_file", {}, m_keep_resource_file_names,
         "Substrings of resource file paths (for example `res/raw/`) whose "
         "files keep their original path when `obfuscate_resource_file` is "
         "on.");
    // Resource type names (i.e. drawable, layout) for which obfuscation of xml
    // attributes should take place.
    bind("xml_obfuscation_allowed_types", {}, m_xml_obfuscation_allowed_types,
         "Resource directory names whose XML files are candidates for "
         "attribute-name blanking when `obfuscate_xml_attributes` is on. A "
         "directory matches when its path contains `res/` followed by the "
         "entry, so `drawable` also covers `drawable-hdpi`; empty selects "
         "no files.");
    // Exceptions to the above config, any xml element with a name in this set
    // will not have its attributes obfuscated.
    bind("do_not_obfuscate_elements", {}, m_do_not_obfuscate_elements,
         "Exact element names (for example a custom view that reads "
         "attributes by name) that exempt XML from attribute-name "
         "blanking. In an APK, a file containing one of these names is "
         "left unchanged; in an app bundle, the matching element and all "
         "its descendants are skipped.");

    // Whether or not to remove resource identifier names. If true, the string
    // index for "foo" (from R.layout.foo) will be rewritten.
    bind("obfuscate_resource_name", false, m_obfuscate_resource_name,
         "Replaces entry names in the types selected by "
         "`allow_types_prefixes` with `(name removed)`, so lookups by the "
         "original name, such as `Resources.getIdentifier`, fail. "
         "Overlayable names, names matching `keep_resource_prefixes`, and "
         "names kept by `keep_resource_names_from_string_literals` are "
         "preserved.");
    // Same as above, but special flag for id type. Certain instrumentation test
    // frameworks may, for correct operation, require id names. Flip this off if
    // needed.
    bind("obfuscate_id_name", false, m_obfuscate_id_name,
         "Adds `id` to the type prefixes whose entry names are anonymized "
         "(for example `R.id.button`); with `obfuscate_resource_name` off, "
         "only types starting with `id` are anonymized. Keep names that "
         "tests or code look up by name with `keep_resource_prefixes`.");
    // If true, resource file names, like "res/layout/activity_main.xml" will be
    // shortened in the zip and resource table like "r/aa.xml" to save some
    // bytes.
    bind("obfuscate_resource_file", true, m_obfuscate_resource_file,
         "Shortens resource file paths in the archive and resource table, "
         "for example `res/layout/activity_main.xml` to `r/a.xml` in an "
         "APK; bundle paths and paths containing `/font/` stay under "
         "`res/`. Files of types starting with `string` and paths matching "
         "`do_not_obfuscate_file` are not renamed, and moves are recorded "
         "in `resource-mapping.txt`.");
    // If true, xml files of certain types (see xml_obfuscation_allowed_types
    // above) will have their string pools manipulated to remove likely unused
    // data.
    bind("obfuscate_xml_attributes", false, m_obfuscate_xml_attributes,
         "Blanks the names of attributes that carry resource IDs in "
         "compiled XML of the directories selected by "
         "`xml_obfuscation_allowed_types`; the IDs stay in place. Use "
         "`do_not_obfuscate_elements` for XML whose attribute names are "
         "read by name.");
    // If true, resource ids that are found in const-string literals, or
    // attribute values in .xml files will be kept. This is intentionally very
    // conservative.
    bind("keep_resource_names_from_string_literals", false,
         m_keep_resource_names_from_string_literals,
         "Keeps entry names that exactly match a string in code "
         "(instructions and static field values) or in compiled resource "
         "XML attribute values, since such strings may be used for lookups "
         "by name; comma-separated XML values are split. Conservative: any "
         "matching string keeps the name, and "
         "`code_references_okay_to_obfuscate` excludes selected code from "
         "the scan.");
    // A set of class name prefixes / method name prefixes, for which any string
    // constant found will be allowed for resource name obfuscation, even if it
    // happens to be a valid resource name (makes for easier test cases, tuning,
    // etc).
    bind("code_references_okay_to_obfuscate", {},
         m_code_references_okay_to_obfuscate,
         "Class or method name prefixes, in descriptor form such as "
         "`Lcom/example/debug/` and matched against deobfuscated names, "
         "whose string constants are ignored by "
         "`keep_resource_names_from_string_literals`. Use it for code "
         "whose strings only coincidentally match resource names, such as "
         "tests or tuning code.");
  }

  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  UnorderedSet<std::string> m_name_obfuscation_allowed_types;
  UnorderedSet<std::string> m_keep_resource_name_prefixes;
  UnorderedSet<std::string> m_xml_obfuscation_allowed_types;
  UnorderedSet<std::string> m_do_not_obfuscate_elements;
  UnorderedSet<std::string> m_keep_resource_file_names;
  UnorderedSet<std::string> m_code_references_okay_to_obfuscate;
  bool m_obfuscate_resource_name;
  bool m_obfuscate_resource_file;
  bool m_obfuscate_id_name;
  bool m_obfuscate_xml_attributes;
  bool m_keep_resource_names_from_string_literals;
};
