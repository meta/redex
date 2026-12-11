/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <boost/dynamic_bitset.hpp>
#include <optional>
#include <string>
#include <string_view>
#include <variant>

#include "Pass.h"

#include "ClassHierarchy.h"
#include "DeterministicContainers.h"

struct ProguardMap;

enum class DontRenameReasonCode {
  Annotated,
  Annotations,
  Specific,
  Packages,
  Hierarchy,
  Resources,
  ClassNameLiterals,
  Canaries,
  NativeBindings,
  SerdeRelationships,
  ClassForTypesWithReflection,
  ProguardCantRename,
};

struct DontRenameReason {
  DontRenameReasonCode code;
  std::string rule;
};

namespace rewriter {
class TypeStringMap;
} // namespace rewriter

// This data structure models the Android ART's data structure in
// libdexfile/dex/type_lookup_table.cc that is precomputed and used at runtime
// to lookup classes.
class ArtTypeLookupTable {
 public:
  ArtTypeLookupTable(uint32_t size,
                     const std::vector<uint32_t>& initial_hashes);

  bool has_bucket(uint32_t hash) const;

  void insert(uint32_t hash);

 private:
  uint32_t GetPos(uint32_t hash) const { return hash & m_mask; }

  uint32_t m_mask;
  boost::dynamic_bitset<> m_buckets;
};

// Renamed class names have the form "L<package_prefix><letter>/<digits>;",
// where <digits> is the base-62 global class index of liblocator (locator.h)
// and <letter> is one letter in 'S'..'Z', the same for every renamed class of
// a build (`package_letter`).
//
// The pass reserves every top-level package whose name is a letter from 'S' to
// 'Z' (Locator::isRenamedPackageLetter), subpackages included, for its own
// names, so that runtime code and tools can recognize a generated descriptor
// (Locator::decodeRenamedClassIndex) without knowing which letter the build
// used. So the pass fails, before it renames anything, when a class of the
// input, renamable or not, or a type the input references (in code, fields,
// methods or annotations) lives in such a package. Class names that appear
// only in generic signature strings are not checked. The pass also fails when
// `package_prefix` starts with such a package ("W/", "X/" or "W/sub/", but not
// "W" or "com/W/").
//
// A letter other than X, and from_major_version, require an empty
// `package_prefix`, or the build fails: such a letter is meaningful only in the
// top-level packages that the pass reserves, that liblocator recognizes and
// that the runtime has to recognize. The rename maps have no line that names
// the letter; their readers have to infer it from the class entries whose
// name changed: the first component of each new name, when it is one letter
// from 'S' to 'Z', whatever subpackages follow it ("W.a.0Ab" gives W). A new
// name whose first component is anything else gives no letter
// ("com.a.sdk.X.0Ab" gives none). A map in which no name gives a letter has
// the letter X, and names that give two different letters are an error. With
// the two `package_prefix` checks above, a first component from 'S' to 'Z' is
// always the build's letter, never part of a prefix: without the second, the
// prefix "W/" with the letter X would give "W.X.0Ab", read as W.
//
// Relies on L07: renames classes no rule keeps by name.
class RenameClassesPassV2 : public Pass {
 public:
  RenameClassesPassV2() : Pass("RenameClassesPassV2") {}

  std::string get_config_doc() override {
    return "Gives eligible app classes short names such as `X.A1c`, in "
           "the one-letter package that `package_letter` selects, and "
           "updates type references, generic signatures, and supported "
           "layout XML references. Use keep rules for classes that code "
           "looks up by name. Run `MakePublicPass` afterward so moving "
           "classes to a new package does not break package-private access.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
        {RenameClass, EstablishesAndRequiresFinally},
    };
  }

  void bind_config() override {
    bind("rename_annotations", false, m_rename_annotations,
         "Lets the pass shorten annotation type names, not just ordinary "
         "class names. Leave it off for annotation types looked up by "
         "name, and do not include those types in "
         "`force_rename_hierarchies`.");
    bind("force_rename_hierarchies", {}, m_force_rename_hierarchies,
         "Renames the listed types and all their subclasses and "
         "implementors even when a keep rule or any other exclusion would "
         "protect them; only classes present in the input are matched. "
         "Class-name string literals in bytecode are updated for these "
         "classes, but names that come from outside the code are not. "
         "Entries starting with `#` are ignored.");
    bind("allow_layout_rename_packages", {}, m_allow_layout_rename_packages,
         "Lets Redex rename classes referenced by layout XML and update "
         "those references. Give slash-separated package prefixes such as "
         "`com/example/`, without a leading `L`; the trailing slash avoids "
         "matching similarly named packages.");
    bind("dont_rename_hierarchies", {}, m_dont_rename_hierarchies,
         "List DEX descriptors to keep the names of those types and their "
         "subclasses or implementors unless force-renamed. Entries "
         "starting with `#` are ignored.");
    bind("dont_rename_annotated", {}, m_dont_rename_annotated,
         "List annotation type descriptors such as "
         "`Lcom/example/KeepName;` to keep the names of classes directly "
         "marked with them in the input. Annotations on members do not "
         "count, and `force_rename_hierarchies` takes precedence.");
    bind("dont_rename_specific", {}, m_dont_rename_specific,
         "Use full descriptors such as `Lcom/example/Foo;` to keep "
         "specific names without excluding subclasses from renaming.");
    bind("dont_rename_packages", {}, m_dont_rename_packages,
         "Exclude classes from ordinary renaming with package prefixes "
         "such as `com/example/api/`, without a leading `L`. Matching is "
         "literal: `com/example/a` also matches `com/example/abc/`.");
    bind("dont_rename_types_with_reflection", {},
         m_dont_rename_types_with_reflection,
         "List original descriptors of app classes or interfaces whose "
         "methods use the class name of the code that calls them. When "
         "code calls a method defined on a listed type, Redex keeps the "
         "calling class's name; calls to library methods such as "
         "`Class.forName` do not count.");
    bind("package_prefix", "", m_package_prefix,
         "Inserted after the `L` of every new class name, so names become "
         "`L<prefix>X/<n>;` instead of `LX/<n>;`; give an internal package "
         "path ending in `/` (for example `com/example/sdk/`), since it is "
         "inserted as is. Useful to keep the renamed classes of a library "
         "apart from those of an app that embeds it. Only with the "
         "`package_letter` `X`, and never starting with a one-letter package "
         "from `S` to `Z` (such as `W/` or `X/`), which the pass reserves for "
         "its own names.");
    std::string package_letter;
    bind("package_letter", "X", package_letter,
         "Letter of the one-letter package that renamed classes get, one "
         "of `S` to `Z`; the default `X` is one of them. "
         "`from_major_version` uses `S` + (major mod 8), where the major "
         "is the leading decimal integer of the literal "
         "`android:versionName` in the manifest (`590.0.0.0.0` gives `Y`). "
         "Consecutive major versions get different letters, so a renamed "
         "name that one major version stored names no class in the next; "
         "hotfixes of a major version share its letter, and major versions "
         "8 apart repeat it. It reads the manifest of the app in "
         "`apk_dir`; a config without `apk_dir`, or a manifest without "
         "such a version, fails the build. A choice other than `X` "
         "requires an empty "
         "`package_prefix`; readers of the rename maps have to take the letter "
         "from the top-level one-letter package of the renamed names. "
         "Whatever the letter, the pass fails on any class or "
         "referenced type of the app in a one-letter package from `S` to "
         "`Z`.");
    bind("avoid_type_lookup_table_collisions", false,
         m_avoid_type_lookup_table_collisions,
         "In the main app's dex files, skips generated names that would "
         "collide in Android's class lookup table. This can reduce lookup "
         "probing but may make the generated names longer.");
    trait(Traits::Pass::unique, true);
    after_configuration([this, package_letter] {
      m_package_letter_choice = parse_package_letter(package_letter);
      m_package_letter =
          std::holds_alternative<char>(m_package_letter_choice)
              ? std::optional<char>(std::get<char>(m_package_letter_choice))
              : std::nullopt;
      check_package_prefix();
    });
  }

  void eval_pass(DexStoresVector& stores,
                 ConfigFiles& conf,
                 PassManager& mgr) override;

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

  UnorderedSet<DexClass*> get_renamable_classes(Scope& scope,
                                                ConfigFiles& conf,
                                                PassManager& mgr);

  void eval_classes_post(Scope& scope,
                         const ClassHierarchy& class_hierarchy,
                         PassManager& mgr);

  // The package letter of this build's renamed classes, such as 'X'. A fixed
  // `package_letter` sets it when the pass is configured; `from_major_version`
  // sets it in eval_pass. PassManager runs every pass's eval_pass before the
  // first run_pass, so any pass's run_pass can read it. With
  // `from_major_version`, fails the build (always_assert_log) when called
  // before eval_pass.
  char get_package_letter() const;

  // How generated names use their digits; see `make_class_name`. A layout
  // needs at least one minimum digit, fewer than 62 wide markers, and names of
  // at most six digits.
  struct NameLayout {
    // Width of the shortest names.
    size_t min_digits;
    // How many of the highest base-62 digits start names one digit wider than
    // `min_digits`.
    size_t wide_markers;

    // Width of the widest names.
    size_t max_digits() const {
      return min_digits + (wide_markers > 0 ? 1 : 0);
    }

    // How many indices get names of `min_digits` digits. The wider names
    // follow them.
    uint64_t narrow_capacity() const;

    // How many indices get names.
    uint64_t capacity() const;

    // The layout with one more wide marker. With all 62 digits as markers,
    // every name would be one digit wider than `min_digits`, which is the
    // layout with one more minimum digit and no markers.
    NameLayout with_one_more_marker() const;

    // Whether every name decodes to a value a Java int holds.
    bool values_fit_java_int() const;
  };

  std::optional<std::string> make_class_name(uint32_t index,
                                             const NameLayout& layout) const;

 private:
  // The `package_letter` choice that derives the letter from the app's major
  // version.
  struct FromMajorVersion {};

  // The parsed `package_letter` option: a fixed letter for every build, or the
  // letter of the major version.
  using PackageLetterChoice = std::variant<char, FromMajorVersion>;

  // Parses a `package_letter` value: "X" or any other single letter from "S" to
  // "Z" (Locator::isRenamedPackageLetter), or "from_major_version". Fails the
  // build (always_assert_log) on any other value.
  static PackageLetterChoice parse_package_letter(std::string_view value);

  // Fails the build (always_assert_log) when `package_prefix` is not empty
  // and the `package_letter` choice is not X (from_major_version included),
  // or when `package_prefix` starts with a package that the pass reserves.
  void check_package_prefix() const;

  UnorderedSet<const DexType*> build_force_rename_hierarchies(
      PassManager&, Scope&, const ClassHierarchy&);

  UnorderedSet<std::string> build_dont_rename_class_name_literals(Scope&);
  UnorderedSet<const DexString*> build_dont_rename_for_types_with_reflection(
      Scope&, const ProguardMap&);
  UnorderedSet<const DexString*> build_dont_rename_canaries(Scope&);
  UnorderedMap<const DexType*, const DexString*> build_dont_rename_hierarchies(
      PassManager&, Scope&, const ClassHierarchy&);
  UnorderedSet<const DexType*> build_dont_rename_native_bindings(Scope& scope);
  UnorderedSet<const DexType*> build_dont_rename_serde_relationships(
      Scope& scope);
  UnorderedSet<const DexType*> build_dont_rename_annotated();

  void eval_classes(Scope& scope,
                    const ClassHierarchy& class_hierarchy,
                    ConfigFiles& conf,
                    bool rename_annotations,
                    PassManager& mgr);

  UnorderedSet<DexClass*> get_renamable_classes(Scope& scope);

  UnorderedSet<DexClass*> get_unrenamable_classes(
      Scope& scope,
      const UnorderedSet<DexClass*>& renamable_classes,
      PassManager& mgr);

  std::optional<rewriter::TypeStringMap> get_name_mapping(
      const DexStoresVector& stores,
      const NameLayout& layout,
      const UnorderedSet<DexClass*>& unrenamable_classes);
  bool evolve_name_mapping(const NameLayout& layout,
                           const DexClasses& dex,
                           const UnorderedSet<DexClass*>& unrenamable_classes,
                           rewriter::TypeStringMap* name_mapping,
                           uint32_t* nextGlobalClassIndex);

  std::optional<rewriter::TypeStringMap> get_name_mapping_avoiding_collisions(
      const DexStoresVector& stores,
      const UnorderedSet<DexClass*>& unrenamable_classes,
      const NameLayout& layout,
      size_t* avoided_collisions,
      size_t* skipped_indices_count);
  bool evolve_name_mapping_avoiding_collisions(
      const NameLayout& layout,
      const DexClasses& dex,
      const UnorderedSet<DexClass*>& unrenamable_classes,
      rewriter::TypeStringMap* name_mapping,
      uint32_t* next_index,
      std::set<uint32_t>* skipped_indices,
      size_t* avoided_collisions);

  void rename_classes(Scope& scope,
                      const rewriter::TypeStringMap& name_mapping,
                      PassManager& mgr);
  void rename_classes_in_layouts(const rewriter::TypeStringMap& name_mapping,
                                 PassManager& mgr);

  std::string prepend_package_prefix(const char* descriptor) const;
  std::string encode_class_name(uint32_t value, size_t digits) const;

  uint32_t m_base_strings_size = 0;
  uint32_t m_ren_strings_size = 0;

  // Config and rules
  bool m_rename_annotations;
  std::vector<std::string> m_force_rename_hierarchies;
  std::vector<std::string> m_allow_layout_rename_packages;
  std::vector<std::string> m_dont_rename_hierarchies;
  std::vector<std::string> m_dont_rename_annotated;
  std::vector<std::string> m_dont_rename_types_with_reflection;
  std::vector<std::string> m_dont_rename_packages;
  UnorderedSet<std::string> m_dont_rename_specific;
  std::string m_package_prefix;
  PackageLetterChoice m_package_letter_choice{'X'};
  // The letter of this build. A fixed choice sets it when the pass is
  // configured; from_major_version sets it in eval_pass and leaves it
  // std::nullopt until then.
  std::optional<char> m_package_letter{'X'};

  // Decisions we made in the eval_classes pass
  UnorderedMap<const DexClass*, DontRenameReason> m_dont_rename_reasons;

  // State for ensuring xml files are rewritten properly.
  UnorderedSet<const DexString*> m_renamable_layout_classes;

  std::string m_apk_dir;

  bool m_avoid_type_lookup_table_collisions = false;
};
