/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <span>
#include <string>
#include <vector>

#include "DeterministicContainers.h"
#include "JsonWrapper.h"
#include "RedexOptions.h"
#include "StableClassKey.h"

class DexClass;
class DexMethodRef;
class DexString;
class DexType;
class GlobalConfig;
struct ProguardMap;

using Scope = std::vector<DexClass*>;

constexpr const char* CLASS_SPLITTING_RELOCATED_SUFFIX = "$relocated";

namespace Json {
class Value;
} // namespace Json

namespace api {
class AndroidSDK;
} // namespace api

namespace baseline_profiles {
struct BaselineProfileConfig;
using BaselineProfileConfigMap =
    UnorderedMap<std::string, BaselineProfileConfig>;
} // namespace baseline_profiles

namespace inliner {
struct InlinerConfig;
} // namespace inliner

namespace method_profiles {
class MethodProfiles;
} // namespace method_profiles

/*
 * Prevent selected classes from being relocated on the basis of load counts.
 * A dotted prefix such as `com.x.Feed$1` also matches `com.x.Feed$10`.
 * A stable-name entry instead blocks every exact input match, including
 * twins. A recorded merge survivor inherits protection from either kind.
 */
struct HalfnosisBlockList {
  std::vector<std::string> prefixes;
  // The input classes stable-name entries resolved to.
  UnorderedSet<const DexClass*> classes;

  // Whether `cls` is blocked: a stable-name entry resolved to it, its
  // deobfuscated name (else its current name) starts with a name entry, or it
  // absorbed a class blocked either way, including merges made after the list
  // was read.
  bool is_blocked(const DexClass* cls) const;
  // Overload for an internal descriptor, such as a dead-class list key. If it
  // resolves to a class of the build (Redex keeps old names of renamed types),
  // checks that class and its merges. Otherwise it checks whether
  // `internal_name` equals `show_deobfuscated` of any class a stable-name entry
  // resolved to or of its merger, and matches the descriptor's dotted spelling
  // against the name entries.
  bool is_blocked(const std::string& internal_name) const;

 private:
  bool is_blocked_by_prefix(const std::string& internal_name) const;
};

/**
 * ConfigFiles should be a readonly structure
 */
struct ConfigFiles {
  explicit ConfigFiles(const Json::Value& config);
  ConfigFiles(const Json::Value& config, std::string outdir);
  ~ConfigFiles();

  // Class frequencies by class name. A name row stays under the name it lists;
  // a stable-name row counts under the current name of each class it matched,
  // its merger if a pass merged it. With stable-name rows, the map is rebuilt
  // on the next read after a merge or rename
  // (`stable_class_key::naming_epoch`).
  const UnorderedMap<const DexString*, std::vector<uint8_t>>&
  get_class_frequencies();

  // The number of class rows of the class-frequency file, resolved or not.
  size_t get_class_frequency_row_count();

  const std::vector<std::string>& get_interactions();

  // The betamap's classes. A stable-name row gives the current names of its
  // classes: after a rename, the new name; after a merge, the name of the class
  // it was merged into. With such rows, the names are recomputed on the next
  // read after a merge or a rename (`stable_class_key::naming_epoch`).
  const std::vector<std::string>& get_coldstart_classes() {
    if (!m_coldstart) {
      m_coldstart = load_coldstart_classes();
    }
    return current_names(*m_coldstart);
  }

  const std::vector<std::string>& get_coldstart_methods() {
    {
      std::lock_guard<std::mutex> lock(m_coldstart_methods_mutex);
      if (m_coldstart_methods_loaded) {
        return m_coldstart_methods;
      }
    }
    // Parse outside the lock; failed loads leave initialization retryable.
    auto methods = load_coldstart_methods();
    std::lock_guard<std::mutex> lock(m_coldstart_methods_mutex);
    if (!m_coldstart_methods_loaded) {
      m_coldstart_methods = std::move(methods);
      m_coldstart_methods_loaded = true;
    }
    return m_coldstart_methods;
  }

  /**
   * NOTE: ONLY use if you know what you are doing!
   *
   * Replace the betamap, even when the replacement is empty; later reads do not
   * reload the file. For each supplied name, resolve rename aliases. If the
   * resulting name is a current name of previous stable matches, keep tracking
   * those inputs. Otherwise keep the supplied name as a literal row.
   */
  void update_coldstart_classes(std::vector<std::string> new_coldstart_classes);

  // The current spelling of the type `name` denotes, so that a renamed class's
  // earlier and current spellings compare equal; else `name` itself (a marker,
  // or a class the input lacks). Unlike `current_name`, it ignores merges.
  static std::string named_class(const std::string& name);

  // The position in `get_coldstart_classes()` of `marker`'s class in the first
  // row that names it, or nullopt. A name row matches by `named_class`. A
  // stable-name row matches when one of its input classes has `marker` as its
  // dex name, an earlier dex name, or its deobfuscated name (an empty marker
  // matches none); the position is that of the class's current name within the
  // row. So a marker keeps its row after its class is merged into a class that
  // other rows name. If no row matches, as when the marker's class absorbed a
  // stable-name row's class, the first position that gives that class's name
  // (`named_class`).
  std::optional<size_t> find_coldstart_marker(const std::string& marker);

  // Classes a pass synthesized after profile collection that must still land
  // in the baseline profile's class section. MethodProfiles-derived entries
  // can never name these classes, so producers record them here and
  // ArtProfileWriterPass drains the list.
  void add_extra_baseline_profile_class(std::string class_name) {
    m_extra_baseline_profile_classes.push_back(std::move(class_name));
  }

  const std::vector<std::string>& get_extra_baseline_profile_classes() const {
    return m_extra_baseline_profile_classes;
  }

  // Loads the class lists and refreshes the names their stable-name rows give
  // after a merge or a rename (as for the betamap).
  void ensure_class_lists_loaded();

  const UnorderedMap<std::string, std::vector<std::string>>&
  get_all_class_lists() {
    ensure_class_lists_loaded();
    return m_class_lists;
  }

  bool has_class_list(const std::string& name) {
    ensure_class_lists_loaded();
    return m_class_lists.count(name) != 0;
  }

  const std::vector<std::string>& get_class_list(const std::string& name) {
    ensure_class_lists_loaded();
    return m_class_lists.at(name);
  }

  // The number of source rows of the loaded class list `name`, resolved or
  // not: its rows in the class-lists file, and for `secondary_dex_head.list`
  // the betamap's rows when the lists were loaded.
  size_t get_class_list_row_count(const std::string& name) {
    ensure_class_lists_loaded();
    return m_class_list_rows.at(name).rows.size();
  }

  // Like `find_coldstart_marker`: the marker's position in
  // `get_class_list(name)`.
  std::optional<size_t> find_class_list_marker(const std::string& name,
                                               const std::string& marker) {
    ensure_class_lists_loaded();
    return find_marker(m_class_list_rows.at(name).rows, marker);
  }

  // The rows of the class list `name` that are not stable-name rows, as the
  // file has them. Use it for a list of patterns, where `get_class_list` would
  // replace each stable-name row with class names.
  std::vector<std::string> get_class_list_patterns(const std::string& name);

  // Return the types matched by this list's stable-name rows, using recorded
  // merge survivors as of this call. Use `get_class_list_patterns` for the
  // list's other rows.
  UnorderedSet<const DexType*> get_class_list_stable_row_types(
      const std::string& name);

  // Whether a list row is a stable-name row: `StableName::parse_descriptor`
  // accepts the whole row, in any reader's form (`Lcom/x/Feed#...;`,
  // `com/x/Feed#...`, `com.x.Feed#...`). Any other row, including one that
  // merely contains `#` and 86 base32 characters (`text_contains_stable_name`),
  // keeps its meaning for the caller.
  static bool is_stable_name_row(std::string_view row);

  struct DeadClassLoadCounts {
    int64_t sampled{50}; // legacy
    int64_t unsampled{0};
    int64_t beta_unsampled{0}; // Whether is beta sample or not
    int64_t last_modified_count{1}; // number of times that last modified time
                                    // fall into acceptable range. Default value
                                    // 1 is for backward compatibility.
    // The number of seconds since last
    // time the file of this class was modified.
    // 0 is for backward compatibility, meaning data not available.
    // This will be passed in by the data pipeline, the value is calculated by
    // timestamp_of_datapipe_ds - last_modified which is deterministic at given
    // ds
    int64_t seconds_since_last_modified{0};
  };

  // The dead-class list, keyed by each class's internal name when the list is
  // read, also for a row that gives an earlier name. Rows of one class form one
  // entry that keeps the stronger protection (`more_alive`). A row whose class
  // field is a whole stable name (`is_stable_name_row`) names classes by stable
  // name instead (exact step only; StableClassKey.h). Its counts strengthen the
  // existing entries of the classes it names and of their mergers. It creates
  // an entry only for a single class that no merge involved. When the list has
  // stable-name rows, the entries are rebuilt under the classes' current names
  // after every rename or merge. Percentage-based selection can change for
  // other classes too: combining records or adding entries can change a class's
  // rank, the number of positive entries, or both.
  // It breaks ties by name, so a row that raises twins to the same counts can
  // leave unprotected the twin it protected before.
  const UnorderedMap<std::string, DeadClassLoadCounts>& get_dead_class_list();
  const HalfnosisBlockList& get_halfnosis_block_list();

  void clear_dead_class_list() {
    m_dead_class_list_attempted = false;
    m_dead_classes.clear();
    m_dead_class_name_rows.clear();
    m_dead_class_stable_rows.clear();
    m_dead_classes_materialized = false;
  }

  method_profiles::MethodProfiles& get_method_profiles() {
    ensure_agg_method_stats_loaded();
    return *m_method_profiles;
  }

  const method_profiles::MethodProfiles& get_method_profiles() const;

  void process_unresolved_method_profile_lines();

  const UnorderedSet<DexType*>& get_no_optimizations_annos();
  const UnorderedSet<std::string>& get_no_optimizations_blocklist();
  // The methods that the `pure_methods` option lists. Relies on L33: Redex
  // takes them as pure without checking their bodies, so it may remove an
  // unused call and reuse the result of an earlier call with equal arguments.
  const UnorderedSet<DexMethodRef*>& get_pure_methods();
  const UnorderedSet<const DexString*>& get_finalish_field_names();
  const UnorderedSet<DexType*>& get_do_not_devirt_anon();

  std::string metafile(const std::string& basename) const {
    if (basename.empty()) {
      return std::string();
    }
    return outdir + "/meta/" + basename;
  }

  std::string get_outdir() const { return outdir; }

  // For development only!
  void set_outdir(const std::string& new_outdir);

  const ProguardMap& get_proguard_map() const;

  const std::string& get_printseeds() const { return m_printseeds; }

  uint32_t get_instruction_size_bitwidth_limit() const {
    return m_instruction_size_bitwidth_limit;
  }

  const JsonWrapper& get_json_config() const { return m_json; }
  const GlobalConfig& get_global_config() const;

  void init_baseline_profile_configs();

  const baseline_profiles::BaselineProfileConfigMap&
  get_baseline_profile_configs();

  /**
   * Get the global baseline profile config.
   */
  const baseline_profiles::BaselineProfileConfig&
  get_default_baseline_profile_config();

  bool baseline_profiles_has_manual_profiles();

  bool get_did_use_bzl_baseline_profile_config();

  std::string get_preprocessed_baseline_profile_file(
      const std::string& config_name) const;

  std::optional<std::string> get_android_sdk_api_file(int32_t api_level) {
    std::string api_file;
    std::string key = "android_sdk_api_" + std::to_string(api_level) + "_file";
    m_json.get(key.c_str(), "", api_file);

    if (api_file.empty()) {
      return std::nullopt;
    }
    return std::optional<std::string>(api_file);
  }

  const api::AndroidSDK& get_android_sdk_api(int32_t min_sdk_api);

  // The InterDex group of each betamap class, by type: the group of the first
  // name `get_coldstart_classes` gives it. With stable-name rows in the
  // betamap, built again after a merge or a rename, since a stable-name row
  // then gives the class's current name.
  UnorderedMap<DexType*, size_t>& get_cls_interdex_groups();

  size_t get_num_interdex_groups();

  bool get_recognize_coldstart_pct_marker() const {
    return m_recognize_coldstart_pct_marker;
  }

  void parse_global_config();

  /**
   * Load configurations with the initial scope.
   */
  void load(const Scope& scope,
            Architecture architecture = Architecture::UNKNOWN);

  /**
   * Computes the stable names of `scope`'s compiler-numbered classes
   * (StableClassKey.h) when key-file emission is enabled for this run, or when
   * a config string value or the text of a list file this class reads contains
   * a stable-name suffix pattern (`lists_contain_stable_names`). The scan does
   * not validate a row. Call once on freshly decoded input, before building a
   * control-flow graph. Converting the graph back to an instruction list can
   * change the instruction numbers used for branch targets in a stable name.
   * `redex-all` therefore calls this after loading the dexes and before
   * reachability analysis.
   */
  void compute_stable_names(const Scope& scope);

  bool force_single_dex() const;

  bool emit_incoming_hashes() const;

  // Whether to compute the input's stable names (`compute_stable_names`) for
  // `redex-stable-class-keys.txt`: true when the `emit_stable_class_keys`
  // option is set and `preserve_input_dexes` is not. The key file describes
  // output classes, and a run that preserves its input dexes writes none (nor
  // `redex-class-id-map.txt`, which the key file is joined with).
  bool emit_stable_class_keys() const;

  // Stable names of the input classes whose names carry a compiler ordinal,
  // computed by `compute_stable_names` under the conditions it states. Empty
  // until then, and also after it when no class name has an ordinal
  // (`stable_names_computed` tells which). A class keeps its entry when a pass
  // renames it.
  const UnorderedMap<const DexClass*, stable_class_key::StableName>&
  get_stable_names() const {
    return m_stable_names;
  }

  // True once `compute_stable_names` computed stable names (under the
  // conditions it states), even if no class matched.
  bool stable_names_computed() const { return m_stable_names_computed; }

  // Every class of the input scope `compute_stable_names` saw; empty when it
  // did not compute stable names. `stable_class_key::key_file_lines` uses it
  // to tell input classes from classes Redex created later.
  const UnorderedSet<const DexClass*>& get_stable_name_input_classes() const {
    return m_stable_name_input_classes;
  }

  bool emit_outgoing_hashes() const;

  /*
   * Stable-name rows. Some lists this class reads (the betamap, class lists,
   * class frequencies, the dead-class list and the Halfnosis blocklist) and the
   * preprocessed baseline profiles may name compiler-numbered classes by stable
   * name (`Lcom/x/Feed#...;`, in each list's own form) as well as by name. Each
   * list's stable-name rows are resolved on its first read, by
   * `stable_class_key::resolve` against the names `compute_stable_names`
   * computed on the input, before any ProGuard translation of the list's rows.
   * A resolved row stands for its matched classes (all exact twins, in name
   * order; each merged class through its merger) at the row's position, as if
   * the list named them there; an unresolved row is dropped and counted. Row
   * recognition depends on the reader. In the betamap, the frequency file, a
   * named class list and the dead-class list, a row is a stable-name row
   * exactly when the whole row (in the frequency file and the dead-class list,
   * its class field) parses as a stable name
   * (`is_stable_name_row`); any other row, including one that merely contains
   * the suffix pattern, keeps its meaning. In a preprocessed baseline profile,
   * only a complete stable-name descriptor goes to the resolver; a
   * suffix-pattern hit alone can trigger name computation. For the Halfnosis
   * blocklist, only a whole stable name uses exact lookup. A line that merely
   * contains the suffix pattern remains a literal prefix; the preliminary file
   * scan can still request name computation.
   * `compute_stable_names` builds the input index under the conditions
   * documented on that function. The preliminary suffix scan requests
   * computation; it does not validate a row.
   */
  std::map<std::string, stable_class_key::Resolution> resolve_stable_names(
      const std::string& list,
      const std::vector<std::string>& rows,
      stable_class_key::ResolveMode mode) const;

  // Returns `entries` of the list `list` with each stable-name entry replaced
  // in place by the current names of the classes it matches; one that matches
  // nothing adds none.
  std::vector<std::string> expand_stable_names(
      const std::string& list, std::vector<std::string> entries) const;

  // As `expand_stable_names` for one list split into `parts`: resolves all
  // rows together as one list, then returns each part with every class its
  // own rows name, including classes other parts also name.
  std::vector<std::vector<std::string>> expand_stable_names_in_parts(
      const std::string& list,
      const std::vector<std::vector<std::string>>& parts) const;

  // The class `cls` became: its merger, if a pass merged it, else its own type
  // (`current_type`), and that type's internal name (`current_name`).
  static const DexType* current_type(const DexClass* cls);
  static std::string current_name(const DexClass* cls);

  // Returns the counts recorded since the last call. PassManager calls it after
  // each pass's evaluation and run, so counts go to the pass during which the
  // list was resolved.
  std::vector<std::pair<std::string, stable_class_key::ResolutionCounts>>
  take_unreported_stable_name_counts() const;

  bool create_init_class_insns() const;

  bool finalize_resource_table() const;

  bool evaluate_package_name() const;

  bool enforce_class_order() const;

  bool disable_violation_fixes() const;
  bool polymorphic_zero_constants() const;
  // The config's `relaxed_constructor_this_escape_check`, false when unset.
  // redex-all and redex-opt copy it into `RedexContext`, where the early-read
  // check reads it. The comment on that `RedexContext` field describes what
  // the option changes.
  bool relaxed_constructor_this_escape_check() const;

  // Whether `preserve_count_integrity` is set and `disable_violation_fixes` is
  // not: `disable_violation_fixes` turns count-integrity handling off with the
  // other source-block fixes it undoes, so that a build with it set handles
  // counts as it did without them.
  bool preserve_count_integrity() const;

  // If true, classes.dex is treated like any other dex file in the root of
  // the input program. This is derived from InterDexPass configuration, which
  // also defaults to true.
  bool normal_primary_dex() const;

 private:
  // A literal row keeps its text. A stable-name row also keeps the input
  // classes it matched, so a later read can use their new names or merge
  // survivors without matching the original row again.
  struct ListRow {
    std::string name;
    std::vector<const DexClass*> classes;
    bool stable{false};
  };
  struct ResolvedList {
    std::vector<ListRow> rows;
    bool has_stable{false};
    bool materialized{false};
    uint64_t naming_epoch{0};
    std::vector<std::string> names;
    static ResolvedList of_names(std::vector<std::string> names);
  };
  // The names of `list` now, row by row: a name row as written, a stable-name
  // row as the current names of its classes, each once per row. A class that
  // two rows name appears twice, as with two name rows. Recomputed only after a
  // merge or a rename.
  const std::vector<std::string>& current_names(ResolvedList& list) const;
  // Appends the names of `rows` to `out` as `current_names` states.
  static void append_current_names(std::span<const ListRow> rows,
                                   std::vector<std::string>& out);
  // `find_coldstart_marker` over `rows`: the marker's position in the names
  // `current_names` gives for them.
  static std::optional<size_t> find_marker(std::span<const ListRow> rows,
                                           const std::string& marker);
  ResolvedList resolve_list(const std::string& list,
                            std::vector<std::string> entries) const;
  struct ResolvedFrequencies {
    UnorderedMap<const DexString*, std::vector<uint8_t>> named;
    std::vector<std::pair<std::vector<const DexClass*>, std::vector<uint8_t>>>
        stable;
    size_t rows{0};
    bool materialized{false};
    uint64_t naming_epoch{0};
    UnorderedMap<const DexString*, std::vector<uint8_t>> by_name;
  };
  JsonWrapper m_json;
  std::string outdir;
  std::unique_ptr<GlobalConfig> m_global_config;

  std::vector<std::string> load_coldstart_methods();
  ResolvedList load_coldstart_classes();
  ResolvedFrequencies load_class_frequencies();
  UnorderedMap<std::string, ResolvedList> load_class_lists();
  void ensure_agg_method_stats_loaded();
  void ensure_secondary_method_stats_loaded() const;
  void build_dead_class_list();
  void build_halfnosis_block_list();
  bool lists_contain_stable_names(const Scope& scope);

  bool is_relocated_class(std::string_view name) const;
  // Builds `m_cls_to_interdex_group` unless it is current.
  void build_cls_interdex_groups();

  // For testing.
  void set_class_lists(UnorderedMap<std::string, std::vector<std::string>> l);

  bool m_load_class_lists_attempted{false};
  std::unique_ptr<ProguardMap> m_proguard_map;
  std::string m_class_frequency_filename;
  mutable std::unique_ptr<
      UnorderedMap<std::string, baseline_profiles::BaselineProfileConfig>>
      m_baseline_profile_config_list;
  std::string m_coldstart_class_filename;
  std::string m_coldstart_methods_filename;
  std::string m_baseline_profile_config_file_name;
  std::string m_preprocessed_baseline_profile_directory;
  std::vector<std::string> m_interactions;
  std::optional<ResolvedFrequencies> m_class_frequencies;
  std::optional<ResolvedList> m_coldstart;
  std::vector<std::string> m_coldstart_methods;
  std::mutex m_coldstart_methods_mutex;
  bool m_coldstart_methods_loaded{false};
  std::vector<std::string> m_extra_baseline_profile_classes;
  HalfnosisBlockList m_halfnosis_block_list;
  UnorderedMap<std::string, ResolvedList> m_class_list_rows;
  UnorderedMap<std::string, std::vector<std::string>> m_class_lists;
  bool m_dead_class_list_attempted{false};
  bool m_halfnosis_block_list_attempted{false};
  std::string m_printseeds; // Filename to dump computed seeds.
  mutable std::unique_ptr<method_profiles::MethodProfiles> m_method_profiles;
  UnorderedMap<std::string, DeadClassLoadCounts> m_dead_classes;
  // The dead-class list's rows as read: name rows keyed by name, stable-name
  // rows with the input classes they resolved to. `m_dead_classes` is built
  // from them, and built again after a rename or merge when there are
  // stable-name rows.
  UnorderedMap<std::string, DeadClassLoadCounts> m_dead_class_name_rows;
  std::vector<std::pair<std::vector<const DexClass*>, DeadClassLoadCounts>>
      m_dead_class_stable_rows;
  bool m_dead_classes_materialized{false};
  uint64_t m_dead_classes_naming_epoch{0};
  UnorderedMap<const DexClass*, stable_class_key::StableName> m_stable_names;
  UnorderedSet<const DexClass*> m_stable_name_input_classes;
  bool m_stable_names_computed{false};
  // Build the index before any pass renames a class: classes that a ProGuard
  // map gives one name are ordered by their input dex names.
  std::unique_ptr<stable_class_key::Index> m_stable_name_index;
  // Guards the resolution counts.
  mutable std::mutex m_stable_name_mutex;
  mutable std::vector<
      std::pair<std::string, stable_class_key::ResolutionCounts>>
      m_stable_name_counts;
  mutable size_t m_reported_stable_name_counts{0};

  // limits the output instruction size of any DexMethod to 2^n
  // 0 when limit is not present
  uint32_t m_instruction_size_bitwidth_limit;

  UnorderedSet<DexType*> m_no_devirtualize_annos;
  // global no optimizations annotations
  UnorderedSet<DexType*> m_no_optimizations_annos;
  // global no optimizations blocklist (type prefixes)
  UnorderedSet<std::string> m_no_optimizations_blocklist;
  // global pure methods
  UnorderedSet<DexMethodRef*> m_pure_methods;
  // names of fields that behave similar to final fields, i.e. written once
  // before use
  UnorderedSet<const DexString*> m_finalish_field_names;
  // min_sdk AndroidAPI
  int32_t m_min_sdk_api_level = 0;
  std::unique_ptr<api::AndroidSDK> m_android_min_sdk_api;
  // interdex class group based on betamap
  // 0 when no interdex grouping.
  size_t m_num_interdex_groups = 0;
  UnorderedMap<DexType*, size_t> m_cls_to_interdex_group;
  uint64_t m_interdex_groups_naming_epoch{0};

  bool m_recognize_coldstart_pct_marker{false};

  friend struct ClassPreloadTest;
};
