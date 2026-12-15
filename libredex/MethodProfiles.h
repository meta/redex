/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <string_view>

#include "BaselineProfileConfig.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "Timer.h"
#include "Trace.h"

struct MethodProfileOrderingConfig;

namespace method_profiles {

// These names (and their order) match the columns of the csv
enum : uint8_t {
  INDEX,
  NAME,
  APPEAR100,
  APPEAR_NUMBER,
  AVG_CALL,
  AVG_ORDER,
  AVG_RANK100,
  MIN_API_LEVEL,
};

enum ParsingMode {
  // NONE is the initial state. We haven't parsed a header yet
  NONE,
  MAIN,
  METADATA,
};

struct Stats {
  // The percentage of samples that this method appeared in. A parsed row of
  // its file's own interaction takes it from its appearance count (`appear#`)
  // and that file's trace count where the trace count is positive, `appear#`
  // is at most it, and `appear100` matches the legacy writer's text or reads
  // back as the current writer's float for them, since the legacy writer
  // prints only four decimals. A row that still reads 0 for a method that was
  // called is dropped.
  double appear_percent{0.0}; // appear100

  // Number of invocations of this method (averaged over all samples)
  double call_count{0.0}; // avg_call

  // Relative index when this method is first executed (averaged over all
  // samples)
  // * 0.0 means the beginning of the measured period
  // * 100.0 means the end of the measured period
  double order_percent{0.0}; // avg_rank100

  // The minimum API level that this method was observed running on
  int16_t min_api_level{0}; // min_api_level

  bool operator==(const Stats& other) const {
    return appear_percent == other.appear_percent &&
           call_count == other.call_count &&
           order_percent == other.order_percent &&
           min_api_level == other.min_api_level;
  }
};

using StatsMap = UnorderedMap<const DexMethodRef*, Stats>;
using AllInteractions = std::map<std::string, StatsMap>;
inline const std::string COLD_START = "ColdStart";

namespace detail {

// Whether `printed`, a decimal number, reads back as the float `value`.
// Exposed for testing.
bool reads_back_as(std::string_view printed, float value);

} // namespace detail

class MethodProfiles {
 public:
  MethodProfiles() {}

  void initialize(
      const std::vector<std::string>& csv_filenames,
      const std::vector<std::string>& baseline_profile_csv_filenames,
      const UnorderedMap<std::string, baseline_profiles::BaselineProfileConfig>&
          baseline_profile_configs);

  // For testing purposes.
  static MethodProfiles initialize(
      const std::string& interaction_id,
      UnorderedMap<const DexMethodRef*, Stats> data) {
    MethodProfiles ret{};
    ret.m_initialized = true;
    ret.m_method_stats[interaction_id] = std::move(data);
    return ret;
  }

  bool is_initialized() const { return m_initialized; }

  bool has_stats() const { return !m_method_stats.empty(); }

  size_t size() const {
    size_t sum{0};
    for (const auto& p : m_method_stats) {
      sum += p.second.size();
    }
    return sum;
  }

  size_t unresolved_size() const { return m_unresolved_lines.size(); }

  // Get the method profiles for some interaction id.
  // If no interactions are found by that interaction id, Return an empty map.
  const StatsMap& method_stats(const std::string& interaction_id) const;

  const StatsMap& method_stats_for_baseline_config(
      const std::string& interaction_id,
      const std::string& baseline_config_name) const;

  const AllInteractions& all_interactions() const { return m_method_stats; }

  std::optional<Stats> get_method_stat(const std::string& interaction_id,
                                       const DexMethodRef* m) const {
    const auto& stats = method_stats(interaction_id);
    auto it = stats.find(m);
    if (it == stats.end()) {
      return std::nullopt;
    }
    return it->second;
  }

  void set_method_stats(const std::string& interaction_id,
                        const DexMethodRef* m,
                        Stats stats);

  std::optional<uint32_t> get_interaction_count(
      const std::string& interaction_id) const;

  // Try to resolve previously unresolved lines
  void process_unresolved_lines();

  // Drops the unresolved lines of split methods, so methods created later by
  // method splitting are never matched to them by name. Split names such as
  // `get$split$hot_cold$0$2` give a position, not the code: the method with
  // that name in this build can hold different code from the profiled one.
  // Returns how many lines were dropped.
  size_t drop_unresolved_split_lines();

  struct ManualProfileLine {
    std::string current_line;
    std::string flags;
    std::vector<std::string> method_and_class;
    std::vector<std::string> config_names;
    std::string manual_filename;
  };

  UnorderedSet<dex_member_refs::MethodDescriptorTokens>
  get_unresolved_method_descriptor_tokens() const;

  // How much of the profile the given map actually resolved. Distinct from the
  // number of name matches the caller offered: a match only counts here if an
  // unresolved line was keyed on it.
  struct ResolutionStats {
    size_t lines_resolved{0};
    size_t rows_added{0};
    size_t baseline_lines_resolved{0};
    size_t baseline_rows_added{0};
  };

  ResolutionStats resolve_method_descriptor_tokens(
      const UnorderedMap<dex_member_refs::MethodDescriptorTokens,
                         std::vector<DexMethodRef*>>& map);

  // For each interaction in which `target` has no stats, give it stats merged
  // from those of `sources` that have some: the maximum appear_percent, the
  // summed call_count, and the minimum order_percent and min_api_level.
  // Interactions where `target` already has stats are left alone. Aggregation
  // uses DexSpec method order, independent of source order; repeated sources
  // contribute repeatedly. Returns the number of interactions given stats.
  // Touches only the main stats map, which method_stats_for_baseline_config
  // also reads.
  size_t derive_stats(DexMethod* target,
                      const std::vector<DexMethod*>& sources);

  // Fill missing rows in the main stats map for `callees` from their callers
  // in `scope`, using the same merge as derive_stats. Keep any existing row
  // for that interaction. A null callee fails an always-on assertion.
  // Count each invoke-static or invoke-direct already bound to a selected
  // definition. This API does not resolve method references or infer calls
  // through overrides or implicit calls such as class initialization.
  // Match measured rows first so a callee keeps its own and can use a caller's.
  // Process callers before callees outside cycles. Within a cycle, try each
  // method in deterministic graph order until no more rows are added. A row
  // keeps the stats from its first successful visit, not an estimate of
  // recursive calls. Return the number of rows added.
  size_t derive_stats_from_callers(const Scope& scope,
                                   const UnorderedSet<DexMethod*>& callees);

  // Replace `target`'s stats in every interaction with stats merged from
  // `sources` as derive_stats merges them, except that appear_percent is the
  // SUM of the sources' (not clamped, so it can exceed 100). An interaction in
  // which no source has stats loses `target`'s stats. Same source ordering and
  // multiplicity as derive_stats, and likewise only the main stats map.
  // Returns the number of interactions whose `target` stats changed.
  size_t substitute_stats(DexMethod* target,
                          const std::vector<DexMethod*>& sources);

 private:
  static AccumulatingTimer& get_process_unresolved_lines_timer();
  AllInteractions m_method_stats;
  AllInteractions m_baseline_profile_method_stats;
  std::map<std::string, AllInteractions*> m_baseline_manual_interactions;
  std::map<std::string, AllInteractions> m_manual_profile_interactions;
  // Resolution may fail because of renaming or generated methods. Store the
  // unresolved lines here (per interaction) so we can update after passes run
  // and change the names of methods
  struct ParsedMain {
    std::unique_ptr<std::string> line_interaction_id;
    std::unique_ptr<std::string> ref_str;
    std::optional<dex_member_refs::MethodDescriptorTokens> mdt;
    DexMethodRef* ref = nullptr;
    Stats stats;
  };
  std::vector<ParsedMain> m_unresolved_lines;
  std::vector<ParsedMain> m_baseline_profile_unresolved_lines;
  std::vector<ManualProfileLine> m_unresolved_manual_lines;
  UnorderedMap<std::string, UnorderedMap<std::string, DexMethodRef*>>
      m_baseline_profile_method_map;
  std::unordered_set<DexMethodRef*> m_parsed_manual_methods;
  ParsingMode m_mode{NONE};
  // A map from interaction ID to the number of times that interaction was
  // triggered. This can be used to compare relative prevalence of different
  // interactions.
  UnorderedMap<std::string, uint32_t> m_interaction_counts;
  // A map from column index to column header
  UnorderedMap<uint32_t, std::string> m_optional_columns;
  // The interaction id from the metadata at the top of the file
  std::string m_interaction_id;
  // The trace count the metadata line of the file being parsed gives its
  // interaction, `m_interaction_id`.
  std::optional<uint32_t> m_file_trace_count;
  // Rows of the main profiles that name a resolved method and were dropped
  // because their share of the traces is unknown.
  size_t m_rows_omitted{0};
  bool m_initialized{false};

  // Read a "simple" csv file (no quoted commas or extra spaces) and populate
  // m_method_stats
  bool parse_stats_file(const std::string& csv_filename,
                        bool baseline_profile_variant);

  const UnorderedMap<std::string, UnorderedMap<std::string, DexMethodRef*>>&
  get_baseline_profile_method_map(bool recompute);

  // Read a line of data (not a header)
  bool parse_line(const std::string& line, bool baseline_profile_variant);
  // Read a line from the main section of the aggregated stats file and record
  // its stats, or defer them until its method resolves. A row whose share of
  // the traces is unknown is dropped.
  bool parse_main(const std::string& line,
                  std::string* interaction_id,
                  bool baseline_profile_variant);
  std::optional<ParsedMain> parse_main_internal(std::string_view line);
  bool apply_main_internal_result(ParsedMain v,
                                  std::string* interaction_id,
                                  bool baseline_profile_variant);
  // Read a line of data from the metadata section (at the top of the file)
  bool parse_metadata(std::string_view line);

  // Parse the first line and make sure it matches our expectations
  bool parse_header(std::string_view line);

  void process_unresolved_lines(bool baseline_profile_variant);
  // The ref_str buffers of the lines that were resolved, for the caller to
  // erase once BOTH variants are done. The lines cannot be erased by the
  // variant itself: `map`'s keys are string_views into those very buffers.
  struct VariantResolution {
    UnorderedSet<std::string*> to_remove;
    size_t added{0};
  };
  VariantResolution resolve_method_descriptor_tokens(
      const UnorderedMap<dex_member_refs::MethodDescriptorTokens,
                         std::vector<DexMethodRef*>>& map,
      bool baseline_profile_variant);
  static void erase_resolved_lines(
      std::vector<ParsedMain>& unresolved_lines_ref,
      const UnorderedSet<std::string*>& to_remove);
};

// NOTE: Do not use this comparator directly in `std::sort` calls, as it is
// stateful. libstdc++ copies the comparator during sorting. Instead, use
// `std::ref` of a local instance.
class dexmethods_profiled_comparator {
  const MethodProfiles* m_method_profiles;
  const UnorderedSet<std::string>* m_allowlisted_substrings;
  UnorderedMap<DexMethod*, double> m_cache;
  double m_min_appear_percent;
  double m_second_min_appear_percent;
  std::vector<std::string> m_interactions;

  const DexMethod* m_coldstart_start_marker;
  const DexMethod* m_coldstart_end_marker;

  UnorderedMap<DexMethod*, size_t> m_initial_order;

  // The profiled method order is broken into sections, one section for each
  // interaction. Each section has a range of floating point numbers assigned to
  // it (RANGE_SIZE) and the sections are separated by RANGE_STRIDE (which must
  // be larger than RANGE_SIZE). Stride is larger than size so that there is no
  // overlap between regions.
  //
  // Lower sort_num values correspond to occurring earlier in the dex file
  static constexpr double RANGE_SIZE = 1.0;
  static constexpr double RANGE_STRIDE = 2.0;
  static constexpr double COLD_START_RANGE_BEGIN = 0.0;

  double get_method_sort_num_override(const DexMethod* method);
  double get_method_sort_num(const DexMethod* method);

 public:
  static constexpr double VERY_END = std::numeric_limits<double>::max();
  double get_overall_method_sort_num(const DexMethod* method);

  dexmethods_profiled_comparator(
      const std::vector<DexMethod*>& initial_order,
      const method_profiles::MethodProfiles* method_profiles,
      const MethodProfileOrderingConfig* config);

  // See class comment.
  dexmethods_profiled_comparator(const dexmethods_profiled_comparator&) =
      delete;
  dexmethods_profiled_comparator& operator=(
      const dexmethods_profiled_comparator&) = delete;

  bool operator()(DexMethod* a, DexMethod* b);
};

} // namespace method_profiles
