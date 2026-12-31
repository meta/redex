/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ConfigFiles.h"

#include <array>
#include <boost/algorithm/string.hpp>
#include <boost/filesystem.hpp>
#include <fstream>
#include <json/json.h>
#include <string>
#include <utility>
#include <vector>

#include "BaselineProfileConfig.h"
#include "ClassUtil.h"
#include "Debug.h"
#include "DexAnnotation.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "FrameworkApi.h"
#include "GlobalConfig.h"
#include "MethodProfiles.h"
#include "ProguardMap.h"
#include "RedexException.h"
#include "Show.h"
#include "StableClassKey.h"
#include "Timer.h"
#include "Trace.h"

using namespace std::string_literals;

std::string ConfigFiles::named_class(const std::string& name) {
  const auto* type = DexType::get_type(name);
  return type == nullptr ? name : type->str_copy();
}

namespace {

// Converts a row in any reader's form (a descriptor, or slash or dotted,
// `com.x.Feed#...`) to descriptor form, without checking that it is a stable
// name. Replacing `.` is safe because the 86 characters after `#` contain none.
std::string stable_name_descriptor(std::string_view row) {
  if (row.size() >= 2 && row.front() == 'L' && row.back() == ';') {
    return std::string(row);
  }
  std::string out = "L" + std::string(row) + ";";
  std::replace(out.begin(), out.end(), '.', '/');
  return out;
}

// Whether any string in `value` contains text with a stable name's suffix
// pattern (`text_contains_stable_name`).
bool json_contains_stable_name(const Json::Value& value) {
  if (value.isString()) {
    return stable_class_key::text_contains_stable_name(value.asString());
  }
  if (value.isArray() || value.isObject()) {
    for (const auto& element : value) {
      if (json_contains_stable_name(element)) {
        return true;
      }
    }
  }
  return false;
}

Json::Value read_class_lists_json(const std::string& path) {
  std::ifstream input(path);
  Json::Reader reader;
  Json::Value root;
  bool parsing_succeeded = reader.parse(input, root);
  always_assert_log(parsing_succeeded,
                    "Failed to parse class list json from file: %s\n%s",
                    path.c_str(), reader.getFormattedErrorMessages().c_str());
  return root;
}

// Look for a stable-name suffix pattern in decoded JSON string values. Return
// false if the file cannot be read or parsed; the class-list reader reports
// that error if a pass actually requests the lists.
bool json_file_contains_stable_name(const std::string& path) {
  if (path.empty()) {
    return false;
  }
  std::ifstream input(path);
  Json::Reader reader;
  Json::Value root;
  return reader.parse(input, root) && json_contains_stable_name(root);
}

// Take the maximum of each load count and the minimum last-modified count.
// Prefer the more recent known edit age. With change-time checks enabled,
// a nonpositive age makes the selector use the count instead. If either
// row has a nonpositive age and a count below 1, keep the combined age at
// 0 so that row's protection is not lost.
ConfigFiles::DeadClassLoadCounts more_alive(
    const ConfigFiles::DeadClassLoadCounts& a,
    const ConfigFiles::DeadClassLoadCounts& b) {
  ConfigFiles::DeadClassLoadCounts out;
  out.sampled = std::max(a.sampled, b.sampled);
  out.unsampled = std::max(a.unsampled, b.unsampled);
  out.beta_unsampled = std::max(a.beta_unsampled, b.beta_unsampled);
  out.last_modified_count =
      std::min(a.last_modified_count, b.last_modified_count);
  auto sa = a.seconds_since_last_modified;
  auto sb = b.seconds_since_last_modified;
  auto protected_by_count = [](const ConfigFiles::DeadClassLoadCounts& c) {
    return c.seconds_since_last_modified <= 0 && c.last_modified_count < 1;
  };
  if (protected_by_count(a) || protected_by_count(b)) {
    out.seconds_since_last_modified = 0;
  } else {
    out.seconds_since_last_modified =
        (sa > 0 && sb > 0) ? std::min(sa, sb) : std::max(sa, sb);
  }
  return out;
}

bool file_contains_stable_name(const std::string& path) {
  if (path.empty()) {
    return false;
  }
  std::ifstream input(path);
  for (std::string line; std::getline(input, line);) {
    if (stable_class_key::text_contains_stable_name(line)) {
      return true;
    }
  }
  return false;
}

} // namespace

using TypeSet = std::set<const DexType*, dextypes_comparator>;

namespace {

constexpr const char* CLASS_MARKER_DELIMITER = "DexEndMarker";
constexpr const char* COLD_START_20PCT_END = "LColdStart20PctEnd";
constexpr const char* COLD_START_1PCT_END = "LColdStart1PctEnd";

enum class ComplementBetamapMode {
  kDisabled,
  kAnon,
  kAll,
  // Like kAll, but only complements the betamap's 20% tier: classes below the
  // 20% appearance threshold are dropped instead of being spliced in before
  // COLD_START_1PCT_END.
  kAll20Pct,
};

ComplementBetamapMode parse_complement_betamap_mode(const std::string& mode) {
  if (mode.empty() || mode == "disabled") {
    return ComplementBetamapMode::kDisabled;
  }
  if (mode == "anon") {
    return ComplementBetamapMode::kAnon;
  }
  if (mode == "all") {
    return ComplementBetamapMode::kAll;
  }
  if (mode == "all-20pct") {
    return ComplementBetamapMode::kAll20Pct;
  }
  always_assert_log(
      false,
      "Unknown complement_betamap_with_method_profiles_symbols "
      "mode: %s. Expected \"disabled\", \"anon\", \"all\", or \"all-20pct\".",
      mode.c_str());
}

class StringTabSplitter {
 private:
  std::string_view m_line;
  std::string_view::size_type m_start{0};
  std::string_view::size_type m_end;

  std::string_view::size_type get_end() const {
    auto end = m_line.find('\t', m_start);
    return end == std::string::npos ? m_line.size() : end;
  }

 public:
  explicit StringTabSplitter(std::string_view line)
      : m_line(line), m_end(get_end()) {}

  std::string_view get() const {
    return m_line.substr(m_start, m_end - m_start);
  }

  bool next() {
    if (m_end == m_line.size()) {
      return false;
    }
    always_assert(m_line[m_end] == '\t');
    m_start = m_end + 1;
    m_end = get_end();
    return true;
  }
};

void from_chars(std::string_view s, int64_t* res) {
  if (s.empty()) {
    return; // keep default value
  }
  std::string copy(s);
  char* endptr = nullptr;
  *res = strtol(copy.data(), &endptr, 10);
  if (endptr != copy.data() + copy.size()) {
    // Non-numeric value (e.g. "null" from Hive NULL serialization).
    // Treat as missing data and keep the struct default.
    fprintf(stderr,
            "[warning] dead_class_list: non-numeric value \"%s\", "
            "treating as default\n",
            copy.c_str());
    return;
  }
}

// Strip surrounding double quotes from a string_view, if present.
std::string_view unquote(std::string_view s) {
  if (s.size() >= 2 && s.front() == '"' && s.back() == '"') {
    s.remove_prefix(1);
    s.remove_suffix(1);
  }
  return s;
}
} // namespace

ConfigFiles::ConfigFiles(const Json::Value& config, std::string outdir)
    : m_json(config),
      outdir(std::move(outdir)),
      m_global_config(
          std::make_unique<GlobalConfig>(GlobalConfig::default_registry())),
      m_proguard_map(
          new ProguardMap(config.get("proguard_map", "").asString(),
                          config.get("use_new_rename_map", 0).asBool())),
      m_coldstart_methods_filename(
          config.get("coldstart_methods_file", "").asString()),
      m_preprocessed_baseline_profile_directory(
          config.get("preprocessed_baseline_profile_directory", "").asString()),
      m_printseeds(config.get("printseeds", "").asString()),
      m_method_profiles(new method_profiles::MethodProfiles()) {

  m_coldstart_class_filename = config.get("coldstart_classes", "").asString();
  if (m_coldstart_class_filename.empty()) {
    m_coldstart_class_filename =
        config.get("default_coldstart_classes", "").asString();
  }

  m_class_frequency_filename = config.get("class_frequencies", "").asString();
  if (m_class_frequency_filename.empty()) {
    m_class_frequency_filename =
        config.get("default_class_frequencies", "").asString();
  }

  uint32_t instruction_size_bitwidth_limit =
      config.get("instruction_size_bitwidth_limit", 0).asUInt();
  always_assert_log(
      instruction_size_bitwidth_limit < 32,
      "instruction_size_bitwidth_limit must be between 0 and 31, actual: %u\n",
      instruction_size_bitwidth_limit);
  m_instruction_size_bitwidth_limit = instruction_size_bitwidth_limit;

  m_recognize_coldstart_pct_marker =
      config.get("recognize_betamap_coldstart_pct_marker", false).asBool();

  m_baseline_profile_config_file_name =
      config.get("baseline_profile_config", "").asString();
  if (!m_baseline_profile_config_file_name.empty()) {
    m_baseline_profile_config_file_name += "/baseline_profile_configs.json";
  }
}

ConfigFiles::ConfigFiles(const Json::Value& config) : ConfigFiles(config, "") {}

ConfigFiles::~ConfigFiles() {
  // Here so that we can use `unique_ptr` to hide full class defs in the header.
}

/**
 * This function relies on the g_redex.
 */
const UnorderedSet<DexType*>& ConfigFiles::get_no_optimizations_annos() {
  if (m_no_optimizations_annos.empty()) {
    Json::Value no_optimizations_anno;
    m_json.get("no_optimizations_annotations", Json::nullValue,
               no_optimizations_anno);
    if (!no_optimizations_anno.empty()) {
      for (auto const& config_anno_name : no_optimizations_anno) {
        std::string anno_name = config_anno_name.asString();
        DexType* anno = DexType::get_type(anno_name);
        if (anno != nullptr) {
          m_no_optimizations_annos.insert(anno);
        }
      }
    }
  }
  return m_no_optimizations_annos;
}

const UnorderedSet<std::string>& ConfigFiles::get_no_optimizations_blocklist() {
  if (m_no_optimizations_blocklist.empty()) {
    Json::Value no_optimizations_blocklist;
    m_json.get("no_optimizations_blocklist", Json::nullValue,
               no_optimizations_blocklist);
    if (!no_optimizations_blocklist.empty()) {
      for (auto const& name : no_optimizations_blocklist) {
        m_no_optimizations_blocklist.insert(name.asString());
      }
    }
  }
  return m_no_optimizations_blocklist;
}

/**
 * This function relies on the g_redex.
 */
const UnorderedSet<DexMethodRef*>& ConfigFiles::get_pure_methods() {
  if (m_pure_methods.empty()) {
    Json::Value pure_methods;
    m_json.get("pure_methods", Json::nullValue, pure_methods);
    if (!pure_methods.empty()) {
      for (auto const& method_name : pure_methods) {
        std::string name = method_name.asString();
        DexMethodRef* method = DexMethod::get_method(name);
        if (method != nullptr) {
          m_pure_methods.insert(method);
        }
      }
    }
  }
  return m_pure_methods;
}

/**
 * This function relies on the g_redex.
 */
const UnorderedSet<const DexString*>& ConfigFiles::get_finalish_field_names() {
  if (m_finalish_field_names.empty()) {
    Json::Value finalish_field_names;
    m_json.get("finalish_field_names", Json::nullValue, finalish_field_names);
    if (!finalish_field_names.empty()) {
      for (auto const& field_name : finalish_field_names) {
        std::string name = field_name.asString();
        const auto* str = DexString::make_string(name);
        if (str != nullptr) {
          m_finalish_field_names.insert(str);
        }
      }
    }
  }
  return m_finalish_field_names;
}

/**
 * This function relies on the g_redex.
 */

const UnorderedSet<DexType*>& ConfigFiles::get_do_not_devirt_anon() {
  if (m_no_devirtualize_annos.empty()) {
    std::vector<std::string> no_devirtualize_anno_names;
    m_json.get("no_devirtualize_annos", {}, no_devirtualize_anno_names);
    if (!no_devirtualize_anno_names.empty()) {
      for (auto& name : no_devirtualize_anno_names) {
        auto* typ = DexType::get_type(name);
        if (typ != nullptr) {
          m_no_devirtualize_annos.insert(typ);
        }
      }
    }
  }
  return m_no_devirtualize_annos;
}

ConfigFiles::ResolvedFrequencies ConfigFiles::load_class_frequencies() {
  ResolvedFrequencies result;
  if (m_class_frequency_filename.empty()) {
    return result;
  }
  Timer t("loading class frequencies");
  std::ifstream input(m_class_frequency_filename, std::ios_base::in);

  auto& class_freq_map = result.named;
  // Every stable-name row in file order, and the frequencies of each distinct
  // one: of two rows with the same text, the later one wins, as for names.
  std::vector<std::string> stable_rows;
  UnorderedMap<std::string, std::vector<uint8_t>> stable_freqs;

  std::string line;
  std::getline(input, line);
  // line containing all interactions
  boost::trim(line);
  boost::split(m_interactions, line, boost::is_any_of(" "));

  while (std::getline(input, line)) {
    // each line follows the format
    // class_name,0 0 0 0 0
    auto comma = line.find(',');

    std::vector<std::string> frequencies;
    boost::split(frequencies, line.substr(comma + 1, line.length()),
                 boost::is_any_of(" "));
    std::vector<uint8_t> int_frequencies(frequencies.size());
    std::transform(frequencies.begin(), frequencies.end(),
                   int_frequencies.begin(),
                   [](const std::string& val) { return std::stoi(val); });

    auto class_name = line.substr(0, comma);
    ++result.rows;
    // A row is a stable-name row exactly when `is_stable_name_row` accepts its
    // class field; any other row, including one that merely looks like a
    // stable name, names a class.
    if (is_stable_name_row(class_name)) {
      auto row = stable_name_descriptor(class_name);
      stable_freqs[row] = std::move(int_frequencies);
      stable_rows.push_back(std::move(row));
      continue;
    }
    const auto* name = DexString::make_string(class_name);
    class_freq_map[name] = std::move(int_frequencies);
  }
  if (!stable_rows.empty()) {
    auto resolutions =
        resolve_stable_names("class_frequencies", stable_rows,
                             stable_class_key::ResolveMode::ALL_STEPS);
    for (const auto& [row, freqs] : UnorderedIterable(stable_freqs)) {
      const auto& classes = resolutions.at(row).classes;
      if (!classes.empty()) {
        result.stable.emplace_back(classes, freqs);
      }
    }
  }
  return result;
}

const UnorderedMap<const DexString*, std::vector<uint8_t>>&
ConfigFiles::get_class_frequencies() {
  if (!m_class_frequencies) {
    m_class_frequencies = load_class_frequencies();
  }
  auto& f = *m_class_frequencies;
  if (f.stable.empty()) {
    return f.named;
  }
  auto epoch = stable_class_key::naming_epoch();
  if (f.materialized && f.naming_epoch == epoch) {
    return f.by_name;
  }
  // Several distinct rows can reach one name (a name row and a stable-name row
  // of one class, or stable-name rows of classes merged into one): it takes the
  // element-wise maximum, in any order. A name row keeps its name; a
  // stable-name row counts for the name its classes have now.
  f.by_name.clear();
  auto add = [&f](const DexString* name, const std::vector<uint8_t>& freqs) {
    auto& entry = f.by_name[name];
    if (entry.size() < freqs.size()) {
      entry.resize(freqs.size(), 0);
    }
    for (size_t i = 0; i < freqs.size(); ++i) {
      entry[i] = std::max(entry[i], freqs[i]);
    }
  };
  for (const auto& [name, freqs] : UnorderedIterable(f.named)) {
    add(name, freqs);
  }
  for (const auto& [classes, freqs] : f.stable) {
    for (const auto* cls : classes) {
      add(current_type(cls)->get_name(), freqs);
    }
  }
  f.materialized = true;
  f.naming_epoch = epoch;
  return f.by_name;
}

size_t ConfigFiles::get_class_frequency_row_count() {
  if (!m_class_frequencies) {
    m_class_frequencies = load_class_frequencies();
  }
  return m_class_frequencies->rows;
}

const std::vector<std::string>& ConfigFiles::get_interactions() {
  if (!m_class_frequencies) {
    m_class_frequencies = load_class_frequencies();
  }
  return m_interactions;
}

/**
 * Read an interdex list file and return as a vector of appropriately-formatted
 * classname strings.
 */
ConfigFiles::ResolvedList ConfigFiles::load_coldstart_classes() {
  if (m_coldstart_class_filename.empty()) {
    return ResolvedList::of_names({});
  }

  static constexpr std::string_view kClassTail = ".class";
  static constexpr size_t lentail = kClassTail.size();

  ResolvedList result;
  auto& coldstart_classes = result.rows;

  std::ifstream input(m_coldstart_class_filename);
  always_assert_type_log(input, RedexError::INVALID_BETAMAP,
                         "Cannot open <coldstart_classes> file, path is %s",
                         m_coldstart_class_filename.c_str());

  auto validate_class_spec =
      [](std::string_view class_spec) -> std::pair<bool, size_t> {
    if (lentail >= class_spec.size()) {
      return {false, static_cast<size_t>(-1)};
    }

    auto pos_tail = class_spec.size() - lentail;

    if (class_spec.compare(pos_tail, lentail, kClassTail) != 0) {
      return {false, static_cast<size_t>(-1)};
    }

    return {true, pos_tail};
  };

  // Inject MethodProfile coldstart classes
  const auto& coldstart_stats =
      get_method_profiles().method_stats(method_profiles::COLD_START);
  auto complement_mode_str = get_json_config().get(
      "complement_betamap_with_method_profiles_symbols", std::string(""));
  auto complement_mode = parse_complement_betamap_mode(complement_mode_str);
  TRACE(CF, 1, "complement_betamap mode: \"%s\"", complement_mode_str.c_str());
  bool add_method_profiles_symbols =
      complement_mode != ComplementBetamapMode::kDisabled &&
      !coldstart_stats.empty();
  TypeSet coldstart_20pct_classes;
  TypeSet coldstart_1pct_classes;
  TypeSet non_anon_classes;
  if (add_method_profiles_symbols) {
    always_assert(!coldstart_stats.empty());
    for (const auto& meth_stats : UnorderedIterable(coldstart_stats)) {
      const DexMethodRef* method = meth_stats.first;

      const auto* clz = type_class(method->get_class());
      if (clz == nullptr) {
        TRACE(CF, 2, "Skipping method from class not in scope: %s",
              method->get_class()->c_str());
        continue;
      }
      if (complement_mode == ComplementBetamapMode::kAnon &&
          !klass::maybe_anonymous_class(clz)) {
        continue;
      }
      if (!klass::maybe_anonymous_class(clz)) {
        non_anon_classes.insert(method->get_class());
      }

      if (meth_stats.second.appear_percent >= 20.0) {
        coldstart_20pct_classes.insert(method->get_class());
      } else if (complement_mode != ComplementBetamapMode::kAll20Pct &&
                 meth_stats.second.appear_percent >= 1.0) {
        coldstart_1pct_classes.insert(method->get_class());
      }
    }

    TRACE(CF, 1, "coldstart class: 20 pct %zu", coldstart_20pct_classes.size());
    TRACE(CF, 1, "coldstart class: 1 pct %zu", coldstart_1pct_classes.size());
    TRACE(CF, 1, "coldstart class: non-anon %zu", non_anon_classes.size());
  }

  std::vector<std::string> specs;
  std::vector<std::string> stable_rows;
  std::string clzname;
  while (input >> clzname) {
    auto [valid_class_spec, pos_tail] = validate_class_spec(clzname);
    always_assert_type_log(
        valid_class_spec, RedexError::INVALID_BETAMAP,
        "Invalid class entry '%s' in <coldstart_classes> file '%s'; "
        "expected a class name ending in .class",
        clzname.c_str(), m_coldstart_class_filename.c_str());
    clzname.replace(pos_tail, lentail, ";");
    clzname.insert(0, 1, 'L');
    // A row is a stable-name row exactly when `is_stable_name_row` accepts
    // it; any other row, including one that merely looks like a stable name,
    // names a class.
    if (is_stable_name_row(clzname)) {
      stable_rows.push_back(clzname);
    }
    specs.push_back(std::move(clzname));
  }
  std::map<std::string, stable_class_key::Resolution> resolutions;
  if (!stable_rows.empty()) {
    resolutions = resolve_stable_names(
        "betamap", stable_rows, stable_class_key::ResolveMode::ALL_STEPS);
  }

  // Dedup anonymous classes
  auto dedup = [&](const std::string& name) {
    if (!add_method_profiles_symbols) {
      return;
    }
    auto* type = DexType::get_type(name);
    if (type != nullptr) {
      if (coldstart_20pct_classes.count(type) != 0u) {
        coldstart_20pct_classes.erase(type);
      } else if (coldstart_1pct_classes.count(type) != 0u) {
        coldstart_1pct_classes.erase(type);
      }
    }
  };
  for (auto& spec : specs) {
    if (!is_stable_name_row(spec)) {
      auto name = m_proguard_map->translate_class(spec);
      dedup(name);
      coldstart_classes.push_back({std::move(name), {}, false});
      continue;
    }
    const auto& classes = resolutions.at(spec).classes;
    for (const auto* cls : classes) {
      dedup(current_name(cls));
    }
    coldstart_classes.push_back({std::move(spec), classes, true});
    result.has_stable = true;
  }

  if (add_method_profiles_symbols) {
    TRACE(CF, 1, "coldstart class: 20 pct %zu", coldstart_20pct_classes.size());
    TRACE(CF, 1, "coldstart class: 1 pct %zu", coldstart_1pct_classes.size());

    if (traceEnabled(CF, 3)) {
      for (const auto* type : coldstart_20pct_classes) {
        auto* appended_cls = type_class(type);
        TRACE(CF, 3, "coldstart appended 20pct %s: %s",
              (appended_cls && klass::maybe_anonymous_class(appended_cls))
                  ? "anon"
                  : "general",
              type->c_str());
      }
      for (const auto* type : coldstart_1pct_classes) {
        auto* appended_cls = type_class(type);
        TRACE(CF, 3, "coldstart appended 1pct %s: %s",
              (appended_cls && klass::maybe_anonymous_class(appended_cls))
                  ? "anon"
                  : "general",
              type->c_str());
      }
    }

    std::vector<ListRow> coldstart_classes_with_method_profile_symbols;
    coldstart_classes_with_method_profile_symbols.reserve(
        coldstart_classes.size() + coldstart_20pct_classes.size() +
        coldstart_1pct_classes.size());

    for (auto& row : coldstart_classes) {
      const auto& cls_name = row.name;
      if (!row.stable &&
          cls_name.find(COLD_START_20PCT_END) != std::string::npos) {
        for (const auto* type : coldstart_20pct_classes) {
          coldstart_classes_with_method_profile_symbols.push_back(
              {type->str_copy(), {}, false});
        }
      } else if (!row.stable &&
                 cls_name.find(COLD_START_1PCT_END) != std::string::npos) {
        for (const auto* type : coldstart_1pct_classes) {
          coldstart_classes_with_method_profile_symbols.push_back(
              {type->str_copy(), {}, false});
        }
      }

      coldstart_classes_with_method_profile_symbols.push_back(std::move(row));
    }

    // Finally swap the coldstart_classes.
    coldstart_classes =
        std::move(coldstart_classes_with_method_profile_symbols);
  }

  return result;
}

/**
 * Read a method ordering file for coldstart and return as a vector of
 * appropriately-formatted methodname strings.
 */
std::vector<std::string> ConfigFiles::load_coldstart_methods() {
  if (m_coldstart_methods_filename.empty()) {
    return {};
  }
  std::vector<std::string> coldstart_methods;
  std::ifstream input(m_coldstart_methods_filename);
  if (!input) {
    throw RedexException(
        RedexError::INTERNAL_ERROR,
        "[error] Cannot open <coldstart_meth_ordering> file, path is "s +
            m_coldstart_methods_filename);
  }

  std::string method;
  while (input >> method) {
    coldstart_methods.emplace_back(method);
  }
  return coldstart_methods;
}

std::string ConfigFiles::get_preprocessed_baseline_profile_file(
    const std::string& config_name) const {
  return m_preprocessed_baseline_profile_directory + "/" + config_name +
         "-baseline-profile.txt";
}

/**
 * Read a map of {list_name : class_list} from json
 */
UnorderedMap<std::string, ConfigFiles::ResolvedList>
ConfigFiles::load_class_lists() {
  UnorderedMap<std::string, ResolvedList> lists;
  std::string class_lists_filename;
  this->m_json.get("class_lists", "", class_lists_filename);

  if (class_lists_filename.empty()) {
    return lists;
  }

  // `secondary_dex_head.list` is the betamap's rows as they are when the lists
  // are loaded; a list of that name in the file is ignored. Its stable-name
  // rows follow later merges and renames, but a later
  // `update_coldstart_classes` does not replace it. Without a class-lists file
  // there is no such list.
  static constexpr const char* BETAMAP_LIST = "secondary_dex_head.list";
  auto root = read_class_lists_json(class_lists_filename);
  for (Json::ValueIterator it = root.begin(); it != root.end(); ++it) {
    auto list_name = it.key().asString();
    if (list_name == BETAMAP_LIST) {
      continue;
    }
    std::vector<std::string> entries;
    Json::Value current_list = *it;
    for (Json::ValueIterator list_it = current_list.begin();
         list_it != current_list.end();
         ++list_it) {
      entries.push_back((*list_it).asString());
    }
    // Treat an empty list in the file as absent, like a list the file does not
    // name.
    if (entries.empty()) {
      continue;
    }
    lists[list_name] =
        resolve_list("class_lists." + list_name, std::move(entries));
  }

  get_coldstart_classes();
  lists[BETAMAP_LIST] = *m_coldstart;

  return lists;
}

const UnorderedMap<std::string, ConfigFiles::DeadClassLoadCounts>&
ConfigFiles::get_dead_class_list() {
  build_dead_class_list();
  return m_dead_classes;
}

const HalfnosisBlockList& ConfigFiles::get_halfnosis_block_list() {
  build_halfnosis_block_list();
  return m_halfnosis_block_list;
}

bool ConfigFiles::is_relocated_class(std::string_view name) const {
  return name.ends_with(CLASS_SPLITTING_RELOCATED_SUFFIX);
}

void ConfigFiles::build_dead_class_list() {
  if (!m_dead_class_list_attempted) {
    m_dead_class_list_attempted = true;
    std::string dead_class_list_filename;
    this->m_json.get("dead_class_list", "", dead_class_list_filename);
    if (!dead_class_list_filename.empty()) {
      std::vector<std::pair<std::string, DeadClassLoadCounts>> stable_rows;
      std::ifstream input(dead_class_list_filename);
      if (!input) {
        fprintf(stderr,
                "[error] Cannot open <dead_class_list> file, path is %s\n",
                dead_class_list_filename.c_str());
        exit(EXIT_FAILURE);
      }
      for (std::string line; std::getline(input, line);) {
        // trim trailing whitespace
        line.erase(std::find_if(line.rbegin(), line.rend(),
                                [](auto c) { return c > ' '; })
                       .base(),
                   line.end());
        DeadClassLoadCounts load_counts;
        StringTabSplitter splitter(line);
        std::string_view classname = unquote(splitter.get());
        const uint32_t k_num_remaining_columns = 5;
        std::array<int64_t*, k_num_remaining_columns> columns = {
            &load_counts.sampled, &load_counts.unsampled,
            &load_counts.beta_unsampled, &load_counts.last_modified_count,
            &load_counts.seconds_since_last_modified};
        for (uint32_t i = 0; splitter.next() && i < k_num_remaining_columns;
             i++) {
          from_chars(splitter.get(), columns[i]);
        }

        // Skip a row whose class field ends in `$relocated`, the suffix class
        // splitting gives the classes it creates; a stable name with that
        // suffix appended is skipped too. A stable name itself ends in its 86
        // characters, so the stable-name row of an input class such as
        // `Outer$1$relocated` is still used.
        if (is_relocated_class(classname)) {
          continue;
        }
        std::string converted;
        converted.reserve(classname.size() + 2);
        converted.append(1, 'L');
        converted.append(classname);
        converted.append(1, ';');
        std::replace(converted.begin(), converted.end(), '.', '/');
        // A row is a stable-name row exactly when `is_stable_name_row` accepts
        // its whole class field in this form; any other row, including one
        // that merely looks like a stable name, names a class.
        if (is_stable_name_row(converted)) {
          stable_rows.emplace_back(std::move(converted), load_counts);
          continue;
        }
        // Key by the class's current name, which an earlier name of a renamed
        // class also finds (`named_class`).
        auto translated = m_proguard_map->translate_class(converted);
        auto [entry, inserted] = m_dead_class_name_rows.emplace(
            named_class(translated), load_counts);
        // Two rows of one class, by the same name or by an earlier and the
        // current name: combine them field by field (`more_alive`).
        if (!inserted) {
          entry->second = more_alive(entry->second, load_counts);
        }
      }
      if (!stable_rows.empty()) {
        std::vector<std::string> rows;
        rows.reserve(stable_rows.size());
        for (const auto& [row, _] : stable_rows) {
          rows.push_back(row);
        }
        auto resolutions = resolve_stable_names(
            "dead_class_list", rows, stable_class_key::ResolveMode::EXACT_ONLY);
        for (auto& [row, load_counts] : stable_rows) {
          m_dead_class_stable_rows.emplace_back(resolutions.at(row).classes,
                                                load_counts);
        }
      }
    }
  }
  // Build entries from the saved rows under current names. If the file has
  // stable-name rows, refresh on the next lookup after a rename or recorded
  // merge; do not reread the file or resolve its stable names again.
  auto epoch = stable_class_key::naming_epoch();
  if (m_dead_classes_materialized && (m_dead_class_stable_rows.empty() ||
                                      m_dead_classes_naming_epoch == epoch)) {
    return;
  }
  // Key each name row by its class's current name (`named_class`), so that a
  // class renamed since the read keeps one entry.
  m_dead_classes.clear();
  for (const auto& [name, counts] : UnorderedIterable(m_dead_class_name_rows)) {
    auto [entry, inserted] = m_dead_classes.emplace(named_class(name), counts);
    if (!inserted) {
      entry->second = more_alive(entry->second, counts);
    }
  }
  // A low count for the wrong class could move frequently used code out of
  // the startup dexes. Update existing entries for exact matches and their
  // recorded survivors with `more_alive`. Create a new entry only for one
  // exact match with no recorded merge in either direction. Per-entry load
  // counts cannot fall, but percentage rankings can still change.
  for (const auto& [classes, load_counts] : m_dead_class_stable_rows) {
    bool has_entry = false;
    for (const auto* cls : classes) {
      const std::array<const DexType*, 2> types{
          cls->get_type(), stable_class_key::merger_of(cls)};
      for (const auto* type : types) {
        auto entry = type == nullptr ? m_dead_classes.end()
                                     : m_dead_classes.find(type->str_copy());
        if (entry != m_dead_classes.end()) {
          entry->second = more_alive(entry->second, load_counts);
          has_entry = true;
        }
      }
    }
    if (has_entry || classes.size() != 1 ||
        stable_class_key::merger_of(classes[0]) != nullptr ||
        !stable_class_key::merged_members(classes[0]->get_type()).empty()) {
      continue;
    }
    m_dead_classes.emplace(classes[0]->get_name()->str_copy(), load_counts);
  }
  m_dead_classes_materialized = true;
  m_dead_classes_naming_epoch = epoch;
}

void ConfigFiles::build_halfnosis_block_list() {
  if (!m_halfnosis_block_list_attempted) {
    m_halfnosis_block_list_attempted = true;
    std::string halfnosis_block_list_filename;
    this->m_json.get("halfnosis_block_list", "", halfnosis_block_list_filename);
    if (!halfnosis_block_list_filename.empty()) {
      std::vector<std::string> stable_rows;
      std::ifstream input(halfnosis_block_list_filename);
      if (!input) {
        fprintf(stderr,
                "[error] Cannot open <halfnosis_block_list> file, path is %s\n",
                halfnosis_block_list_filename.c_str());
        exit(EXIT_FAILURE);
      }
      for (std::string line; std::getline(input, line);) {
        // trim trailing whitespace
        line.erase(std::find_if(line.rbegin(), line.rend(),
                                [](auto c) { return c > ' '; })
                       .base(),
                   line.end());
        // A complete stable name uses exact lookup. Everything else is a
        // literal prefix, including comment-looking text and the empty string.
        if (is_stable_name_row(line)) {
          stable_rows.push_back(stable_name_descriptor(line));
          continue;
        }
        m_halfnosis_block_list.prefixes.push_back(line);
      }
      if (!stable_rows.empty()) {
        // When twins share the exact match, block them all rather than guess
        // which one the entry means: blocking only keeps a class in place.
        auto resolutions =
            resolve_stable_names("halfnosis_block_list", stable_rows,
                                 stable_class_key::ResolveMode::EXACT_ONLY);
        for (const auto& [_, res] : resolutions) {
          m_halfnosis_block_list.classes.insert(res.classes.begin(),
                                                res.classes.end());
        }
      }
    }
  }
}

bool HalfnosisBlockList::is_blocked(const DexClass* cls) const {
  if (classes.contains(cls)) {
    return true;
  }
  // Name entries are source names: match the deobfuscated name, which survives
  // renames, or the current name when there is none.
  if (is_blocked_by_prefix(show_deobfuscated(cls))) {
    return true;
  }
  // A class that absorbed a class blocked by either kind of entry is blocked
  // too. Read merges at lookup time, so merges made after the list was read
  // count.
  for (const auto* member : stable_class_key::merged_members(cls->get_type())) {
    if (classes.contains(member) ||
        is_blocked_by_prefix(show_deobfuscated(member))) {
      return true;
    }
  }
  return false;
}

bool HalfnosisBlockList::is_blocked(const std::string& internal_name) const {
  // If the descriptor still resolves, check the class and its recorded merge
  // inputs. Otherwise only the supplied name can be checked.
  const auto* type = DexType::get_type(internal_name);
  const auto* named = type == nullptr ? nullptr : type_class(type);
  if (named != nullptr) {
    return is_blocked(named);
  }
  // This descriptor did not resolve to a class definition. It may still be
  // the source descriptor of a blocked input class or its recorded survivor,
  // for example when deobfuscated-name links are disabled. Check those
  // descriptors before trying the ordinary dotted prefixes.
  auto has_source_name = [&internal_name](const DexClass* cls) {
    return cls != nullptr && show_deobfuscated(cls) == internal_name;
  };
  if (unordered_any_of(classes, [&](const DexClass* cls) {
        const auto* merger = stable_class_key::merger_of(cls);
        return has_source_name(cls) ||
               (merger != nullptr && has_source_name(type_class(merger)));
      })) {
    return true;
  }
  return is_blocked_by_prefix(internal_name);
}

bool HalfnosisBlockList::is_blocked_by_prefix(
    const std::string& internal_name) const {
  for (const auto& blocker : prefixes) {
    // The internal name is 2 chars longer than the external name: L and ;.
    if (blocker.length() + 2 <= internal_name.length()) {
      auto external_name = java_names::internal_to_external(internal_name);
      if (external_name.compare(0, blocker.length(), blocker) == 0) {
        return true;
      }
    }
  }
  return false;
}

const method_profiles::MethodProfiles& ConfigFiles::get_method_profiles()
    const {
  always_assert_log(m_method_profiles->is_initialized(),
                    "Cannot initialize method stats in a const function.");
  return *m_method_profiles;
}

void ConfigFiles::ensure_agg_method_stats_loaded() {
  if (m_method_profiles->is_initialized()) {
    return;
  }
  std::vector<std::string> csv_filenames;
  get_json_config().get("agg_method_stats_files", {}, csv_filenames);
  std::vector<std::string> baseline_profile_csv_filenames;
  get_json_config().get("baseline_profile_agg_method_stats_files", {},
                        baseline_profile_csv_filenames);
  if (csv_filenames.empty() && baseline_profile_csv_filenames.empty() &&
      !baseline_profiles_has_manual_profiles()) {
    return;
  }
  m_method_profiles->initialize(csv_filenames, baseline_profile_csv_filenames,
                                get_baseline_profile_configs());
  bool ignore_split_methods = false;
  get_json_config().get("agg_method_stats_ignore_split_methods", false,
                        ignore_split_methods);
  if (ignore_split_methods) {
    auto dropped = m_method_profiles->drop_unresolved_split_lines();
    TRACE(METH_PROF, 1,
          "Dropped %zu unresolved method profile lines of split "
          "methods",
          dropped);
  }
}

bool ConfigFiles::get_did_use_bzl_baseline_profile_config() {
  return !m_baseline_profile_config_file_name.empty();
}

void ConfigFiles::init_baseline_profile_configs() {
  Json::Value baseline_profile_config_list_json;
  if (!m_baseline_profile_config_file_name.empty()) {
    std::ifstream input(m_baseline_profile_config_file_name);
    Json::Reader reader;
    bool parsing_succeeded =
        reader.parse(input, baseline_profile_config_list_json);
    always_assert_log(parsing_succeeded,
                      "Failed to parse class list json from file: %s\n%s",
                      m_baseline_profile_config_file_name.c_str(),
                      reader.getFormattedErrorMessages().c_str());
  } else {
    get_json_config().get("baseline_profile", {},
                          baseline_profile_config_list_json);
  }

  UnorderedMap<std::string, baseline_profiles::BaselineProfileConfig>
      baseline_profile_config_list;

  // Make sure that if list is not empty, it has a default config
  always_assert(baseline_profile_config_list_json.empty() ||
                baseline_profile_config_list_json.isMember(std::string(
                    baseline_profiles::DEFAULT_BASELINE_PROFILE_CONFIG_NAME)));
  for (auto it = baseline_profile_config_list_json.begin();
       it != baseline_profile_config_list_json.end();
       ++it) {
    std::string config_name = it.memberName();
    const auto& baseline_profile_config_jw = JsonWrapper(*it);
    auto current_baseline_profile_config =
        baseline_profiles::BaselineProfileConfig();
    baseline_profile_config_jw.get(
        "oxygen_modules", false,
        current_baseline_profile_config.options.oxygen_modules);
    baseline_profile_config_jw.get(
        "strip_classes", false,
        current_baseline_profile_config.options.strip_classes);
    baseline_profile_config_jw.get(
        "transitively_close_classes", true,
        current_baseline_profile_config.options.transitively_close_classes);
    baseline_profile_config_jw.get(
        "use_redex_generated_profile", false,
        current_baseline_profile_config.options.use_redex_generated_profile);
    baseline_profile_config_jw.get("use_final_redex_generated_profile", true,
                                   current_baseline_profile_config.options
                                       .use_final_redex_generated_profile);
    baseline_profile_config_jw.get("include_betamap_20pct_coldstart", true,
                                   current_baseline_profile_config.options
                                       .include_betamap_20pct_coldstart);
    baseline_profile_config_jw.get(
        "betamap_include_coldstart_1pct", false,
        current_baseline_profile_config.options.betamap_include_coldstart_1pct);
    Json::Value deepdata_interactions_json;
    baseline_profile_config_jw.get(
        "include_all_startup_classes", false,
        current_baseline_profile_config.options.include_all_startup_classes);
    baseline_profile_config_jw.get("deep_data_interaction_config", {},
                                   deepdata_interactions_json);
    for (auto interaction_it = deepdata_interactions_json.begin();
         interaction_it != deepdata_interactions_json.end();
         ++interaction_it) {
      std::string key = interaction_it.memberName();

      const auto& interaction_id = key;

      current_baseline_profile_config.interaction_configs[interaction_id] = {};

      auto& bpi_config =
          current_baseline_profile_config.interaction_configs[interaction_id];

      const auto& bpi_config_jw = JsonWrapper(*interaction_it);

      bpi_config_jw.get("call_threshold", 1, bpi_config.call_threshold);
      bpi_config_jw.get("classes", true, bpi_config.classes);
      bpi_config_jw.get("post_startup", true, bpi_config.post_startup);
      bpi_config_jw.get("startup", false, bpi_config.startup);
      bpi_config_jw.get("threshold", 80, bpi_config.threshold);
      always_assert(bpi_config_jw.contains("name"));
      std::string name = bpi_config_jw.get("name", std::string());

      current_baseline_profile_config.interactions.emplace_back(
          interaction_id, std::move(name));
    }
    Json::Value harvest_config_json;
    baseline_profile_config_jw.get("harvest_config", {}, harvest_config_json);
    current_baseline_profile_config.harvest_config.load_from_json(
        harvest_config_json);

    baseline_profile_config_jw.get(
        "manual_profiles",
        std::vector<std::string>(),
        current_baseline_profile_config.manual_files);

    // The manual profiles exist in the same folder as the config file
    // so mutate the path to reflect that.
    if (!m_baseline_profile_config_file_name.empty()) {
      boost::filesystem::path p(m_baseline_profile_config_file_name);
      boost::filesystem::path dir = p.parent_path();
      for (auto& manual_file : current_baseline_profile_config.manual_files) {
        manual_file = (dir / manual_file).string();
      }
    }

    baseline_profile_config_list.emplace(std::move(config_name),
                                         current_baseline_profile_config);
  }

  // Insert a default-constructed config with default values if
  // no "default" key was found.  Otherwise, this looks up the existing
  // value for "default".
  baseline_profile_config_list.emplace(
      std::string(baseline_profiles::DEFAULT_BASELINE_PROFILE_CONFIG_NAME),
      baseline_profiles::BaselineProfileConfig());

  m_baseline_profile_config_list = std::make_unique<
      UnorderedMap<std::string, baseline_profiles::BaselineProfileConfig>>(
      std::move(baseline_profile_config_list));
}

const baseline_profiles::BaselineProfileConfigMap&
ConfigFiles::get_baseline_profile_configs() {
  if (m_baseline_profile_config_list == nullptr) {
    init_baseline_profile_configs();
    redex_assert(m_baseline_profile_config_list != nullptr);
  }

  always_assert(m_baseline_profile_config_list->count(
      baseline_profiles::DEFAULT_BASELINE_PROFILE_CONFIG_NAME));
  return *m_baseline_profile_config_list;
}

bool ConfigFiles::baseline_profiles_has_manual_profiles() {
  const auto& baseline_profile_configs =
      UnorderedIterable(get_baseline_profile_configs());
  return std::any_of(
      baseline_profile_configs.begin(), baseline_profile_configs.end(),
      [](const auto& p) { return !p.second.manual_files.empty(); });
}

const baseline_profiles::BaselineProfileConfig&
ConfigFiles::get_default_baseline_profile_config() {
  if (m_baseline_profile_config_list == nullptr) {
    init_baseline_profile_configs();
    redex_assert(m_baseline_profile_config_list != nullptr);
  }
  return m_baseline_profile_config_list->at(
      std::string(baseline_profiles::DEFAULT_BASELINE_PROFILE_CONFIG_NAME));
}

void ConfigFiles::parse_global_config() {
  redex_assert(m_global_config != nullptr);
  m_global_config->parse_config(m_json);
}

void ConfigFiles::update_coldstart_classes(
    std::vector<std::string> new_coldstart_classes) {
  if (!m_coldstart || !m_coldstart->has_stable) {
    m_coldstart = ResolvedList::of_names(std::move(new_coldstart_classes));
    return;
  }
  // Key by the class's current name, so that an earlier name of a renamed class
  // (`named_class`) also finds its stable-name row.
  UnorderedMap<std::string, std::vector<const DexClass*>> classes_by_name;
  for (const auto& row : m_coldstart->rows) {
    for (const auto* cls : row.classes) {
      auto& classes = classes_by_name[current_name(cls)];
      if (std::find(classes.begin(), classes.end(), cls) == classes.end()) {
        classes.push_back(cls);
      }
    }
  }
  ResolvedList updated;
  updated.has_stable = true;
  updated.rows.reserve(new_coldstart_classes.size());
  for (auto& name : new_coldstart_classes) {
    auto it = classes_by_name.find(named_class(name));
    if (it == classes_by_name.end()) {
      updated.rows.push_back({std::move(name), {}, false});
    } else {
      updated.rows.push_back({std::move(name), it->second, true});
    }
  }
  m_coldstart = std::move(updated);
}

const DexType* ConfigFiles::current_type(const DexClass* cls) {
  const auto* merger = stable_class_key::merger_of(cls);
  return merger != nullptr ? merger : cls->get_type();
}

std::string ConfigFiles::current_name(const DexClass* cls) {
  return current_type(cls)->str_copy();
}

std::map<std::string, stable_class_key::Resolution>
ConfigFiles::resolve_stable_names(const std::string& list,
                                  const std::vector<std::string>& rows,
                                  stable_class_key::ResolveMode mode) const {
  if (rows.empty()) {
    return {};
  }
  if (!m_stable_names_computed) {
    // A tool that runs passes without the input as decoded (redex-opt) has
    // no stable names: every row is unmatched.
    fprintf(stderr,
            "[warning] %s has stable-name rows, but no stable names were "
            "computed on the input; its stable-name rows match nothing\n",
            list.c_str());
  }
  // Without computed stable names, resolve against an empty index.
  std::optional<stable_class_key::Index> no_names;
  const auto& index =
      m_stable_name_index != nullptr
          ? *m_stable_name_index
          : no_names.emplace(m_stable_names,
                             UnorderedMap<const DexClass*, uint32_t>{});
  auto resolutions = stable_class_key::resolve(rows, index, mode);
  stable_class_key::ResolutionCounts counts;
  counts.rows = rows.size();
  counts.count(resolutions);
  for (const auto& [_, res] : resolutions) {
    for (const auto* cls : res.classes) {
      if (stable_class_key::merger_of(cls) != nullptr) {
        ++counts.merged;
      }
    }
  }
  TRACE(CF, 1,
        "Stable names in %s: %zu rows, %zu exact, %zu site, %zu sketch, %zu "
        "outer, %zu duplicate, %zu ambiguous, %zu unmatched",
        list.c_str(), counts.rows, counts.exact, counts.site, counts.sketch,
        counts.outer, counts.duplicate, counts.ambiguous, counts.unmatched);
  {
    std::lock_guard<std::mutex> lock(m_stable_name_mutex);
    m_stable_name_counts.emplace_back(list, counts);
  }
  return resolutions;
}

ConfigFiles::ResolvedList ConfigFiles::ResolvedList::of_names(
    std::vector<std::string> names) {
  ResolvedList list;
  list.rows.reserve(names.size());
  for (const auto& name : names) {
    list.rows.push_back({name, {}, false});
  }
  list.names = std::move(names);
  list.materialized = true;
  return list;
}

ConfigFiles::ResolvedList ConfigFiles::resolve_list(
    const std::string& list, std::vector<std::string> entries) const {
  std::vector<std::string> stable_rows;
  for (const auto& entry : entries) {
    if (is_stable_name_row(entry)) {
      stable_rows.push_back(stable_name_descriptor(entry));
    }
  }
  if (stable_rows.empty()) {
    return ResolvedList::of_names(std::move(entries));
  }
  auto resolutions = resolve_stable_names(
      list, stable_rows, stable_class_key::ResolveMode::ALL_STEPS);
  ResolvedList out;
  out.has_stable = true;
  out.rows.reserve(entries.size());
  for (auto& entry : entries) {
    if (!is_stable_name_row(entry)) {
      out.rows.push_back({std::move(entry), {}, false});
      continue;
    }
    const auto& classes = resolutions.at(stable_name_descriptor(entry)).classes;
    out.rows.push_back({std::move(entry), classes, true});
  }
  return out;
}

void ConfigFiles::append_current_names(std::span<const ListRow> rows,
                                       std::vector<std::string>& out) {
  for (const auto& row : rows) {
    if (!row.stable) {
      out.push_back(row.name);
      continue;
    }
    // Each class's current name once per row: classes merged into one class
    // give one name. Another row may give it again.
    auto first = out.size();
    for (const auto* cls : row.classes) {
      auto name = current_name(cls);
      if (std::find(out.begin() + static_cast<std::ptrdiff_t>(first), out.end(),
                    name) == out.end()) {
        out.push_back(std::move(name));
      }
    }
  }
}

std::optional<size_t> ConfigFiles::find_marker(std::span<const ListRow> rows,
                                               const std::string& marker) {
  const auto* type = DexType::get_type(marker);
  auto named = named_class(marker);
  auto is_marker = [&](const DexClass* cls) {
    return (type != nullptr && cls->get_type() == type) ||
           (!marker.empty() && cls->get_deobfuscated_name_or_empty() == marker);
  };
  std::vector<std::string> names;
  for (const auto& row : rows) {
    auto start = names.size();
    append_current_names(std::span(&row, 1), names);
    if (!row.stable) {
      if (named_class(row.name) == named) {
        return start;
      }
      continue;
    }
    // The marker class's position among the row's names: in the row
    // `[Feed$1, Feed$2]`, a marker for `Feed$2` is at the second name.
    for (const auto* cls : row.classes) {
      if (is_marker(cls)) {
        auto it = std::find(names.begin() + static_cast<std::ptrdiff_t>(start),
                            names.end(), current_name(cls));
        return static_cast<size_t>(it - names.begin());
      }
    }
  }
  // No row has the marker's class among its input classes, as when that class
  // absorbed the classes of a stable-name row: find its first current name.
  auto it = std::find_if(names.begin(), names.end(), [&](const std::string& n) {
    return named_class(n) == named;
  });
  if (it != names.end()) {
    return static_cast<size_t>(it - names.begin());
  }
  return std::nullopt;
}

std::optional<size_t> ConfigFiles::find_coldstart_marker(
    const std::string& marker) {
  get_coldstart_classes();
  return find_marker(m_coldstart->rows, marker);
}

const std::vector<std::string>& ConfigFiles::current_names(
    ResolvedList& list) const {
  if (!list.has_stable) {
    if (!list.materialized) {
      list.names.clear();
      for (const auto& row : list.rows) {
        list.names.push_back(row.name);
      }
      list.materialized = true;
    }
    return list.names;
  }
  auto epoch = stable_class_key::naming_epoch();
  if (list.materialized && list.naming_epoch == epoch) {
    return list.names;
  }
  list.names.clear();
  append_current_names(list.rows, list.names);
  list.materialized = true;
  list.naming_epoch = epoch;
  return list.names;
}

std::vector<std::string> ConfigFiles::expand_stable_names(
    const std::string& list, std::vector<std::string> entries) const {
  auto resolved = resolve_list(list, std::move(entries));
  return current_names(resolved);
}

std::vector<std::vector<std::string>> ConfigFiles::expand_stable_names_in_parts(
    const std::string& list,
    const std::vector<std::vector<std::string>>& parts) const {
  std::vector<std::string> entries;
  for (const auto& part : parts) {
    entries.insert(entries.end(), part.begin(), part.end());
  }
  auto resolved = resolve_list(list, std::move(entries));
  if (!resolved.has_stable) {
    return parts;
  }
  std::vector<std::vector<std::string>> out;
  out.reserve(parts.size());
  std::span<const ListRow> rows(resolved.rows);
  for (const auto& part : parts) {
    out.emplace_back();
    append_current_names(rows.first(part.size()), out.back());
    rows = rows.subspan(part.size());
  }
  return out;
}

void ConfigFiles::ensure_class_lists_loaded() {
  if (!m_load_class_lists_attempted) {
    m_load_class_lists_attempted = true;
    m_class_list_rows = load_class_lists();
  }
  for (auto& [name, list] : UnorderedIterable(m_class_list_rows)) {
    bool current = list.materialized &&
                   (!list.has_stable ||
                    list.naming_epoch == stable_class_key::naming_epoch());
    if (!current || m_class_lists.count(name) == 0) {
      m_class_lists[name] = current_names(list);
    }
  }
}

std::vector<std::string> ConfigFiles::get_class_list_patterns(
    const std::string& name) {
  ensure_class_lists_loaded();
  std::vector<std::string> patterns;
  for (const auto& row : m_class_list_rows.at(name).rows) {
    if (!row.stable) {
      patterns.push_back(row.name);
    }
  }
  return patterns;
}

bool ConfigFiles::is_stable_name_row(std::string_view row) {
  return stable_class_key::StableName::parse_descriptor(
             stable_name_descriptor(row))
      .has_value();
}

UnorderedSet<const DexType*> ConfigFiles::get_class_list_stable_row_types(
    const std::string& name) {
  ensure_class_lists_loaded();
  UnorderedSet<const DexType*> types;
  for (const auto& row : m_class_list_rows.at(name).rows) {
    for (const auto* cls : row.classes) {
      types.insert(current_type(cls));
    }
  }
  return types;
}

std::vector<std::pair<std::string, stable_class_key::ResolutionCounts>>
ConfigFiles::take_unreported_stable_name_counts() const {
  std::lock_guard<std::mutex> lock(m_stable_name_mutex);
  std::vector<std::pair<std::string, stable_class_key::ResolutionCounts>> out(
      m_stable_name_counts.begin() +
          static_cast<std::ptrdiff_t>(m_reported_stable_name_counts),
      m_stable_name_counts.end());
  m_reported_stable_name_counts = m_stable_name_counts.size();
  return out;
}

bool ConfigFiles::lists_contain_stable_names(const Scope& scope) {
  // Lists inline in the config.
  if (json_contains_stable_name(m_json.unwrap())) {
    return true;
  }
  std::string dead_class_list;
  std::string halfnosis_block_list;
  m_json.get("dead_class_list", "", dead_class_list);
  m_json.get("halfnosis_block_list", "", halfnosis_block_list);
  if (file_contains_stable_name(m_coldstart_class_filename) ||
      file_contains_stable_name(m_class_frequency_filename) ||
      file_contains_stable_name(dead_class_list) ||
      file_contains_stable_name(halfnosis_block_list)) {
    return true;
  }
  // Scan the class lists' strings as JSON decodes them, as their reader sees
  // them: a `#` may be written `\u0023`.
  std::string class_lists;
  m_json.get("class_lists", "", class_lists);
  if (json_file_contains_stable_name(class_lists)) {
    return true;
  }
  if (!m_preprocessed_baseline_profile_directory.empty()) {
    // Scan every preprocessed profile a reader loads. The manual profile needs
    // its own check: it is loaded too, but it is not one of
    // `get_baseline_profile_configs()`.
    if (file_contains_stable_name(
            get_preprocessed_baseline_profile_file("manual"))) {
      return true;
    }
    if (unordered_any_of(get_baseline_profile_configs(), [this](const auto& p) {
          return file_contains_stable_name(
              get_preprocessed_baseline_profile_file(p.first));
        })) {
      return true;
    }
  }
  // Lists a pass reads from annotations: scan every string in a class's or
  // method's annotations, whatever the annotation type.
  std::vector<const DexString*> strings;
  auto contains = [&strings](const DexAnnotationSet* annos) {
    if (annos == nullptr) {
      return false;
    }
    strings.clear();
    annos->gather_strings(strings);
    return std::any_of(strings.begin(), strings.end(), [](const auto* str) {
      return stable_class_key::text_contains_stable_name(str->str());
    });
  };
  auto method_contains = [&contains](const DexMethod* m) {
    return contains(m->get_anno_set());
  };
  return std::any_of(scope.begin(), scope.end(), [&](const DexClass* cls) {
    return contains(cls->get_anno_set()) ||
           std::any_of(cls->get_dmethods().begin(), cls->get_dmethods().end(),
                       method_contains) ||
           std::any_of(cls->get_vmethods().begin(), cls->get_vmethods().end(),
                       method_contains);
  });
}

void ConfigFiles::load(const Scope& scope, Architecture architecture) {
  auto* inliner_config =
      get_global_config().get_config_by_name<InlinerConfig>("inliner");
  inliner_config->set_architecture(architecture);
  inliner_config->populate(scope);
}

void ConfigFiles::compute_stable_names(const Scope& scope) {
  if (emit_stable_class_keys() || lists_contain_stable_names(scope)) {
    Timer t("Computing stable names");
    UnorderedMap<const DexClass*, uint32_t> sketch_items;
    m_stable_names = stable_class_key::compute_all(scope, &sketch_items);
    m_stable_name_input_classes.insert(scope.begin(), scope.end());
    // Build the index before any pass renames a class: classes that a ProGuard
    // map gives one name are ordered by their input dex names.
    m_stable_name_index =
        std::make_unique<stable_class_key::Index>(m_stable_names, sketch_items);
    m_stable_names_computed = true;
  }
}

void ConfigFiles::process_unresolved_method_profile_lines() {
  ensure_agg_method_stats_loaded();
  m_method_profiles->process_unresolved_lines();
}

const api::AndroidSDK& ConfigFiles::get_android_sdk_api(int32_t min_sdk_api) {
  if (m_android_min_sdk_api == nullptr) {
    always_assert(m_min_sdk_api_level == 0); // not set
    m_min_sdk_api_level = min_sdk_api;
    auto api_file = get_android_sdk_api_file(min_sdk_api);
    m_android_min_sdk_api = std::make_unique<api::AndroidSDK>(api_file);
  }

  always_assert(min_sdk_api == m_min_sdk_api_level);
  return *m_android_min_sdk_api;
}

const ProguardMap& ConfigFiles::get_proguard_map() const {
  return *m_proguard_map;
}

bool ConfigFiles::force_single_dex() const {
  return m_json.get("force_single_dex", false);
}

bool ConfigFiles::disable_violation_fixes() const {
  return m_json.get("disable_violation_fixes", false);
}

bool ConfigFiles::polymorphic_zero_constants() const {
  return m_json.get("polymorphic_zero_constants", false);
}

bool ConfigFiles::relaxed_constructor_this_escape_check() const {
  return m_json.get("relaxed_constructor_this_escape_check", false);
}

bool ConfigFiles::preserve_count_integrity() const {
  return m_json.get("preserve_count_integrity", false) &&
         !disable_violation_fixes();
}

bool ConfigFiles::emit_incoming_hashes() const {
  return m_json.get("emit_incoming_hashes", false);
}

bool ConfigFiles::emit_stable_class_keys() const {
  return m_json.get("emit_stable_class_keys", false) &&
         !m_json.get("preserve_input_dexes", false);
}

bool ConfigFiles::emit_outgoing_hashes() const {
  return m_json.get("emit_outgoing_hashes", false);
}

bool ConfigFiles::create_init_class_insns() const {
  return m_json.get("create_init_class_insns", true);
}

bool ConfigFiles::finalize_resource_table() const {
  return m_json.get("finalize_resource_table", false);
}

bool ConfigFiles::evaluate_package_name() const {
  return m_json.get("evaluate_package_name", true);
}

bool ConfigFiles::enforce_class_order() const {
  return m_json.get("enforce_class_order", false);
}

bool ConfigFiles::normal_primary_dex() const {
  // Sniff the InterDexPass config, to avoid having redundant configuration
  // values all over.
  bool result{true};
  Json::Value interdex_pass_config;
  m_json.get("InterDexPass", Json::nullValue, interdex_pass_config);
  if (!interdex_pass_config.empty()) {
    JsonWrapper interdex_jw(interdex_pass_config);
    interdex_jw.get("normal_primary_dex", true, result);
  }
  return result;
}

void ConfigFiles::set_outdir(const std::string& new_outdir) {
  // Gotta ensure "meta" exists.
  auto meta_path = boost::filesystem::path(new_outdir) / "meta";
  boost::filesystem::create_directory(meta_path);
  outdir = new_outdir;
}

void ConfigFiles::set_class_lists(
    UnorderedMap<std::string, std::vector<std::string>> l) {
  m_class_list_rows.clear();
  for (const auto& [name, list] : UnorderedIterable(l)) {
    m_class_list_rows.emplace(name, ResolvedList::of_names(list));
  }
  m_class_lists = std::move(l);
  m_load_class_lists_attempted = true;
}

UnorderedMap<DexType*, size_t>& ConfigFiles::get_cls_interdex_groups() {
  build_cls_interdex_groups();
  return m_cls_to_interdex_group;
}

size_t ConfigFiles::get_num_interdex_groups() {
  build_cls_interdex_groups();
  return m_num_interdex_groups;
}

void ConfigFiles::build_cls_interdex_groups() {
  auto epoch = stable_class_key::naming_epoch();
  if (!m_cls_to_interdex_group.empty()) {
    bool current = !m_coldstart || !m_coldstart->has_stable ||
                   m_interdex_groups_naming_epoch == epoch;
    if (current) {
      return;
    }
    m_cls_to_interdex_group.clear();
  }
  m_interdex_groups_naming_epoch = epoch;
  const auto& interdex_order = get_coldstart_classes();
  if (interdex_order.empty()) {
    // No grouping based on interdex.
    m_num_interdex_groups = 0;
    return;
  }

  size_t group_id = 0;
  for (auto it = interdex_order.begin(); it != interdex_order.end(); ++it) {
    const auto& cls_name = *it;
    bool is_marker_delim =
        cls_name.find(CLASS_MARKER_DELIMITER) != std::string::npos;
    auto is_coldstart_pct_marker = [this](const std::string& cls_name) {
      if (!m_recognize_coldstart_pct_marker) {
        return false;
      }
      return cls_name.find(COLD_START_20PCT_END) != std::string::npos ||
             cls_name.find(COLD_START_1PCT_END) != std::string::npos;
    };

    if (is_marker_delim || is_coldstart_pct_marker(cls_name) ||
        std::next(it) == interdex_order.end()) {
      group_id++;

      if (is_marker_delim) {
        continue;
      }
    }

    DexType* type = DexType::get_type(cls_name);
    if (type != nullptr) {
      m_cls_to_interdex_group.try_emplace(type, group_id);
    }
  }

  // group_id + 1 represents the number of groups (considering the classes
  // outside of the interdex order as a group on its own).
  m_num_interdex_groups = group_id + 1;
}

const GlobalConfig& ConfigFiles::get_global_config() const {
  redex_assert(m_global_config != nullptr);
  return *m_global_config;
}
