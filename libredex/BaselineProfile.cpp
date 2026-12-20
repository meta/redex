/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "BaselineProfile.h"

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <fstream>
#include <tuple>
#include <vector>

#include "ConcurrentContainers.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "DexUtil.h"
#include "GlobalConfig.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "InstructionLowering.h"
#include "MethodUtil.h"
#include "Show.h"
#include "StableClassKey.h"
#include "TypeUtil.h"
#include "Walkers.h"
#include "WorkQueue.h"

namespace baseline_profiles {

uint32_t get_huge_method_max(const ConfigFiles& conf) {
  const auto& global_config = conf.get_global_config();
  // A config whose global section was never parsed has no "dex2oat" entry;
  // parsing an empty one would give the same default.
  if (!global_config.has_config_by_name("dex2oat")) {
    return DEFAULT_ART_HUGE_METHOD_MAX;
  }
  return global_config.get_config_by_name<Dex2oatConfig>("dex2oat")
      ->huge_method_max;
}

Dex2oatModel get_dex2oat_model(const ConfigFiles& conf,
                               bool registers_allocated) {
  return Dex2oatModel{.huge_method_max = get_huge_method_max(conf),
                      .registers_allocated = registers_allocated};
}

uint32_t dex2oat_code_units(DexMethod* method, const Dex2oatModel& dex2oat) {
  auto* code = method->get_code();
  if (code == nullptr) {
    return 0;
  }
  if (dex2oat.registers_allocated) {
    return static_cast<uint32_t>(
        instruction_lowering::emitted_code_units(method));
  }
  // Before register allocation, an estimate: every instruction in the form
  // `IRInstruction::size` assumes, and one code unit per goto the CFG's layout
  // needs.
  auto code_units = code->estimate_code_units();
  if (code->cfg_built()) {
    code_units += code->cfg().get_size_adjustment();
  }
  return code_units;
}

uint32_t lowered_unreachable_extra_code_units() {
  static const uint32_t extra = [] {
    IRInstruction invoke(OPCODE_INVOKE_STATIC);
    IRInstruction move_result(OPCODE_MOVE_RESULT_OBJECT);
    IRInstruction unreachable(IOPCODE_UNREACHABLE);
    return static_cast<uint32_t>(invoke.size() + move_result.size() -
                                 unreachable.size());
  }();
  return extra;
}

uint32_t dex2oat_code_units_before_unreachable_lowering(DexMethod* method) {
  auto* code = method->get_code();
  if (code == nullptr) {
    return 0;
  }
  const UnorderedSet<IROpcode> unreachable{IOPCODE_UNREACHABLE};
  auto unreachables =
      code->cfg_built()
          ? method::count_opcode_of_types(code->cfg(), unreachable)
          : method::count_opcode_of_types(*code, unreachable);
  // UnreachableLoweringPass runs before register allocation.
  return dex2oat_code_units(method, Dex2oatModel{}) +
         lowered_unreachable_extra_code_units() * unreachables;
}

namespace {

// Every gate of `uncompilable_reason` except the size gate.
UncompilableReason size_independent_uncompilable_reason(DexMethod* method) {
  if (method->get_code() == nullptr || is_abstract(method) ||
      is_native(method)) {
    return UncompilableReason::kNoCode;
  }
  // Test the access flags rather than the name: dex2oat's gate is
  // ACC_CONSTRUCTOR && ACC_STATIC, and matching it exactly keeps this in step
  // with the compiler even if a name-based helper drifts. An instance <init>
  // is ACC_CONSTRUCTOR without ACC_STATIC and is compiled normally.
  if (is_static(method) && method::is_constructor(method)) {
    return UncompilableReason::kClinit;
  }
  if (has_anno(method, type::dalvik_annotation_optimization_NeverCompile())) {
    return UncompilableReason::kNeverCompile;
  }
  return UncompilableReason::kNone;
}

} // namespace

UncompilableReason uncompilable_reason(DexMethod* method,
                                       const Dex2oatModel& dex2oat) {
  auto reason = size_independent_uncompilable_reason(method);
  if (reason == UncompilableReason::kNone &&
      dex2oat_code_units(method, dex2oat) > dex2oat.huge_method_max) {
    return UncompilableReason::kHugeMethod;
  }
  return reason;
}

Dex2oatFacts compute_dex2oat_facts(DexMethod* method,
                                   const Dex2oatModel& dex2oat) {
  Dex2oatFacts facts{dex2oat_code_units(method, dex2oat),
                     size_independent_uncompilable_reason(method)};
  if (facts.reason == UncompilableReason::kNone &&
      facts.code_units > dex2oat.huge_method_max) {
    facts.reason = UncompilableReason::kHugeMethod;
  }
  return facts;
}

bool flags_request_compilation(const MethodFlags& flags) {
  return flags.hot || flags.startup;
}

namespace {

// How a padding candidate ranks, smallest-first. See the header for why the
// keys after the first carry the selection rather than decorating it.
struct TopOffRank {
  uint32_t code_units{0};
  // 0 for a void return, so void sorts first.
  uint8_t non_void{0};
  uint32_t registers{0};

  bool operator<(const TopOffRank& other) const {
    return std::tie(code_units, non_void, registers) <
           std::tie(other.code_units, other.non_void, other.registers);
  }
  bool operator==(const TopOffRank& other) const {
    return std::tie(code_units, non_void, registers) ==
           std::tie(other.code_units, other.non_void, other.registers);
  }
};

bool returns_void(const DexMethod* method) {
  return type::is_void(method->get_proto()->get_rtype());
}

uint32_t registers_of(const DexMethod* method) {
  const auto* code = method->get_code();
  if (code == nullptr) {
    return 0;
  }
  // IRCode::get_registers_size asserts the CFG is NOT built, and within a pass
  // it always is, so the CFG owns the count there.
  return code->cfg_built() ? code->cfg().get_registers_size()
                           : code->get_registers_size();
}

TopOffRank topoff_rank(DexMethod* method, uint32_t code_units) {
  return TopOffRank{code_units,
                    static_cast<uint8_t>(returns_void(method) ? 0 : 1),
                    registers_of(method)};
}

} // namespace

TopOffSelection select_smallest_topoff_methods(
    const Scope& candidate_scope,
    const BaselineProfile& baseline_profile,
    size_t count,
    const Dex2oatModel& dex2oat,
    const UnorderedSet<const DexMethod*>* excluded) {
  TopOffSelection selection;
  if (count == 0) {
    return selection;
  }

  InsertOnlyConcurrentMap<DexMethod*, TopOffRank> eligible;
  std::atomic<size_t> excluded_candidates{0};
  walk::parallel::classes(candidate_scope, [&](DexClass* cls) {
    for (auto* method : cls->get_all_methods()) {
      if (baseline_profile.methods.count(method) != 0) {
        continue;
      }
      auto facts = compute_dex2oat_facts(method, dex2oat);
      if (facts.reason != UncompilableReason::kNone) {
        continue;
      }
      if (excluded != nullptr && excluded->count(method) != 0) {
        excluded_candidates.fetch_add(1, std::memory_order_relaxed);
        continue;
      }
      eligible.emplace(method, topoff_rank(method, facts.code_units));
    }
  });
  selection.candidates = eligible.size();
  selection.excluded_candidates = excluded_candidates.load();

  auto take = [&selection](DexMethod* method) {
    selection.methods.push_back(method);
    if (returns_void(method)) {
      ++selection.methods_returning_void;
    }
  };

  std::vector<std::pair<TopOffRank, DexMethod*>> candidates;
  candidates.reserve(eligible.size());
  for (auto&& [method, rank] : UnorderedIterable(eligible)) {
    candidates.emplace_back(rank, method);
    if (rank.non_void == 0) {
      ++selection.candidates_returning_void;
    }
  }

  if (candidates.size() <= count) {
    // The whole pool is taken, so nothing has to be ranked.
    selection.methods.reserve(candidates.size());
    for (auto&& [rank, method] : candidates) {
      take(method);
    }
    return selection;
  }

  auto by_rank = [](const auto& a, const auto& b) { return a.first < b.first; };
  std::nth_element(candidates.begin(),
                   candidates.begin() + static_cast<std::ptrdiff_t>(count - 1),
                   candidates.end(), by_rank);
  auto cutoff = candidates[count - 1].first;

  // Everything strictly below the cutoff is in regardless of ordering; only
  // the methods sitting exactly on it need a tie-break, and the deobfuscated
  // name is the one key expensive enough to be worth deferring this far.
  std::vector<std::pair<std::string, DexMethod*>> at_cutoff;
  selection.methods.reserve(count);
  for (auto&& [rank, method] : candidates) {
    if (rank < cutoff) {
      take(method);
    } else if (rank == cutoff) {
      at_cutoff.emplace_back(show_deobfuscated(method), method);
    }
  }
  // Both follow from nth_element's contract, but a violation would underflow
  // the resize below into an allocation the size of the address space, so pay
  // for the check in opt too.
  always_assert(selection.methods.size() < count);
  size_t remaining = count - selection.methods.size();
  always_assert(at_cutoff.size() >= remaining);
  std::sort(at_cutoff.begin(), at_cutoff.end(),
            [](const auto& a, const auto& b) { return a.first < b.first; });
  at_cutoff.resize(remaining);
  for (auto&& [name, method] : at_cutoff) {
    take(method);
  }
  return selection;
}

bool dex2oat_compiles(const BaselineProfile& baseline_profile,
                      DexMethod* method,
                      const Dex2oatModel& dex2oat) {
  auto it = baseline_profile.methods.find(method);
  // Testing the flags first skips the size gate for entries that do not ask
  // for compilation.
  return it != baseline_profile.methods.end() &&
         flags_request_compilation(it->second) &&
         uncompilable_reason(method, dex2oat) == UncompilableReason::kNone;
}

bool dex2oat_compiles(const MethodFlags& flags, const Dex2oatFacts& facts) {
  return flags_request_compilation(flags) &&
         facts.reason == UncompilableReason::kNone;
}

size_t apply_forced_method_flags(const Scope& scope, BaselineProfile* profile) {
  size_t changed = 0;
  // `walk::methods`, not `walk::code`: the forced H/S bits live on
  // `ReferencedState` and remain meaningful after a method's `IRCode` has been
  // lowered or released. A code-only walk would skip such methods and omit
  // their forced flags from the profile.
  walk::methods(scope, [&](DexMethod* method) {
    const bool force_hot = method->rstate.force_hot_in_baseline_profile();
    const bool force_startup =
        method->rstate.force_startup_in_baseline_profile();
    if (!force_hot && !force_startup) {
      return;
    }
    auto& flags = profile->methods[method];
    // Count bit transitions, not method visits: a method can flip both H and
    // S at once, and the metric is reported per config as a flag count.
    changed += (force_hot && !flags.hot) ? 1 : 0;
    changed += (force_startup && !flags.startup) ? 1 : 0;
    flags.hot |= force_hot;
    flags.startup |= force_startup;
  });
  return changed;
}

namespace {

void add_startup_class_methods(const std::vector<std::string>& interdexorder,
                               const UnorderedSet<DexClass*>& classes_in_scope,
                               const Dex2oatModel& dex2oat,
                               BaselineProfile* baseline_profile) {
  std::vector<DexClass*> coldstart_classes;
  for (const auto& entry : interdexorder) {
    // Limit to just the 20% cold start set
    if (entry.find("ColdStart20PctEnd") != std::string::npos) {
      break;
    }

    DexType* type = DexType::get_type(entry);
    if (type != nullptr) {
      auto* coldstart_class = type_class(type);
      // A class a pass removed, such as one merged into its subclass, still
      // has a definition but is not in the app. Register allocation may have
      // skipped its methods, so their size after it is unknown.
      if (coldstart_class != nullptr &&
          classes_in_scope.contains(coldstart_class)) {
        coldstart_classes.push_back(coldstart_class);
        if (baseline_profile->classes.insert(coldstart_class).second) {
          baseline_profile->startup_classes.insert(coldstart_class);
        }
      }
    }
  }

  MethodFlags flags;
  flags.hot = true;
  flags.startup = false;
  // walk::code, not walk::methods: the latter also visits abstract and
  // native methods, which have no code for dex2oat to compile. This is the
  // only insertion path that can put a code-less method into a
  // BaselineProfile. <clinit> and @NeverCompile still have code, so the
  // full predicate is applied rather than just a code check.
  InsertOnlyConcurrentSet<const DexMethod*> compilable;
  walk::parallel::code(
      coldstart_classes, [&compilable, &dex2oat](DexMethod* method, IRCode&) {
        if (uncompilable_reason(method, dex2oat) == UncompilableReason::kNone) {
          compilable.insert(method);
        }
      });
  for (const auto* method : UnorderedIterable(compilable)) {
    if (baseline_profile->methods.emplace(method, flags).second) {
      ++baseline_profile->startup_class_methods;
    }
  }
}

// Selects the methods and classes of one config's profile, before the startup
// classes are added, from the method profiles of its interactions and of the
// manual interactions. It only reads its arguments, so several configs can be
// selected at once. Every method candidate is a method of a class in scope, so
// it is a definition.
BaselineProfile select_config_profile(
    const std::string& config_name,
    const BaselineProfileConfig& config,
    const method_profiles::MethodProfiles& method_profiles,
    const InsertOnlyConcurrentSet<const DexMethodRef*>& method_candidates,
    const UnorderedSet<DexClass*>& class_candidates) {
  static const std::array<std::string, 3> manual_interaction_ids = {
      "manual_startup", "manual_post_startup", "manual_hot"};
  UnorderedSet<const DexType*> classes;
  UnorderedSet<const DexMethod*> startup_methods;
  UnorderedSet<const DexMethod*> post_startup_methods;
  UnorderedSet<const DexMethod*> hot_methods;
  for (auto&& [interaction_id, interaction_config] :
       UnorderedIterable(config.interaction_configs)) {
    const auto& method_stats = method_profiles.method_stats_for_baseline_config(
        interaction_id, config_name);
    for (auto&& [method_ref, stat] : UnorderedIterable(method_stats)) {
      if (method_candidates.count(method_ref) == 0u) {
        continue;
      }
      const auto* method = method_ref->as_def();
      if (stat.appear_percent <
              static_cast<double>(interaction_config.threshold) ||
          stat.call_count <
              static_cast<double>(interaction_config.call_threshold)) {
        continue;
      }

      if (interaction_config.startup) {
        startup_methods.insert(method);
        hot_methods.insert(method);
      }
      if (interaction_config.post_startup) {
        post_startup_methods.insert(method);
        hot_methods.insert(method);
      }
      if (interaction_config.classes) {
        classes.insert(method->get_class());
      }
    }
  }
  for (const auto& interaction_id : manual_interaction_ids) {
    const auto& method_stats = method_profiles.method_stats_for_baseline_config(
        interaction_id, config_name);
    for (auto&& [method_ref, stat] : UnorderedIterable(method_stats)) {
      if (method_candidates.count(method_ref) == 0u) {
        continue;
      }
      const auto* method = method_ref->as_def();
      if (interaction_id == "manual_startup") {
        startup_methods.insert(method);
      }
      if (interaction_id == "manual_post_startup") {
        post_startup_methods.insert(method);
      }
      if (interaction_id == "manual_hot") {
        hot_methods.insert(method);
      }
    }
  }
  // methods = startup_methods | post_startup_methods | hot_methods
  UnorderedSet<const DexMethod*> methods;
  insert_unordered_iterable(methods, startup_methods);
  insert_unordered_iterable(methods, post_startup_methods);
  insert_unordered_iterable(methods, hot_methods);

  BaselineProfile res;
  for (const auto* method : UnorderedIterable(methods)) {
    auto& flags = res.methods[method];
    if (startup_methods.count(method) != 0u) {
      flags.startup = true;
    }
    if (post_startup_methods.count(method) != 0u) {
      flags.post_startup = true;
    }
    if (hot_methods.count(method) != 0u) {
      flags.hot = true;
    }
  }
  for (const auto* type : UnorderedIterable(classes)) {
    auto* cls = type_class(type);
    if (class_candidates.count(cls) != 0u) {
      res.classes.insert(cls);
    }
  }
  return res;
}

} // namespace

BaselineProfile get_default_baseline_profile(
    const Scope& scope,
    const UnorderedMap<std::string, BaselineProfileConfig>& configs,
    const method_profiles::MethodProfiles& method_profiles,
    const std::vector<std::string>& coldstart_classes,
    const Dex2oatModel& dex2oat) {
  BaselineProfileConfigMap default_configs;
  auto it = configs.find(DEFAULT_BASELINE_PROFILE_CONFIG_NAME);
  if (it != configs.end()) {
    default_configs.emplace(it->first, it->second);
  }
  auto [baseline_profile, _] = get_baseline_profiles(
      scope, default_configs, method_profiles, coldstart_classes, dex2oat);
  return baseline_profile;
}

BaselineProfile get_default_baseline_profile(const Scope& scope,
                                             ConfigFiles& conf,
                                             const Dex2oatModel& dex2oat) {
  return get_default_baseline_profile(
      scope, conf.get_baseline_profile_configs(), conf.get_method_profiles(),
      conf.get_coldstart_classes(), dex2oat);
}

std::tuple<BaselineProfile, UnorderedMap<std::string, BaselineProfile>>
get_baseline_profiles(
    const Scope& scope,
    ConfigFiles& conf,
    const Dex2oatModel& dex2oat,
    UnorderedSet<const DexMethodRef*>* method_refs_without_def,
    bool apply_forced_flags) {
  return get_baseline_profiles(scope, conf.get_baseline_profile_configs(),
                               conf.get_method_profiles(),
                               conf.get_coldstart_classes(), dex2oat,
                               method_refs_without_def, apply_forced_flags);
}

std::tuple<BaselineProfile, UnorderedMap<std::string, BaselineProfile>>
get_baseline_profiles(
    const Scope& scope,
    const UnorderedMap<std::string, BaselineProfileConfig>& configs,
    const method_profiles::MethodProfiles& method_profiles,
    const std::vector<std::string>& coldstart_classes,
    const Dex2oatModel& dex2oat,
    // Every method candidate is a method of a class in scope, so it is a
    // definition: no profiled method ref without one is selected, and this
    // set receives nothing.
    UnorderedSet<const DexMethodRef*>* /* method_refs_without_def */,
    bool apply_forced_flags) {
  InsertOnlyConcurrentSet<const DexMethodRef*> method_candidates;
  UnorderedSet<DexClass*> class_candidates;
  walk::classes(scope, [&](DexClass* cls) { class_candidates.insert(cls); });
  walk::parallel::code(scope, [&](DexMethod* method, const IRCode&) {
    method_candidates.insert(method);
  });

  // Each config's profile reads only state that nothing writes while the
  // configs run, so the configs run in parallel. Adding the startup classes
  // stays serial below: two configs can include the same method, and sizing a
  // method for that can simplify its CFG (`dex2oat_code_units`).
  std::vector<const BaselineProfileConfigMap::value_type*> selected_configs;
  for (const auto& entry : UnorderedIterable(configs)) {
    const auto& [config_name, config] = entry;
    // If we're not using this as the final pass of baseline profiles, just
    // continue on all configs that aren't the default
    if (!config.options.use_final_redex_generated_profile &&
        config_name != DEFAULT_BASELINE_PROFILE_CONFIG_NAME) {
      continue;
    }
    selected_configs.push_back(&entry);
  }
  auto profiles = workqueue_map<BaselineProfile>(
      selected_configs.size(), [&](size_t index, BaselineProfile& profile) {
        const auto& [config_name, config] = *selected_configs[index];
        profile = select_config_profile(config_name, config, method_profiles,
                                        method_candidates, class_candidates);
      });

  UnorderedMap<std::string, BaselineProfile> baseline_profiles;
  BaselineProfile manual_baseline_profile;
  for (size_t index = 0; index < selected_configs.size(); ++index) {
    const auto& [config_name, config] = *selected_configs[index];
    auto& res = profiles[index];
    const bool is_default = config_name == DEFAULT_BASELINE_PROFILE_CONFIG_NAME;
    if (!is_default || config.options.use_final_redex_generated_profile) {
      if (config.options.include_all_startup_classes) {
        add_startup_class_methods(coldstart_classes, class_candidates, dex2oat,
                                  &res);
      }
      if (is_default) {
        baseline_profiles[config_name] = res;
      } else {
        baseline_profiles[config_name] = std::move(res);
      }
    }
    if (is_default) {
      manual_baseline_profile = std::move(res);
    }
  }
  if (apply_forced_flags) {
    apply_forced_method_flags(scope, &manual_baseline_profile);
    for (auto& [_, profile] : UnorderedIterable(baseline_profiles)) {
      apply_forced_method_flags(scope, &profile);
    }
  }
  return {std::move(manual_baseline_profile), std::move(baseline_profiles)};
}

void BaselineProfile::load_classes(const Scope& scope,
                                   const ConfigFiles& config,
                                   const std::string& bp_name) {
  auto preprocessed_profile_name =
      config.get_preprocessed_baseline_profile_file(bp_name);

  if (preprocessed_profile_name.empty()) {
    return;
  }

  // Classes may have been obfuscated. For simplicity create a map
  // ahead of time. We cannot rely on deobfuscated name lookup to be enabled.
  UnorderedMap<std::string_view, DexClass*> unobf_to_type;
  walk::classes(scope, [&](DexClass* cls) {
    const auto* deobf = cls->get_deobfuscated_name_or_null();
    if (deobf != nullptr) {
      unobf_to_type.emplace(deobf->str(), cls);
    } else {
      unobf_to_type.emplace(cls->get_name()->str(), cls);
    }
  });

  std::ifstream preprocessed_profile{preprocessed_profile_name};
  std::string current_line;
  std::vector<std::string> stable_rows;
  while (std::getline(preprocessed_profile, current_line)) {
    if (current_line.empty() || current_line[0] != 'L') {
      continue;
    }
    // Resolve only a line that is exactly a stable name in descriptor form. Any
    // other line, such as a name with a trailing comment, is looked up by name.
    if (stable_class_key::StableName::parse_descriptor(current_line)
            .has_value()) {
      stable_rows.push_back(std::move(current_line));
      continue;
    }

    auto it = unobf_to_type.find(current_line);
    if (it == unobf_to_type.end() || it->second->is_external()) {
      unmatched_classes.emplace(std::move(current_line));
    } else {
      classes.emplace(it->second);
    }
  }
  if (stable_rows.empty()) {
    return;
  }
  // Unresolved stable-name lines are dropped and counted, never written to
  // the profile.
  auto resolutions =
      config.resolve_stable_names("baseline_profile." + bp_name, stable_rows,
                                  stable_class_key::ResolveMode::ALL_STEPS);
  // A stable-name match refers to an input class. Add its surviving class if it
  // is still in scope. Unlike an unmatched literal line, a removed match does
  // not contribute text to the output profile.
  UnorderedSet<const DexClass*> in_scope(scope.begin(), scope.end());
  for (const auto& [_, res] : resolutions) {
    for (const auto* cls : res.classes) {
      auto* current = type_class(ConfigFiles::current_type(cls));
      if (current != nullptr && in_scope.contains(current) &&
          !current->is_external()) {
        classes.emplace(current);
      }
    }
  }
}

void BaselineProfile::transitively_close_classes(const Scope& scope) {
  // This may not be the most efficient implementation but it is simple and
  // uses common functionality.

  UnorderedSet<const DexType*> closed_types;

  unordered_for_each(classes, [&](auto* cls_def) {
    if (cls_def->is_external()) {
      return;
    }

    cls_def->gather_load_types(closed_types);
  });

  // Filter out classes that are not in the scope. For speed that requires
  // temporary storage. Consider removing this.

  UnorderedSet<const DexClass*> class_defs;
  unordered_for_each(closed_types, [&](auto* type) {
    auto* cls_def = type_class_internal(type);
    if (cls_def == nullptr) {
      return;
    }
    class_defs.emplace(cls_def);
  });

  walk::classes(scope, [&](const auto* cls) {
    if (class_defs.count(cls)) {
      classes.emplace(cls);
    }
  });
}

} // namespace baseline_profiles
