/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "OptimizeEnums.h"

#include <algorithm>
#include <fstream>
#include <ostream>
#include <sstream>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "EnumAnalyzeGeneratedMethods.h"
#include "EnumClinitAnalysis.h"
#include "EnumTransformer.h"
#include "EnumUpcastAnalysis.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "InlineEnumValues.h"
#include "LiveRange.h"
#include "LoopInfo.h"
#include "MatchFlow.h"
#include "MethodProfiles.h"
#include "OptimizeEnumsAnalysis.h"
#include "OptimizeEnumsUnmap.h"
#include "OptimizeEnumsUnsafeType.h"
#include "PassManager.h"
#include "ProguardMap.h"
#include "Resolver.h"
#include "Show.h"
#include "Trace.h"
#include "Walkers.h"

/**
 * 1. The pass tries to remove synthetic switch map classes for enums
 * completely, by replacing the access to the lookup table with the use
 * of the enum ordinal itself.
 * Background of synthetic switch map classes:
 *   javac converts enum switches to a packed switch. In order to do this, for
 *   every use of an enum in a switch statement, an anonymous class is generated
 *   in the class the switch is defined. This class will contain ONLY lookup
 *   tables (array) as static fields and a static initializer.
 *
 * 2. Try to replace enum objects with boxed Integer objects based on static
 * analysis results. A profile can lack rows for the new helpers. Match its
 * pending rows after signature rewriting, when they can name a new helper
 * or a rewritten caller. Fill the helpers' remaining gaps from caller stats.
 *
 * The pass may run more than once in a pipeline. A later run checks the code
 * as the passes in between left it, with the same checks, and boxes the enums
 * that became safe. It sees the constants an earlier run boxed as plain
 * Integers, so it keeps an enum whose constants are compared by identity with
 * them. Each run creates its own holder classes (EnumUtilsHolders.h) and
 * replaces the redex-unsafe-enums.txt of the runs before it.
 */

namespace {

using namespace optimize_enums;

// Map the field holding the lookup table to its associated enum type.
using LookupTableToEnum = UnorderedMap<DexField*, DexType*>;

// Sets of types.  Intended to be sub-classes of Ljava/lang/Enum; but not
// guaranteed by the type.
using EnumTypes = UnorderedSet<DexType*>;

using GeneratedSwitchCases = optimize_enums::GeneratedSwitchCases;
using EnumFieldToOrdinal = optimize_enums::EnumFieldToOrdinal;

constexpr const char* METRIC_NUM_SYNTHETIC_CLASSES = "num_synthetic_classes";
constexpr const char* METRIC_NUM_LOOKUP_TABLES = "num_lookup_tables";
constexpr const char* METRIC_NUM_LOOKUP_TABLES_REMOVED =
    "num_lookup_tables_replaced";
constexpr const char* METRIC_NUM_ENUM_CLASSES = "num_candidate_enum_classes";
constexpr const char* METRIC_NUM_ENUM_OBJS = "num_erased_enum_objs";
constexpr const char* METRIC_NUM_INT_OBJS = "num_generated_int_objs";
constexpr const char* METRIC_NUM_SWITCH_EQUIV_FINDER_FAILURES =
    "num_switch_equiv_finder_failures";
constexpr const char* METRIC_NUM_CANDIDATE_GENERATED_METHODS =
    "num_candidate_generated_enum_methods";
constexpr const char* METRIC_NUM_REMOVED_GENERATED_METHODS =
    "num_removed_generated_enum_methods";

/**
 * Discover the mapping from enums to cases in lookup tables defined on
 * `generated_cls` by detecting the following patterns in its `<clinit>` (modulo
 * ordering and interleaved unrelated instructions):
 *
 *   sget-object               <lookup>
 *   move-result-pseudo-object v0
 *
 * Or:
 *
 *   new-array                 ..., [I
 *   move-result-pseudo-object v0
 *   sput-object               v0, <lookup>
 *
 * Followed by:
 *
 *   sget-object               <enum>
 *   move-result-pseudo-object v1
 *   invoke-virtual            {v1}, Ljava/lang/Enum;.ordinal:()I
 *   move-result               v2
 *   const                     v3, <kase>
 *   aput                      v3, v0, v2
 *
 * For each instance of the pattern found, a `generated_switch_cases` entry is
 * added:
 *
 *   generated_switch_cases[lookup][kase] = enum;
 */
void collect_generated_switch_cases(
    DexClass* generated_cls,
    cfg::ControlFlowGraph& clinit_cfg,
    const EnumTypes& collected_enums,
    GeneratedSwitchCases& generated_switch_cases) {
  mf::flow_t f;

  DexMethod* Enum_ordinal =
      resolve_method(DexMethod::get_method("Ljava/lang/Enum;.ordinal:()I"),
                     MethodSearch::Virtual);
  always_assert(Enum_ordinal);

  auto m_generated_field = m::has_field(
      m::member_of<DexFieldRef>(m::equals(generated_cls->get_type())));
  auto m_lookup = m::sget_object_(m_generated_field) || m::new_array_();
  auto m_sget_enum = m::sget_object_(m::has_field(
      m::member_of<DexFieldRef>(m::in<DexType*>(collected_enums))));
  auto m_invoke_ordinal = m::invoke_virtual_(m::has_method(
      m::resolve_method(MethodSearch::Virtual, m::equals(Enum_ordinal))));

  auto uniq = mf::alias | mf::unique;
  auto look = f.insn(m_lookup);
  auto gete = f.insn(m_sget_enum);
  auto kase = f.insn(m::const_());
  auto ordi = f.insn(m_invoke_ordinal).src(0, gete, uniq);
  auto aput = f.insn(m::aput_())
                  .src(0, kase, uniq)
                  .src(1, look, uniq)
                  .src(2, ordi, uniq);

  auto res = f.find(clinit_cfg, aput);

  UnorderedMap<IRInstruction*, IRInstruction*> new_array_to_sput;
  for (auto* insn_look : res.matching(look)) {
    if (opcode::is_new_array(insn_look->opcode())) {
      new_array_to_sput.emplace(insn_look, nullptr);
    }
  }

  // Some lookup tables are accessed fresh rather than via an sget-object, so
  // look at where the new arrays are put to determine the field.
  if (!new_array_to_sput.empty()) {
    mf::flow_t g;

    auto m_sput_lookup = m::sput_object_(m_generated_field);

    auto newa = g.insn(m::in<IRInstruction*>(new_array_to_sput));
    auto sput = g.insn(m_sput_lookup).src(0, newa, uniq);

    auto res_sputs = g.find(clinit_cfg, sput);
    for (auto* insn_sput : res_sputs.matching(sput)) {
      auto* insn_newa = res_sputs.matching(sput, insn_sput, 0).unique();
      new_array_to_sput[insn_newa] = insn_sput;
    }
  }

  for (auto* insn_aput : res.matching(aput)) {
    auto* insn_kase = res.matching(aput, insn_aput, 0).unique();
    auto* insn_look = res.matching(aput, insn_aput, 1).unique();
    auto* insn_ordi = res.matching(aput, insn_aput, 2).unique();
    auto* insn_gete = res.matching(ordi, insn_ordi, 0).unique();

    if (opcode::is_new_array(insn_look->opcode())) {
      // If the array being assigned to came from a new-array, look for the sput
      // it flowed into.
      insn_look = new_array_to_sput.at(insn_look);
      if (insn_look == nullptr) {
        // No switch reads an array stored in no field of the generated class,
        // as when RemoveUnusedFieldsPass removed the field of an unread table.
        continue;
      }
    }

    auto switch_case = insn_kase->get_literal();
    auto* lookup_table =
        resolve_field(insn_look->get_field(), FieldSearch::Static);
    auto* enum_field =
        resolve_field(insn_gete->get_field(), FieldSearch::Static);

    always_assert(lookup_table);
    always_assert(enum_field && is_enum(enum_field));
    always_assert_log(switch_case > 0,
                      "The generated SwitchMap should have positive keys");

    generated_switch_cases[lookup_table].emplace(switch_case, enum_field);
  }
}

class OptimizeEnums {
 public:
  OptimizeEnums(DexStoresVector& stores, ConfigFiles& conf)
      : m_stores(stores), m_pg_map(conf.get_proguard_map()) {
    m_scope = build_class_scope(stores);

    // Collect number of all enum classes.
    std::atomic<size_t> cnt{0};
    std::atomic<size_t> kotlin_enums{0};
    walk::parallel::classes(m_scope, [&](auto* klass) {
      if (is_enum(klass) && !klass->is_external()) {
        ++cnt;
        if (klass->rstate.is_cls_kotlin()) {
          ++kotlin_enums;
        }
      }
    });
    m_stats.num_all_enum_classes = cnt.load();
    m_stats.num_kotlin_enum_classes = kotlin_enums.load();
  }

  void remove_redundant_generated_classes() {
    auto generated_classes = collect_generated_classes();
    auto enum_field_to_ordinal = collect_enum_field_ordinals();

    EnumTypes collected_enums;
    for (const auto& pair : UnorderedIterable(enum_field_to_ordinal)) {
      collected_enums.emplace(pair.first->get_class());
    }

    LookupTableToEnum lookup_table_to_enum;
    GeneratedSwitchCases generated_switch_cases;

    for (const auto& generated_cls : generated_classes) {
      auto* generated_clinit = generated_cls->get_clinit();
      cfg::ControlFlowGraph& clinit_cfg = generated_clinit->get_code()->cfg();

      associate_lookup_tables_to_enums(generated_cls, clinit_cfg,
                                       collected_enums, lookup_table_to_enum);
      collect_generated_switch_cases(generated_cls, clinit_cfg, collected_enums,
                                     generated_switch_cases);

      // update stats.
      m_stats.num_lookup_tables += generated_cls->get_sfields().size();
    }

    remove_generated_classes_usage(enum_field_to_ordinal,
                                   generated_switch_cases);
  }

  void stats(PassManager& mgr) {
    const auto& report = [&mgr](const char* name, size_t stat) {
      mgr.set_metric(name, stat);
      TRACE(ENUM, 1, "\t%s : %zu", name, stat);
    };
    report(METRIC_NUM_SYNTHETIC_CLASSES, m_stats.num_synthetic_classes);
    report(METRIC_NUM_LOOKUP_TABLES, m_stats.num_lookup_tables);
    report(METRIC_NUM_LOOKUP_TABLES_REMOVED, m_lookup_tables_replaced.size());
    report(METRIC_NUM_ENUM_CLASSES, m_stats.num_enum_classes);
    report(METRIC_NUM_ENUM_OBJS, m_stats.num_enum_objs);
    report(METRIC_NUM_INT_OBJS, m_stats.num_int_objs);
    report(METRIC_NUM_SWITCH_EQUIV_FINDER_FAILURES,
           m_stats.num_switch_equiv_finder_failures);
    report(METRIC_NUM_CANDIDATE_GENERATED_METHODS,
           m_stats.num_candidate_generated_methods);
    report(METRIC_NUM_REMOVED_GENERATED_METHODS,
           m_stats.num_removed_generated_methods);
    report("num_all_enum_classes", m_stats.num_all_enum_classes);
    report("num_all_kotlin_enum_classes", m_stats.num_kotlin_enum_classes);
    report("num_ordinal_collected", m_stats.num_ordinal_collected);
    report("num_ordinal_bail_no_clinit", m_stats.num_ordinal_bail_no_clinit);
    report("num_ordinal_bail_ctor_no_code",
           m_stats.num_ordinal_bail_ctor_no_code);
    report("num_ordinal_bail_non_unique_delegate",
           m_stats.num_ordinal_bail_non_unique_delegate);
    report("num_ordinal_bail_no_unique_param",
           m_stats.num_ordinal_bail_no_unique_param);
    report("num_ordinal_bail_ctor_delegation_cycle",
           m_stats.num_ordinal_bail_ctor_delegation_cycle);
    report("num_ordinal_bail_sfield_unknown",
           m_stats.num_ordinal_bail_sfield_unknown);
    report("num_ordinal_bail_unknown_ctor_arg",
           m_stats.num_ordinal_bail_unknown_ctor_arg);
  }

  /**
   * Replace enum with Boxed Integer object
   */
  void replace_enum_with_int(PassManager& mgr,
                             optimize_enums::Config& config,
                             ConfigFiles& conf,
                             UnorderedMap<UnsafeType, size_t>& unsafe_counts) {
    const bool support_kt_19_enum_entries = config.support_kt_19_enum_entries;
    const auto override_graph = method_override_graph::build_graph(m_scope);
    config.override_graph = override_graph.get();
    calculate_param_summaries(m_scope, *override_graph,
                              &config.param_summary_map);

    auto base_enum_check = [](const DexClass* cls) {
      return is_enum(cls) && !cls->is_external();
    };

    /**
     * An enum is safe if it is not external and its constructors are simple
     * enum constructors or, with `box_enums_with_delegating_ctors`, delegate to
     * one, and only one calls `Enum.<init>` unless
     * `box_enums_with_several_ctors`. Static fields, primitive or string
     * instance fields, other instance fields with
     * `box_enums_with_object_fields`, virtual methods and, with
     * `box_enums_with_interfaces`, interfaces are safe: the usage analysis
     * rejects an enum that code uses as one of its interfaces.
     */

    always_assert(config.override_graph != nullptr);
    optimize_enums::ConstantReadSummaries reads(*config.override_graph);
    auto is_safe_enum = [this, &base_enum_check, support_kt_19_enum_entries,
                         &config,
                         &reads](const DexClass* cls, UnsafeTypes& utypes) {
      if (!base_enum_check(cls)) {
        return false;
      }

      if (!is_final(cls)) {
        utypes.insert(UnsafeType::kNotFinal);
      }
      // Relies on L10: unless a keep rule without allowshrinking keeps an enum,
      // code supplied at runtime creates no instance of it, so its constants
      // are its only instances.
      if (!can_delete(cls)) {
        utypes.insert(UnsafeType::kCannotDelete);
      }
      if (!config.box_enums_with_interfaces &&
          !cls->get_interfaces()->empty()) {
        utypes.insert(UnsafeType::kHasInterfaces);
      }
      const bool allow_entries =
          support_kt_19_enum_entries &&
          DexType::get_type(optimize_enums::KT_ENUM_ENTRIES_TYPE) != nullptr;
      if (!only_has_expected_static_synth_fields(
              cls, allow_entries, config.box_enums_without_values_array)) {
        utypes.insert(allow_entries ? UnsafeType::kUnexpectedSynthFields
                                    : UnsafeType::kMoreThanOneSynthField);
      }

      // The transformation deletes the enum constants and the synthetic
      // fields, `$VALUES` and Kotlin's `$ENTRIES`. A keep rule preserves such a
      // field for code Redex does not see, such as JNI or reflection.
      const auto synth_access = optimize_enums::synth_access();
      for (auto* sfield : cls->get_sfields()) {
        if ((optimize_enums::is_enum_constant(sfield) ||
             check_required_access_flags(synth_access, sfield->get_access())) &&
            !keep_allows_changes(sfield)) {
          utypes.insert(UnsafeType::kKeptConstantOrSynthField);
          break;
        }
      }

      const auto ctors = optimize_enums::analyze_enum_ctors(cls);
      if (!config.box_enums_with_several_ctors &&
          std::count_if(ctors.ordered.begin(), ctors.ordered.end(),
                        [](const CtorDelegation& delegation) {
                          return delegation.delegate ==
                                 method::java_lang_Enum_ctor();
                        }) > 1) {
        utypes.insert(UnsafeType::kMultipleCtors);
      } else if (!all_ctors_reach_simple_ctor(
                     ctors, config.box_enums_with_delegating_ctors)) {
        utypes.insert(UnsafeType::kComplexCtor);
      }

      // The transformation deletes the constructor and makes every instance
      // method static. A keep rule preserves a method's signature for code
      // Redex does not see, even when it lets Redex rename the method.
      for (const auto& dmethod : cls->get_dmethods()) {
        // Relies on L28: boxing deletes values() and valueOf(String) when only
        // blanket keep rules keep them. This also ignores a rule that names the
        // enum or requires an annotation and keeps them but not the class,
        // which is bug T301109925.
        if (is_static(dmethod)) {
          continue;
        }
        if (!can_rename(dmethod) || !can_delete(dmethod)) {
          utypes.insert(UnsafeType::kKeptDmethod);
          break;
        }
      }

      for (const auto& vmethod : cls->get_vmethods()) {
        if (!can_rename(vmethod) || !can_delete(vmethod)) {
          utypes.insert(UnsafeType::kKeptVmethod);
          break;
        }
      }

      const auto& ifields = cls->get_ifields();
      if (!config.box_enums_with_object_fields &&
          !std::all_of(ifields.begin(), ifields.end(), [](DexField* field) {
            auto* type = field->get_type();
            return type::is_primitive(type) || type == type::java_lang_String();
          })) {
        utypes.insert(UnsafeType::kComplexField);
      }

      if (utypes.empty()) {
        // Before the usage analysis, so that every enum that passes the checks
        // and the usage analysis is boxed, and redex-unsafe-enums.txt names the
        // check each rejected enum fails.
        auto result = optimize_enums::check_transformable(cls, config, &reads);
        if (const auto* blocker = std::get_if<UnsafeType>(&result)) {
          utypes.insert(*blocker);
        } else {
          config.enum_attributes.emplace(
              cls->get_type(),
              std::get<optimize_enums::EnumAttributes>(std::move(result)));
        }
      }

      return utypes.empty();
    };

    ConcurrentMap<const DexType*, UnsafeTypes> unsafe_enums;
    walk::parallel::classes(m_scope, [&config, is_safe_enum, &base_enum_check,
                                      &unsafe_enums](DexClass* cls) {
      if (base_enum_check(cls)) {
        UnsafeTypes utypes;
        if (is_safe_enum(cls, utypes)) {
          config.candidate_enums.insert(cls->get_type());
        } else {
          unsafe_enums.emplace(cls->get_type(), std::move(utypes));
        }
      }
    });

    // Need to remember to understand what was rejected.
    UnorderedSet<const DexType*> orig_candidates;
    insert_unordered_iterable(orig_candidates, config.candidate_enums);

    auto add_unsafe_usage = [&](const DexType* type, UnsafeType u) {
      // May be called in parallel.
      unsafe_enums.update(
          type, [&](auto, UnsafeTypes& utypes, auto) { utypes.insert(u); });
    };

    optimize_enums::reject_unsafe_enums(m_scope, &config, add_unsafe_usage);
    if (traceEnabled(ENUM, 4)) {
      for (const auto* cls : UnorderedIterable(config.candidate_enums)) {
        TRACE(ENUM, 4, "candidate_enum %s", SHOW(cls));
      }
    }

    for (const auto* t : UnorderedIterable(orig_candidates)) {
      if (config.candidate_enums.count_unsafe(t) == 0) {
        unsafe_enums.emplace_unsafe(t, UnsafeTypes{UnsafeType::kUsage});
      }
    }

    // Write unsafe enums to file. A later run of the pass may box an enum this
    // run rejects, so each run replaces the list of the runs before it.
    {
      std::ofstream ofs(conf.metafile("redex-unsafe-enums.txt"));
      auto unsafe_types =
          unordered_to_ordered_keys(unsafe_enums, compare_dextypes);
      for (const auto* t : unsafe_types) {
        const auto& unsafe_enums_at_t = unsafe_enums.at_unsafe(t);
        ofs << show(t) << ":" << unsafe_enums_at_t << "\n";
        for (auto u : unsafe_enums_at_t) {
          ++unsafe_counts[u];
        }
      }
    }

    auto stats = optimize_enums::transform_enums(mgr, config, &m_stores);
    size_t rows_added = 0;
    if (!stats.created_methods.empty()) {
      auto& profiles = conf.get_method_profiles();
      if (profiles.is_initialized()) {
        // The measured rows can name a new helper or a rewritten caller, so
        // resolve them after boxing but before filling any missing rows.
        profiles.process_unresolved_lines();
        if (profiles.has_stats()) {
          rows_added = profiles.derive_stats_from_callers(
              build_class_scope(m_stores), stats.created_methods);
        }
      }
    }
    mgr.incr_metric("num_derived_method_profile_stats", rows_added);
    m_stats.num_enum_objs = stats.num_erased_enum_objs;
    m_stats.num_int_objs = stats.num_int_objs;
    m_stats.num_enum_classes = config.candidate_enums.size();
  }

  /**
   * Remove the static methods `valueOf()` and `values()` when safe.
   */
  void remove_enum_generated_methods() {
    optimize_enums::EnumAnalyzeGeneratedMethods analyzer;

    ConcurrentSet<const DexType*> types_used_as_instance_fields;
    walk::parallel::classes(m_scope, [&](DexClass* cls) {
      // We conservatively reject all enums that are instance fields of
      // classes because we don't know if the classes will be serialized or
      // not.
      for (auto& ifield : cls->get_ifields()) {
        types_used_as_instance_fields.insert(
            type::make_element_type_if_array(ifield->get_type()));
      }
    });

    auto should_consider_enum = [&](DexClass* cls) {
      // Only consider enums that are final, not external, do not have
      // interfaces, and are not instance fields of any classes.
      // Relies on L28: values() and valueOf(String) may go when only blanket
      // keep rules keep them. This also ignores a rule that names the enum or
      // requires an annotation and keeps them but not the class, which is bug
      // T301109925.
      return is_enum(cls) && !cls->is_external() && is_final(cls) &&
             can_delete(cls) && cls->get_interfaces()->empty() &&
             (types_used_as_instance_fields.count(cls->get_type()) == 0u);
    };

    walk::parallel::classes(
        m_scope, [&should_consider_enum, &analyzer](DexClass* cls) {
          if (should_consider_enum(cls)) {
            auto& dmethods = cls->get_dmethods();
            auto valueof_mit = std::find_if(dmethods.begin(), dmethods.end(),
                                            optimize_enums::is_enum_valueof);
            auto values_mit = std::find_if(dmethods.begin(), dmethods.end(),
                                           optimize_enums::is_enum_values);
            if (valueof_mit != dmethods.end() && values_mit != dmethods.end()) {
              analyzer.consider_enum_type(cls->get_type(), *valueof_mit,
                                          *values_mit);
            }
          }
        });

    m_stats.num_candidate_generated_methods =
        analyzer.num_candidate_enum_methods();
    m_stats.num_removed_generated_methods = analyzer.transform_code(m_scope);
  }

 private:
  /**
   * The synthetic static fields must be the values array and, when
   * `allow_entries`, Kotlin's `$ENTRIES`, which kotlinc builds from the values
   * array, each at most once. Boxing deletes just these, so another one, like
   * javac's `$assertionsDisabled` once the values array was removed, must keep
   * the enum. Both are recognized by their types, since shrinkers that ran on a
   * library before Redex may have renamed them. When `allow_missing_values`,
   * an enum without `$ENTRIES` may have no values array: RemoveUnusedFieldsPass
   * deletes it once nothing reads it, as after an earlier OptimizeEnums run
   * deleted an unused `values()`.
   */
  bool only_has_expected_static_synth_fields(const DexClass* cls,
                                             bool allow_entries,
                                             bool allow_missing_values) {
    const auto synth_access = optimize_enums::synth_access();
    bool has_values = false;
    bool has_entries = false;
    for (auto* field : cls->get_sfields()) {
      if (!check_required_access_flags(synth_access, field->get_access())) {
        continue;
      }
      if (is_enum_values_field(field) && !has_values) {
        has_values = true;
      } else if (allow_entries && is_enum_entries(field) && !has_entries) {
        has_entries = true;
      } else {
        TRACE(ENUM, 2, "Unexpected synthetic field %s", SHOW(field));
        return false;
      }
    }
    if (!has_values && (has_entries || !allow_missing_values)) {
      TRACE(ENUM, 2, "No synthetic values field found on %s", SHOW(cls));
      return false;
    }
    return true;
  }

  /**
   * Returns true if the constructor invokes `Enum.<init>`, sets its instance
   * fields, and then returns. We want to make sure there are no side affects.
   *
   * SubEnum.<init>:(Ljava/lang/String;I[other parameters...])V
   * load-param * // multiple load parameter instructions
   * invoke-direct {} Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V
   * (iput|const) * // put/const instructions for instance fields
   * return-void
   */
  static bool is_simple_enum_constructor(const DexMethod* method) {
    const auto* params = method->get_proto()->get_args();
    if (!is_private(method) || params->size() < 2) {
      return false;
    }

    auto ii = InstructionIterable(method->get_code()->cfg());
    auto it = ii.begin();
    // Load parameter instructions.
    while (it != ii.end() && opcode::is_a_load_param(it->insn->opcode())) {
      ++it;
    }
    if (it == ii.end()) {
      return false;
    }

    // invoke-direct {} Ljava/lang/Enum;.<init>:(Ljava/lang/String;I)V
    if (!opcode::is_invoke_direct(it->insn->opcode())) {
      return false;
    } else {
      const DexMethodRef* ref = it->insn->get_method();
      // Enum.<init>
      if (ref->get_class() != type::java_lang_Enum() ||
          !method::is_constructor(ref)) {
        return false;
      }
    }
    if (++it == ii.end()) {
      return false;
    }

    auto is_iput_or_const = [](IROpcode opcode) {
      // `const-string` is followed by `move-result-pseudo-object`
      return opcode::is_an_iput(opcode) || opcode::is_a_literal_const(opcode) ||
             opcode == OPCODE_CONST_STRING ||
             opcode == IOPCODE_MOVE_RESULT_PSEUDO_OBJECT;
    };
    std::vector<IRInstruction*> iputs;
    while (it != ii.end() && is_iput_or_const(it->insn->opcode())) {
      if (opcode::is_an_iput(it->insn->opcode())) {
        iputs.push_back(it->insn);
      }
      ++it;
    }
    if (it == ii.end()) {
      return false;
    }

    // return-void is the last instruction
    if (!opcode::is_return_void(it->insn->opcode())) {
      return false;
    }
    ++it;
    if (it != ii.end()) {
      return false;
    }
    if (iputs.empty()) {
      return true;
    }
    const auto& cfg = method->get_code()->cfg();
    live_range::MoveAwareChains chains(cfg);
    return only_writes_own_fields(method, chains.get_use_def_chains(), iputs);
  }

  /**
   * Whether every iput writes an instance field of the constructor's own class
   * on `this`. Removing the constructor call from <clinit> would also remove
   * a write to any other object, which the program may observe.
   */
  static bool only_writes_own_fields(
      const DexMethod* method,
      const live_range::UseDefChains& use_def_chains,
      const std::vector<IRInstruction*>& iputs) {
    return std::all_of(iputs.begin(), iputs.end(), [&](IRInstruction* iput) {
      return optimize_enums::writes_own_field(method, use_def_chains, iput);
    });
  }

  /**
   * Whether `delegation` only computes the arguments of its call to another
   * constructor of its class from its parameters, without side effects or
   * loops, and passes on the instance under construction and its own name and
   * ordinal unchanged, like the synthetic constructor Kotlin generates for
   * default arguments:
   *
   * SubEnum.<init>:(Ljava/lang/String;IZILkotlin/jvm/internal/DefaultConstructorMarker;)V
   * load-param * // multiple load parameter instructions
   * and-int/lit v0, v_mask, 0x1
   * if-eqz v0, :skip
   * const v_flag, 0 // the default value
   * :skip
   * invoke-direct {v_this, ...} LSubEnum;.<init>:(Ljava/lang/String;IZ)V
   * return-void
   */
  static bool is_plain_delegation(const CtorDelegation& delegation) {
    const auto* ctor = delegation.ctor;
    // Defensive: accepts what javac and kotlinc emit, a private constructor
    // like a simple constructor's, or the synthetic constructor kotlinc
    // generates for default arguments.
    if (!is_private(ctor) && !is_synthetic(ctor)) {
      return false;
    }
    // Defensive: javac and kotlinc pass the instance, name and ordinal on
    // unchanged, though kotlinc may first move them to other registers.
    for (src_index_t src = 0; src < 3; ++src) {
      if (src >= delegation.src_params.size() ||
          delegation.src_params[src] != src) {
        return false;
      }
    }
    const auto& cfg = ctor->get_code()->cfg();
    // A delegation that may not finish would make boxing change whether
    // <clinit> finishes.
    if (loop_impl::LoopInfo(cfg).num_loops() != 0) {
      return false;
    }
    // Every heap write can throw, so allowing only instructions that cannot
    // throw also rules out side effects. A `const-string` throws only when the
    // string cannot be allocated; simple constructors accept it too.
    auto ii = cfg::ConstInstructionIterable(cfg);
    return std::all_of(ii.begin(), ii.end(), [&](const MethodItemEntry& mie) {
      const auto op = mie.insn->opcode();
      return mie.insn == delegation.call || !opcode::can_throw(op) ||
             op == OPCODE_CONST_STRING;
    });
  }

  /**
   * Returns true if the analysis of the enum's constructors succeeded and
   * every one is simple or, when `follow_delegations`, reaches a simple one
   * through plain delegations (see is_plain_delegation).
   * Delegating constructors that call each other in a cycle, which only
   * hand-written bytecode can contain, never reach a simple constructor.
   */
  static bool all_ctors_reach_simple_ctor(const EnumCtors& ctors,
                                          bool follow_delegations) {
    if (ctors.result != CtorAnalysisResult::Success || ctors.ordered.empty()) {
      return false;
    }
    // Each delegate comes before the constructors delegating to it.
    UnorderedSet<const DexMethod*> reaching;
    for (const auto& delegation : ctors.ordered) {
      const bool reaches = delegation.delegate == method::java_lang_Enum_ctor()
                               ? is_simple_enum_constructor(delegation.ctor)
                               : follow_delegations &&
                                     reaching.contains(delegation.delegate) &&
                                     is_plain_delegation(delegation);
      if (!reaches) {
        return false;
      }
      reaching.insert(delegation.ctor);
    }
    return true;
  }

  /**
   * We determine which classes are generated based on:
   * - classes that only have 1 dmethods: <clinit>
   * - no instance fields, nor virtual methods
   * - all static fields match `$SwitchMap$<enum_path>`
   */
  std::vector<DexClass*> collect_generated_classes() {
    std::vector<DexClass*> generated_classes;

    for (const auto& cls : m_scope) {
      auto& sfields = cls->get_sfields();
      const auto all_sfield_names_contain = [&sfields](const char* sub) {
        return std::all_of(
            sfields.begin(), sfields.end(), [sub](DexField* sfield) {
              const auto& deobfuscated_name =
                  sfield->get_deobfuscated_name_or_empty();
              const std::string_view name = deobfuscated_name.empty()
                                                ? sfield->get_name()->str()
                                                : deobfuscated_name;
              return name.find(sub) != std::string::npos;
            });
      };

      // We expect the generated classes to ONLY contain the lookup tables
      // and the static initializer (<clinit>)
      //
      // Lookup tables for Java Enums all contain $SwitchMap$ in the field name
      // and lookup tables for Kotlin Enums all contain $EnumSwitchMapping$ in
      // the field name.  The two are not expected to mix in a single generated
      // class.
      if (!sfields.empty() && cls->get_dmethods().size() == 1 &&
          cls->get_vmethods().empty() && cls->get_ifields().empty()) {
        if (all_sfield_names_contain("$SwitchMap$") ||
            all_sfield_names_contain("$EnumSwitchMapping$")) {
          generated_classes.emplace_back(cls);
          TRACE(ENUM, 4, "generated cls %s", SHOW(cls));
        }
      }
    }

    // Update stats.
    m_stats.num_synthetic_classes = generated_classes.size();

    return generated_classes;
  }

  EnumFieldToOrdinal collect_enum_field_ordinals() {
    EnumFieldToOrdinal enum_field_to_ordinal;

    for (const auto& cls : m_scope) {
      if (is_enum(cls)) {
        collect_enum_field_ordinals(cls, enum_field_to_ordinal);
      }
    }

    return enum_field_to_ordinal;
  }

  /**
   * Collect enum fields to ordinal, if <clinit> is defined.
   */
  void collect_enum_field_ordinals(const DexClass* cls,
                                   EnumFieldToOrdinal& enum_field_to_ordinal) {
    if (cls == nullptr) {
      return;
    }

    auto* clinit = cls->get_clinit();
    if ((clinit == nullptr) || (clinit->get_code() == nullptr)) {
      ++m_stats.num_ordinal_bail_no_clinit;
      return;
    }

    const auto ctors = optimize_enums::analyze_enum_ctors(cls);
    switch (ctors.result) {
    case CtorAnalysisResult::Success:
      break;
    case CtorAnalysisResult::CtorNoCode:
      ++m_stats.num_ordinal_bail_ctor_no_code;
      return;
    case CtorAnalysisResult::NonUniqueDelegate:
      ++m_stats.num_ordinal_bail_non_unique_delegate;
      return;
    case CtorAnalysisResult::DelegationCycle:
      ++m_stats.num_ordinal_bail_ctor_delegation_cycle;
      return;
    }
    const auto ctor_to_arg_ordinal = optimize_enums::find_ordinal_params(ctors);
    if (!ctor_to_arg_ordinal) {
      ++m_stats.num_ordinal_bail_no_unique_param;
      return;
    }

    optimize_enums::OptimizeEnumsAnalysis analysis(cls, *ctor_to_arg_ordinal);
    if (analysis.collect_ordinals(enum_field_to_ordinal)) {
      ++m_stats.num_ordinal_collected;
    } else {
      ++m_stats.num_ordinal_bail_sfield_unknown;
      if (analysis.had_unknown_ordinal_arg()) {
        ++m_stats.num_ordinal_bail_unknown_ctor_arg;
      }
    }
  }

  /**
   * Removes the usage of the generated lookup table, by rewriting switch cases
   * based on enum ordinals.
   *
   * The initial switch looks like:
   *
   * switch (enum_element) {
   *  case enum_0:
   *    // do something
   *  case enum_7:
   *    // do something
   * }
   *
   * which was re-written to:
   *
   * switch (int_element) {
   *  case 1:
   *    // do something for enum_0
   *  case 2:
   *    // do something for enum_7
   * }
   *
   * which we are changing to:
   *
   * switch (ordinal_element) {
   *  case 0:
   *    // do something for enum_0
   *  case 7:
   *    // do something for enum_7
   * }
   */
  void remove_generated_classes_usage(
      const EnumFieldToOrdinal& enum_field_to_ordinal,
      const GeneratedSwitchCases& generated_switch_cases) {

    const optimize_enums::OptimizeEnumsUnmap unmap(enum_field_to_ordinal,
                                                   generated_switch_cases);

    walk::parallel::code(m_scope, [&](DexMethod* method, IRCode& code) {
      if (method->rstate.no_optimizations()) {
        return;
      }
      cfg::ControlFlowGraph& cfg = code.cfg();
      cfg.calculate_exit_block();
      unmap.unmap_switchmaps(cfg);
    });
  }

  /**
   * In the following example, `lookup_table` corresponds to `$SwitchMap$Foo`,
   * and `clinit_cfg` is expected to be the body of the static initializer:
   *
   *   private static class $1 {
   *     public static final synthetic int[] $SwitchMap$Foo;
   *     static {
   *       $SwitchMap$Foo = new int[Foo.values().length];
   *       $SwitchMap$Foo[Foo.Bar.ordinal()] = 1;
   *       $SwitchMap$Foo[Foo.Baz.ordinal()] = 2;
   *       // ...
   *     }
   *   }
   *
   * This function finds the enum class corresponding to `lookup_table` (`Foo`
   * in the example) by tracing back from its initialization:
   *
   *   invoke-static             {}, LFoo;.values:()[LFoo;   <- Find this,
   *   move-result-object        v0
   *   array-length              v0
   *   move-result-pseudo        v1
   *   new-array                 v1
   *   move-result-pseudo-object v2
   *   sput-object               v2, $1;.$SwitchMap$Foo:[I   <- Starting here.
   *
   * Populates `mapping` with all the Enum types corresponding to lookup table
   * fields initialised in the provided CFG.
   */
  void associate_lookup_tables_to_enums(DexClass* generated_cls,
                                        cfg::ControlFlowGraph& clinit_cfg,
                                        const EnumTypes& collected_enums,
                                        LookupTableToEnum& mapping) {
    mf::flow_t f;

    auto m_invoke_values = m::invoke_static_(m::has_method(
        m::named<DexMethodRef>("values") &&
        m::member_of<DexMethodRef>(m::in<DexType*>(collected_enums))));
    auto m_sput_lookup = m::sput_object_(m::has_field(
        m::member_of<DexFieldRef>(m::equals(generated_cls->get_type()))));

    auto uniq = mf::alias | mf::unique;
    auto vals = f.insn(m_invoke_values);
    auto alen = f.insn(m::array_length_()).src(0, vals, uniq);
    auto newa = f.insn(m::new_array_()).src(0, alen, uniq);
    auto sput = f.insn(m_sput_lookup).src(0, newa, uniq);

    auto res = f.find(clinit_cfg, sput);
    for (auto* insn_sput : res.matching(sput)) {
      auto* insn_newa = res.matching(sput, insn_sput, 0).unique();
      auto* insn_alen = res.matching(newa, insn_newa, 0).unique();
      auto* insn_vals = res.matching(alen, insn_alen, 0).unique();
      always_assert(insn_vals && "sput only valid if unique vals exists.");

      auto* lookup_field =
          resolve_field(insn_sput->get_field(), FieldSearch::Static);
      auto* enum_type = insn_vals->get_method()->get_class();

      always_assert(lookup_field);
      mapping.emplace(lookup_field, enum_type);
    }
  }

  Scope m_scope;
  DexStoresVector& m_stores;

  struct Stats {
    size_t num_synthetic_classes{0};
    size_t num_lookup_tables{0};
    size_t num_enum_classes{0};
    size_t num_enum_objs{0};
    size_t num_int_objs{0};
    std::atomic<size_t> num_switch_equiv_finder_failures{0};
    size_t num_candidate_generated_methods{0};
    size_t num_removed_generated_methods{0};
    size_t num_all_enum_classes{0};
    size_t num_kotlin_enum_classes{0};
    // Per-reason attribution for collect_enum_field_ordinals(). Each enum
    // class is counted in exactly one of these (or in none, if cls is null
    // or not actually an enum).
    size_t num_ordinal_collected{0};
    size_t num_ordinal_bail_no_clinit{0};
    size_t num_ordinal_bail_ctor_no_code{0};
    size_t num_ordinal_bail_non_unique_delegate{0};
    size_t num_ordinal_bail_no_unique_param{0};
    size_t num_ordinal_bail_ctor_delegation_cycle{0};
    size_t num_ordinal_bail_sfield_unknown{0};
    // Sub-counter of num_ordinal_bail_sfield_unknown: the bail was caused
    // (at least in part) by an invoke-direct to an enum ctor whose ordinal
    // argument was not a known constant.
    size_t num_ordinal_bail_unknown_ctor_arg{0};
  };
  Stats m_stats;

  ConcurrentSet<DexField*> m_lookup_tables_replaced;
  const ProguardMap& m_pg_map;
};

} // namespace

namespace optimize_enums {

void OptimizeEnumsPass::bind_config() {
  bind("max_enum_size", 100, m_max_enum_size,
       "The maximum number of enum field substitutions that each run of the "
       "pass generates and stores in primary dex.");
  bind("enum_utils_split_size", 0u, m_enum_utils_split_size,
       "When positive, put each block of this many boxed values into its own "
       "holder class, so that the runtime boxes a block only when code first "
       "reads one of its values. 128 keeps exactly the values that "
       "Integer.valueOf caches in the first holder. 0 keeps every value in one "
       "holder class.");
  bind("break_reference_equality_allowlist", {}, m_enum_to_integer_allowlist,
       "A allowlist of enum classes that may have more than `max_enum_size` "
       "enum fields, try to erase them without considering reference equality "
       "of the enum objects. Do not add enums to the allowlist!");
  bind("skip_sanity_check", false, m_skip_sanity_check, "May skip some check.");
  bind("support_kt_19_enum_entries", false, m_support_kt_19_enum_entries,
       "Try to optimize Kotlin 1.9 Enums with EnumEntries feature.");
  bind("inline_enum_values", false, m_inline_enum_values,
       "Inline the synthetic $values() method javac 15+ emits back into "
       "<clinit> and delete it, restoring the pre-JDK-15 enum shape to reduce "
       "dex size.");
  bind("box_enums_with_interfaces", false, m_box_enums_with_interfaces,
       "Box enums that implement interfaces; an enum that code uses as one of "
       "its interfaces stays an enum.");
  bind("box_enums_with_computed_fields", false,
       m_box_enums_with_computed_fields,
       "Box enums whose primitive or String instance fields get values that "
       "the analysis of the class initializer cannot tell, like computed "
       "ones; their values are kept in arrays.");
  bind("box_enums_with_object_fields", false, m_box_enums_with_object_fields,
       "Box enums with instance fields of types other than primitives and "
       "String; their values are kept in arrays. Works without "
       "box_enums_with_computed_fields.");
  bind("box_enums_with_several_ctors", false, m_box_enums_with_several_ctors,
       "Box enums with more than one constructor that calls Enum.<init>.");
  bind("box_enums_with_delegating_ctors", false,
       m_box_enums_with_delegating_ctors,
       "Box enums with constructors that delegate to another constructor of "
       "their class without side effects, like the one Kotlin generates for "
       "default arguments. An enum with several constructors that call "
       "Enum.<init> also needs box_enums_with_several_ctors.");
  bind("box_enums_without_values_array", false,
       m_box_enums_without_values_array,
       "Box enums whose values array was deleted, as RemoveUnusedFieldsPass "
       "does once nothing reads it; Kotlin enums with an entries field still "
       "need it.");
}

void OptimizeEnumsPass::run_pass(DexStoresVector& stores,
                                 ConfigFiles& conf,
                                 PassManager& mgr) {
  if (m_inline_enum_values) {
    auto stats = inline_enum_values::run(build_class_scope(stores));
    mgr.set_metric("inline_enum_values.enums", stats.enums);
    mgr.set_metric("inline_enum_values.changed", stats.changed);
    mgr.set_metric("inline_enum_values.ineligible", stats.ineligible);
    mgr.set_metric("inline_enum_values.inline_failed", stats.inline_failed);
  }

  OptimizeEnums opt_enums(stores, conf);
  opt_enums.remove_redundant_generated_classes();
  UnorderedMap<UnsafeType, size_t> unsafe_counts;
  if (m_max_enum_size > 0) {
    optimize_enums::Config config(m_max_enum_size);
    config.enum_utils_split_size = m_enum_utils_split_size;
    config.skip_sanity_check = m_skip_sanity_check;
    config.support_kt_19_enum_entries = m_support_kt_19_enum_entries;
    config.box_enums_with_interfaces = m_box_enums_with_interfaces;
    config.box_enums_with_computed_fields = m_box_enums_with_computed_fields;
    config.box_enums_with_object_fields = m_box_enums_with_object_fields;
    config.box_enums_with_several_ctors = m_box_enums_with_several_ctors;
    config.box_enums_with_delegating_ctors = m_box_enums_with_delegating_ctors;
    config.box_enums_without_values_array = m_box_enums_without_values_array;
    config.create_init_class_insns = conf.create_init_class_insns();
    const auto min_sdk = mgr.get_redex_options().min_sdk;
    if (conf.get_android_sdk_api_file(min_sdk)) {
      config.min_sdk_api = &conf.get_android_sdk_api(min_sdk);
    } else {
      mgr.incr_metric("min_sdk_no_file", 1);
      TRACE(ENUM, 2, "Android SDK API %d file cannot be found.", min_sdk);
    }
    const XStoreRefs xstores(stores, conf.normal_primary_dex());
    config.xstores = &xstores;
    config.breaking_reference_equality_allowlist.insert(
        m_enum_to_integer_allowlist.begin(), m_enum_to_integer_allowlist.end());
    opt_enums.replace_enum_with_int(mgr, config, conf, unsafe_counts);
  }
  opt_enums.remove_enum_generated_methods();
  opt_enums.stats(mgr);
  for (auto& p : UnorderedIterable(unsafe_counts)) {
    std::ostringstream oss;
    oss << "reason." << p.first;
    mgr.set_metric(oss.str(), p.second);
  }
}

static OptimizeEnumsPass s_pass;

} // namespace optimize_enums
