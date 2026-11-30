/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "PrintKotlinStats.h"

#include "AtomicFieldUpdaters.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "KotlinLambdaAnalyzer.h"
#include "KotlinNullCheckMethods.h"
#include "MethodProfiles.h"
#include "MethodUtil.h"
#include "PassManager.h"
#include "ReachableClasses.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "UniqueMethodTracker.h"
#include "Walkers.h"

namespace {
constexpr const char* LAZY_SIGNATURE = "Lkotlin/Lazy;";
constexpr const char* R_PROP_SIGNATURE = "Lkotlin/properties/ReadProperty;";
constexpr const char* W_PROP_SIGNATURE = "Lkotlin/properties/WriteProperty;";
constexpr const char* RW_PROP_SIGNATURE =
    "Lkotlin/properties/ReadWriteProperty;";
constexpr const char* KPROPERTY_ARRAY = "[Lkotlin/reflect/KProperty;";
constexpr const char* KOTLIN_LAMBDA = "Lkotlin/jvm/internal/Lambda;";
constexpr const char* CONTINUATION_IMPL =
    "Lkotlin/coroutines/jvm/internal/ContinuationImpl;";

// Check if cls is from Kotlin source
bool is_kotlin_class(DexClass* cls) {
  const auto* src_string = cls->get_source_file();
  return (src_string != nullptr) && src_string->str().ends_with(".kt");
}

// Check cls name is in anonymous format
// Anonymous cls name ends with \$[0-9]*
bool is_anonymous(std::string_view name) {
  auto last = name.find_last_of('$');
  if (last == std::string::npos) {
    return false;
  }
  // Except for the ; at the end
  for (size_t i = last + 1; i < name.length() - 1; ++i) {
    if (name[i] < '0' || name[i] > '9') {
      return false;
    }
  }
  return true;
}

bool is_kotlin_default_arg_method(const DexMethod& method) {
  const auto* args = method.get_proto()->get_args();
  // The last two args are the defaults bitset and an unused Object.
  return method.get_name()->str().ends_with("$default") && args->size() > 2 &&
         args->at(args->size() - 1) ==
             DexType::get_type("Ljava/lang/Object;") &&
         args->at(args->size() - 2) == DexType::get_type("I");
}

bool is_composable_method(const DexMethod* method) {
  const auto* anno_set = method->get_anno_set();
  if (anno_set == nullptr) {
    return false;
  }
  std::vector<const DexType*> types;
  anno_set->gather_types(types);
  return std::find(types.begin(), types.end(),
                   DexType::get_type(
                       "Landroidx/compose/runtime/Composable;")) != types.end();
}

// Check if a method is hot based on call_count threshold.
// Returns false if method_profiles is null or has no stats.
bool is_method_hot_by_call_count(
    const DexMethod* method,
    const method_profiles::MethodProfiles* method_profiles,
    float call_count_threshold) {
  if (method_profiles == nullptr || !method_profiles->has_stats()) {
    return false;
  }
  for (const auto& [interaction_id, stats_map] :
       method_profiles->all_interactions()) {
    auto it = stats_map.find(method);
    if (it != stats_map.end() && it->second.call_count > call_count_threshold) {
      return true;
    }
  }
  return false;
}

constexpr float kHotDefaultArgCallCountThreshold = 5.0f;

// Wrapper for hot default arg detection using fixed threshold.
bool is_hot_default_arg_by_call_count(
    const DexMethod* method,
    const method_profiles::MethodProfiles* method_profiles) {
  return is_method_hot_by_call_count(method, method_profiles,
                                     kHotDefaultArgCallCountThreshold);
}

// Check if a virtual method references its 'this' parameter in any
// instruction source register.
bool virtual_method_uses_this(const DexMethod* method) {
  const auto* code = method->get_code();
  if (code == nullptr || !code->cfg_built()) {
    return false;
  }
  const auto& cfg = code->cfg();
  auto first = cfg.entry_block()->get_first_insn();
  if (first == cfg.entry_block()->end()) {
    return false;
  }
  if (first->insn->opcode() != IOPCODE_LOAD_PARAM_OBJECT) {
    return false;
  }
  auto this_reg = first->insn->dest();
  for (const auto& mie : cfg::ConstInstructionIterable(cfg)) {
    for (unsigned i = 0; i < mie.insn->srcs_size(); i++) {
      if (this_reg == mie.insn->src(i)) {
        return true;
      }
    }
  }
  return false;
}

} // namespace

// Setup types/strings needed for the pass
void PrintKotlinStats::setup() {
  kotlin_nullcheck_wrapper::get_kotlin_param_null_assertions(
      m_kotlin_param_null_assertions);
  kotlin_nullcheck_wrapper::get_kotlin_expr_null_assertions(
      m_kotlin_expr_null_assertions);
  kotlin_nullcheck_wrapper::get_kotlin_notnull_assertions(
      m_kotlin_notnull_assertions);
  m_kotlin_areequal = method::kotlin_jvm_internal_Intrinsics_areEqual();
  m_kotlin_compare_int =
      DexMethod::get_method("Lkotlin/jvm/internal/Intrinsics;.compare:(II)I");
  m_kotlin_compare_long =
      DexMethod::get_method("Lkotlin/jvm/internal/Intrinsics;.compare:(JJ)I");
  m_kotlin_lambdas_base = DexType::get_type(KOTLIN_LAMBDA);
  m_kotlin_coroutin_continuation_base = DexType::get_type(CONTINUATION_IMPL);
  m_instance = DexString::make_string("INSTANCE");
  // Build descriptors for kotlin.jvm.functions.Function<i>.invoke at arities
  // 0-22, plus the vararg FunctionN.invoke(Object[]) for arities >= 23.
  std::string args;
  for (size_t i = 0; i < 23; ++i) {
    std::string desc = "Lkotlin/jvm/functions/Function" + std::to_string(i) +
                       ";.invoke:(" + args + ")Ljava/lang/Object;";
    m_kotlin_function_invokes[i] = DexMethod::get_method(desc);
    args += "Ljava/lang/Object;";
  }
  m_kotlin_function_invokes[23] = DexMethod::get_method(
      "Lkotlin/jvm/functions/FunctionN;"
      ".invoke:([Ljava/lang/Object;)Ljava/lang/Object;");
  m_atomic_field_updaters = atomic_field_updaters::present_types();
  m_new_updater = atomic_field_updaters::new_updater_name();
}

// Annotate Kotlin classes before StripDebugInfoPass removes it
void PrintKotlinStats::eval_pass(DexStoresVector& stores,
                                 ConfigFiles&,
                                 PassManager&) {
  Scope scope = build_class_scope(stores);
  walk::parallel::classes(scope, [&](DexClass* cls) {
    if (is_kotlin_class(cls)) {
      cls->rstate.set_cls_kotlin();
    }
  });
}

void PrintKotlinStats::run_pass(DexStoresVector& stores,
                                ConfigFiles& conf,
                                PassManager& mgr) {
  // Run setup here (not in eval_pass) so that wrapper methods created by
  // earlier passes (e.g., $WrCheckParameter_V1_4 from
  // RemoveNullcheckStringArgPass) are picked up by get_method() lookups.
  // eval_pass only tags Kotlin classes via source file name, which doesn't
  // depend on anything setup() initializes.
  setup();
  Scope scope = build_class_scope(stores);
  UnorderedSet<DexType*> delegate_types{
      DexType::get_type(KPROPERTY_ARRAY),
      DexType::get_type(R_PROP_SIGNATURE),
      DexType::get_type(W_PROP_SIGNATURE),
      DexType::get_type(RW_PROP_SIGNATURE),
  };
  UnorderedSet<DexType*> lazy_delegate_types{
      DexType::get_type(LAZY_SIGNATURE),
  };

  // Handle methods
  m_stats = walk::parallel::methods<Stats>(
      scope, [&](DexMethod* method) { return handle_method(method); });

  // Handle fields
  // Count delegated properties
  walk::fields(scope, [&](DexField* field) {
    auto* typ = field->get_type();
    if (lazy_delegate_types.count(typ) != 0u) {
      m_stats.kotlin_lazy_delegates++;
    }
    if (delegate_types.count(typ) != 0u) {
      m_stats.kotlin_delegates++;
    }
  });

  // Handle classes
  auto& method_profiles = conf.get_method_profiles();
  const method_profiles::MethodProfiles* method_profiles_ptr =
      method_profiles.has_stats() ? &method_profiles : nullptr;
  UniqueMethodTracker unique_lambda_tracker;
  std::mutex mtx;
  walk::parallel::classes(scope, [&](DexClass* cls) {
    auto local_stats =
        handle_class(cls, method_profiles_ptr, unique_lambda_tracker);
    std::lock_guard g(mtx);
    m_stats += local_stats;
  });
  m_stats.kotlin_unique_trivial_non_capturing_lambdas =
      unique_lambda_tracker.size();
  m_stats.report(mgr);
}

PrintKotlinStats::Stats PrintKotlinStats::handle_class(
    DexClass* cls,
    const method_profiles::MethodProfiles* method_profiles,
    UniqueMethodTracker& unique_lambda_tracker) {
  Stats stats;
  if (cls->get_super_class() == m_kotlin_lambdas_base) {
    stats.kotlin_lambdas++;
  }
  if (cls->get_super_class() == m_kotlin_coroutin_continuation_base) {
    stats.kotlin_coroutine_continuation_base++;
  }

  for (auto* field : cls->get_sfields()) {
    if (field->get_name() == m_instance &&
        field->get_type() == cls->get_type()) {
      stats.kotlin_class_with_instance++;
    }
  }
  if (cls->rstate.is_cls_kotlin()) {
    stats.kotlin_class++;
    for (const auto* method : cls->get_all_methods()) {
      if (is_kotlin_default_arg_method(*method)) {
        stats.kotlin_default_arg_method++;
        const auto* args = method->get_proto()->get_args();
        always_assert(args->size() > 2);

        bool is_hot = is_hot_default_arg_by_call_count(method, method_profiles);

        // This also includes arguments that aren't specified as default args
        // at the source code level. We can't reliably have this information.
        switch (args->size() - 2) {
        case 1:
          stats.kotlin_default_arg_1_param++;
          if (is_hot) {
            stats.kotlin_hot_default_arg_1_param++;
          }
          break;
        case 2:
          stats.kotlin_default_arg_2_params++;
          if (is_hot) {
            stats.kotlin_hot_default_arg_2_params++;
          }
          break;
        case 3:
          stats.kotlin_default_arg_3_params++;
          if (is_hot) {
            stats.kotlin_hot_default_arg_3_params++;
          }
          break;
        case 4:
          stats.kotlin_default_arg_4_params++;
          if (is_hot) {
            stats.kotlin_hot_default_arg_4_params++;
          }
          break;
        default:
          stats.kotlin_default_arg_5plus_params++;
          if (is_hot) {
            stats.kotlin_hot_default_arg_5plus_params++;
          }
          break;
        }
      } else if (method->get_name()->str().ends_with("$default")) {
        stats.kotlin_homonym_default_arg_method++;
      }
      if (is_composable_method(method)) {
        stats.kotlin_composable_method++;
      }
    }
    if (auto analyzer = KotlinLambdaAnalyzer::for_class(cls);
        analyzer.has_value()) {
      if (analyzer->is_non_capturing()) {
        if (analyzer->get_singleton_field() != nullptr) {
          stats.kotlin_non_capturing_lambda_with_singleton++;
        } else {
          stats.kotlin_non_capturing_lambda_without_singleton++;
        }
      }
      if (analyzer->is_trivial()) {
        stats.kotlin_trivial_non_capturing_lambdas++;
        DexMethod* invoke = analyzer->get_invoke_method();
        always_assert(invoke != nullptr);
        always_assert(invoke->get_code()->cfg_built());
        unique_lambda_tracker.insert(invoke);
      }
    }
    if (is_anonymous(cls->get_name()->str())) {
      stats.kotlin_anonymous_class++;
    }
    if (cls->get_name()->str().ends_with("$Companion;")) {
      stats.kotlin_companion_class++;

      if (!cls->get_interfaces()->empty()) {
        stats.kotlin_companion_with_interfaces++;
      }

      bool has_non_ctor_methods = false;
      bool has_virtual_methods = false;
      bool has_virtual_using_this = false;

      for (const auto* method : cls->get_vmethods()) {
        has_virtual_methods = true;
        has_non_ctor_methods = true;
        if (!has_virtual_using_this && virtual_method_uses_this(method)) {
          has_virtual_using_this = true;
        }
      }

      for (const auto* method : cls->get_dmethods()) {
        if (!method::is_init(method) && !method::is_clinit(method)) {
          has_non_ctor_methods = true;
        }
      }

      if (!has_non_ctor_methods) {
        stats.kotlin_companion_empty++;
      }
      if (has_virtual_methods) {
        stats.kotlin_companion_has_virtual++;
        if (has_virtual_using_this) {
          stats.kotlin_companion_virtual_uses_this++;
        }
      } else {
        stats.kotlin_companion_all_static++;
      }
    }
    if (is_enum(cls)) {
      stats.kotlin_enum_class++;
    }
  }
  return stats;
}

PrintKotlinStats::Stats PrintKotlinStats::handle_method(DexMethod* method) {
  Stats stats;

  if (method->get_code() == nullptr) {
    return stats;
  }

  DexClass* cls = type_class(method->get_class());
  if (cls == nullptr) {
    return stats;
  }

  if ((method->get_access() & ACC_PUBLIC) != 0u) {
    auto* arg_types = method->get_proto()->get_args();
    if (cls->rstate.is_cls_kotlin()) {
      stats.kotlin_public_param_objects += arg_types->size();
    } else {
      stats.java_public_param_objects += arg_types->size();
    }
  }

  // Count method parameters that are Kotlin lambda types.
  const auto* param_types = method->get_proto()->get_args();
  stats.kotlin_lambda_type_method_params +=
      std::count_if(param_types->begin(), param_types->end(),
                    type::is_kotlin_function_interface);

  always_assert(method->get_code()->cfg_built());
  auto& cfg = method->get_code()->cfg();

  const bool method_is_root = root(method);

  for (const auto& it : cfg::InstructionIterable(cfg)) {
    auto* insn = it.insn;
    switch (insn->opcode()) {
    case OPCODE_INVOKE_STATIC: {
      auto* called_method = insn->get_method();
      if (m_kotlin_param_null_assertions.count(called_method) != 0u) {
        if (method_is_root) {
          stats.kotlin_null_check_param_insns_in_root_method++;
        } else {
          stats.kotlin_null_check_param_insns_in_non_root_method++;
        }
      } else if (m_kotlin_expr_null_assertions.count(called_method) != 0u) {
        stats.kotlin_null_check_expr_insns++;
      } else if (m_kotlin_notnull_assertions.count(called_method) != 0u) {
        stats.kotlin_null_check_notnull_insns++;
      }
      if (m_kotlin_areequal != nullptr && called_method == m_kotlin_areequal) {
        stats.kotlin_areequal_insns++;
      }
      if (m_kotlin_compare_int != nullptr &&
          called_method == m_kotlin_compare_int) {
        stats.kotlin_compare_int_insns++;
      }
      if (m_kotlin_compare_long != nullptr &&
          called_method == m_kotlin_compare_long) {
        stats.kotlin_compare_long_insns++;
      }
      if (m_new_updater != nullptr &&
          called_method->get_name() == m_new_updater &&
          m_atomic_field_updaters.count(called_method->get_class()) != 0u) {
        stats.atomic_field_updater_newupdater_insns++;
      }
    } break;
    case OPCODE_AND_INT_LIT: {
      if (is_kotlin_default_arg_method(*method)) {
        stats.kotlin_default_arg_check_insns++;
      }
      if (is_composable_method(method)) {
        stats.kotlin_composable_and_lit_insns++;
      }
      stats.kotlin_and_lit_insns++;
    } break;
    case OPCODE_INVOKE_INTERFACE: {
      auto* called_method = insn->get_method();
      for (size_t i = 0; i < m_kotlin_function_invokes.size(); ++i) {
        if (m_kotlin_function_invokes[i] != nullptr &&
            called_method == m_kotlin_function_invokes[i]) {
          stats
              .kotlin_invoke_interface_function_insns[std::min(i, size_t{4})]++;
          break;
        }
      }
    } break;
    case OPCODE_INVOKE_VIRTUAL: {
      if (m_atomic_field_updaters.count(insn->get_method()->get_class()) !=
          0u) {
        stats.atomic_field_updater_op_insns++;
      }
    } break;
    default:
      break;
    }
  }
  return stats;
}

void PrintKotlinStats::Stats::report(PassManager& mgr) const {
  mgr.incr_metric("kotlin_null_check_param_insns_in_root_method",
                  kotlin_null_check_param_insns_in_root_method);
  mgr.incr_metric("kotlin_null_check_param_insns_in_non_root_method",
                  kotlin_null_check_param_insns_in_non_root_method);
  mgr.incr_metric("kotlin_null_check_expr_insns", kotlin_null_check_expr_insns);
  mgr.incr_metric("kotlin_null_check_notnull_insns",
                  kotlin_null_check_notnull_insns);
  mgr.incr_metric("kotlin_areequal_insns", kotlin_areequal_insns);
  mgr.incr_metric("kotlin_compare_int_insns", kotlin_compare_int_insns);
  mgr.incr_metric("kotlin_compare_long_insns", kotlin_compare_long_insns);
  mgr.incr_metric("kotlin_default_arg_check_insns",
                  kotlin_default_arg_check_insns);
  mgr.incr_metric("kotlin_default_arg_1_param", kotlin_default_arg_1_param);
  mgr.incr_metric("kotlin_default_arg_2_params", kotlin_default_arg_2_params);
  mgr.incr_metric("kotlin_default_arg_3_params", kotlin_default_arg_3_params);
  mgr.incr_metric("kotlin_default_arg_4_params", kotlin_default_arg_4_params);
  mgr.incr_metric("kotlin_default_arg_5plus_params",
                  kotlin_default_arg_5plus_params);
  mgr.incr_metric("kotlin_hot_default_arg_1_param",
                  kotlin_hot_default_arg_1_param);
  mgr.incr_metric("kotlin_hot_default_arg_2_params",
                  kotlin_hot_default_arg_2_params);
  mgr.incr_metric("kotlin_hot_default_arg_3_params",
                  kotlin_hot_default_arg_3_params);
  mgr.incr_metric("kotlin_hot_default_arg_4_params",
                  kotlin_hot_default_arg_4_params);
  mgr.incr_metric("kotlin_hot_default_arg_5plus_params",
                  kotlin_hot_default_arg_5plus_params);
  mgr.incr_metric("kotlin_composable_and_lit_insns",
                  kotlin_composable_and_lit_insns);
  mgr.incr_metric("kotlin_and_lit_insns", kotlin_and_lit_insns);
  mgr.incr_metric("java_public_param_objects", java_public_param_objects);
  mgr.incr_metric("kotlin_public_param_objects", kotlin_public_param_objects);
  mgr.incr_metric("no_of_delegates", kotlin_delegates);
  mgr.incr_metric("no_of_lazy_delegates", kotlin_lazy_delegates);
  mgr.incr_metric("kotlin_lambdas", kotlin_lambdas);
  mgr.incr_metric("kotlin_non_capturing_lambda_with_singleton",
                  kotlin_non_capturing_lambda_with_singleton);
  mgr.incr_metric("kotlin_non_capturing_lambda_without_singleton",
                  kotlin_non_capturing_lambda_without_singleton);
  mgr.incr_metric("kotlin_classes_with_instance", kotlin_class_with_instance);
  mgr.incr_metric("kotlin_class", kotlin_class);
  mgr.incr_metric("Kotlin_anonymous_classes", kotlin_anonymous_class);
  mgr.incr_metric("kotlin_companion_class", kotlin_companion_class);
  mgr.incr_metric("kotlin_companion_empty", kotlin_companion_empty);
  mgr.incr_metric("kotlin_companion_all_static", kotlin_companion_all_static);
  mgr.incr_metric("kotlin_companion_has_virtual", kotlin_companion_has_virtual);
  mgr.incr_metric("kotlin_companion_virtual_uses_this",
                  kotlin_companion_virtual_uses_this);
  mgr.incr_metric("kotlin_companion_with_interfaces",
                  kotlin_companion_with_interfaces);
  mgr.incr_metric("kotlin_default_arg_method", kotlin_default_arg_method);
  mgr.incr_metric("kotlin_homonym_default_arg_method",
                  kotlin_homonym_default_arg_method);
  mgr.incr_metric("kotlin_composable_method", kotlin_composable_method);
  mgr.incr_metric("kotlin_coroutine_continuation_base",
                  kotlin_coroutine_continuation_base);
  mgr.incr_metric("kotlin_enum_class", kotlin_enum_class);
  mgr.incr_metric("kotlin_trivial_non_capturing_lambdas",
                  kotlin_trivial_non_capturing_lambdas);
  mgr.incr_metric("kotlin_unique_trivial_non_capturing_lambdas",
                  kotlin_unique_trivial_non_capturing_lambdas);
  mgr.incr_metric("atomic_field_updater_newupdater_insns",
                  atomic_field_updater_newupdater_insns);
  mgr.incr_metric("atomic_field_updater_op_insns",
                  atomic_field_updater_op_insns);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: atomic_field_updater newUpdater=%zu op=%zu",
        atomic_field_updater_newupdater_insns, atomic_field_updater_op_insns);
  for (size_t i = 0; i < kotlin_invoke_interface_function_insns.size(); ++i) {
    std::string name = "kotlin_invoke_interface_function" +
                       (i < 4 ? std::to_string(i) : std::string("4plus")) +
                       "_insns";
    mgr.incr_metric(name, kotlin_invoke_interface_function_insns[i]);
    TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: %s = %zu", name.c_str(),
          kotlin_invoke_interface_function_insns[i]);
  }
  mgr.incr_metric("kotlin_lambda_type_method_params",
                  kotlin_lambda_type_method_params);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_lambda_type_method_params = %zu",
        kotlin_lambda_type_method_params);

  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_null_check_param_insns_in_root_method = %zu",
        kotlin_null_check_param_insns_in_root_method);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_null_check_param_insns_in_non_root_method = %zu",
        kotlin_null_check_param_insns_in_non_root_method);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_null_check_expr_insns = %zu",
        kotlin_null_check_expr_insns);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_null_check_notnull_insns = %zu",
        kotlin_null_check_notnull_insns);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_areequal_insns = %zu",
        kotlin_areequal_insns);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_compare_int_insns = %zu",
        kotlin_compare_int_insns);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_compare_long_insns = %zu",
        kotlin_compare_long_insns);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_hot_default_arg_1_param = %zu",
        kotlin_hot_default_arg_1_param);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_hot_default_arg_2_params = %zu",
        kotlin_hot_default_arg_2_params);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_hot_default_arg_3_params = %zu",
        kotlin_hot_default_arg_3_params);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_hot_default_arg_4_params = %zu",
        kotlin_hot_default_arg_4_params);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_hot_default_arg_5plus_params = %zu",
        kotlin_hot_default_arg_5plus_params);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: java_public_param_objects = %zu",
        java_public_param_objects);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_public_param_objects = %zu",
        kotlin_public_param_objects);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: no_of_delegates = %zu",
        kotlin_delegates);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: no_of_lazy_delegates = %zu",
        kotlin_lazy_delegates);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_lambdas = %zu", kotlin_lambdas);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_non_capturing_lambda_with_singleton = %zu",
        kotlin_non_capturing_lambda_with_singleton);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_non_capturing_lambda_without_singleton = %zu",
        kotlin_non_capturing_lambda_without_singleton);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_class_with_instance = %zuu",
        kotlin_class_with_instance);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_class = %zu", kotlin_class);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_anonymous_class = %zu",
        kotlin_anonymous_class);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_companion_class = %zu",
        kotlin_companion_class);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_companion_empty = %zu",
        kotlin_companion_empty);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_companion_all_static = %zu",
        kotlin_companion_all_static);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_companion_has_virtual = %zu",
        kotlin_companion_has_virtual);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_companion_virtual_uses_this = %zu",
        kotlin_companion_virtual_uses_this);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_companion_with_interfaces = %zu",
        kotlin_companion_with_interfaces);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_default_arg_method = %zu",
        kotlin_default_arg_method);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_homonym_default_arg_method = %zu",
        kotlin_homonym_default_arg_method);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_coroutine_continuation_base = %zu",
        kotlin_coroutine_continuation_base);
  TRACE(KOTLIN_STATS, 1, "KOTLIN_STATS: kotlin_enum_class = %zu",
        kotlin_enum_class);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_trivial_non_capturing_lambdas = %zu",
        kotlin_trivial_non_capturing_lambdas);
  TRACE(KOTLIN_STATS, 1,
        "KOTLIN_STATS: kotlin_unique_trivial_non_capturing_lambdas = %zu",
        kotlin_unique_trivial_non_capturing_lambdas);
}

static PrintKotlinStats s_pass;
