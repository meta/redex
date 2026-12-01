/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <array>

#include "AnalysisUsage.h"
#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexClass.h"
#include "MethodProfiles.h"
#include "Pass.h"

class UniqueMethodTracker;

class PrintKotlinStats : public Pass {

 public:
  struct Stats {
    size_t unknown_null_check_insns{0};
    size_t kotlin_null_check_param_insns_in_root_method{0};
    size_t kotlin_null_check_param_insns_in_non_root_method{0};
    size_t kotlin_null_check_expr_insns{0};
    size_t kotlin_null_check_notnull_insns{0};
    size_t kotlin_areequal_insns{0};
    size_t kotlin_compare_int_insns{0};
    size_t kotlin_compare_long_insns{0};
    size_t kotlin_default_arg_check_insns{0};
    size_t kotlin_default_arg_1_param{0};
    size_t kotlin_default_arg_2_params{0};
    size_t kotlin_default_arg_3_params{0};
    size_t kotlin_default_arg_4_params{0};
    size_t kotlin_default_arg_5plus_params{0};
    size_t kotlin_hot_default_arg_1_param{0};
    size_t kotlin_hot_default_arg_2_params{0};
    size_t kotlin_hot_default_arg_3_params{0};
    size_t kotlin_hot_default_arg_4_params{0};
    size_t kotlin_hot_default_arg_5plus_params{0};
    size_t kotlin_composable_and_lit_insns{0};
    size_t kotlin_and_lit_insns{0};
    size_t java_public_param_objects{0};
    size_t kotlin_public_param_objects{0};
    size_t kotlin_delegates{0};
    size_t kotlin_lazy_delegates{0};
    size_t kotlin_lambdas{0};
    size_t kotlin_non_capturing_lambda_with_singleton{0};
    size_t kotlin_non_capturing_lambda_without_singleton{0};
    size_t kotlin_class_with_instance{0};
    size_t kotlin_class{0};
    size_t kotlin_anonymous_class{0};
    size_t kotlin_companion_class{0};
    size_t kotlin_companion_empty{0};
    size_t kotlin_companion_all_static{0};
    size_t kotlin_companion_has_virtual{0};
    size_t kotlin_companion_virtual_uses_this{0};
    size_t kotlin_companion_with_interfaces{0};
    size_t kotlin_default_arg_method{0};
    // Methods that end with $default but are not Kotlin default arg methods.
    size_t kotlin_homonym_default_arg_method{0};
    size_t kotlin_composable_method{0};
    size_t kotlin_coroutine_continuation_base{0};
    size_t kotlin_enum_class{0};
    size_t kotlin_trivial_non_capturing_lambdas{0};
    size_t kotlin_unique_trivial_non_capturing_lambdas{0};
    // Counts of `invoke-interface` to `kotlin.jvm.functions.FunctionN.invoke`
    // for arities 0..3 and 4+. Index 4 holds the aggregate for arities >= 4.
    std::array<size_t, 5> kotlin_invoke_interface_function_insns{};
    // Count of method parameters typed `kotlin.jvm.functions.FunctionN`
    // (callback / higher-order-function parameter slots), across all arities
    // including the vararg `FunctionN`. A method declaring several such
    // parameters contributes once per parameter; only methods with code are
    // examined.
    size_t kotlin_lambda_type_method_params{0};
    // Atomic{Reference,Integer,Long}FieldUpdater usage: number of
    // `newUpdater(...)` allocations and number of operation call sites
    // (`get`/`set`/`compareAndSet`/...). Sizes the AtomicFieldUpdater
    // optimization opportunity.
    size_t atomic_field_updater_newupdater_insns{0};
    size_t atomic_field_updater_op_insns{0};

    Stats& operator+=(const Stats& that) {
      unknown_null_check_insns += that.unknown_null_check_insns;
      kotlin_null_check_param_insns_in_root_method +=
          that.kotlin_null_check_param_insns_in_root_method;
      kotlin_null_check_param_insns_in_non_root_method +=
          that.kotlin_null_check_param_insns_in_non_root_method;
      kotlin_null_check_expr_insns += that.kotlin_null_check_expr_insns;
      kotlin_null_check_notnull_insns += that.kotlin_null_check_notnull_insns;
      kotlin_areequal_insns += that.kotlin_areequal_insns;
      kotlin_compare_int_insns += that.kotlin_compare_int_insns;
      kotlin_compare_long_insns += that.kotlin_compare_long_insns;
      kotlin_default_arg_check_insns += that.kotlin_default_arg_check_insns;
      kotlin_default_arg_1_param += that.kotlin_default_arg_1_param;
      kotlin_default_arg_2_params += that.kotlin_default_arg_2_params;
      kotlin_default_arg_3_params += that.kotlin_default_arg_3_params;
      kotlin_default_arg_4_params += that.kotlin_default_arg_4_params;
      kotlin_default_arg_5plus_params += that.kotlin_default_arg_5plus_params;
      kotlin_hot_default_arg_1_param += that.kotlin_hot_default_arg_1_param;
      kotlin_hot_default_arg_2_params += that.kotlin_hot_default_arg_2_params;
      kotlin_hot_default_arg_3_params += that.kotlin_hot_default_arg_3_params;
      kotlin_hot_default_arg_4_params += that.kotlin_hot_default_arg_4_params;
      kotlin_hot_default_arg_5plus_params +=
          that.kotlin_hot_default_arg_5plus_params;
      kotlin_composable_and_lit_insns += that.kotlin_composable_and_lit_insns;
      kotlin_and_lit_insns += that.kotlin_and_lit_insns;
      java_public_param_objects += that.java_public_param_objects;
      kotlin_public_param_objects += that.kotlin_public_param_objects;
      kotlin_delegates += that.kotlin_delegates;
      kotlin_lazy_delegates += that.kotlin_lazy_delegates;
      kotlin_lambdas += that.kotlin_lambdas;
      kotlin_non_capturing_lambda_with_singleton +=
          that.kotlin_non_capturing_lambda_with_singleton;
      kotlin_non_capturing_lambda_without_singleton +=
          that.kotlin_non_capturing_lambda_without_singleton;
      kotlin_class_with_instance += that.kotlin_class_with_instance;
      kotlin_class += that.kotlin_class;
      kotlin_anonymous_class += that.kotlin_anonymous_class;
      kotlin_companion_class += that.kotlin_companion_class;
      kotlin_companion_empty += that.kotlin_companion_empty;
      kotlin_companion_all_static += that.kotlin_companion_all_static;
      kotlin_companion_has_virtual += that.kotlin_companion_has_virtual;
      kotlin_companion_virtual_uses_this +=
          that.kotlin_companion_virtual_uses_this;
      kotlin_companion_with_interfaces += that.kotlin_companion_with_interfaces;
      kotlin_default_arg_method += that.kotlin_default_arg_method;
      kotlin_homonym_default_arg_method +=
          that.kotlin_homonym_default_arg_method;
      kotlin_composable_method += that.kotlin_composable_method;
      kotlin_coroutine_continuation_base +=
          that.kotlin_coroutine_continuation_base;
      kotlin_enum_class += that.kotlin_enum_class;
      kotlin_trivial_non_capturing_lambdas +=
          that.kotlin_trivial_non_capturing_lambdas;
      kotlin_unique_trivial_non_capturing_lambdas +=
          that.kotlin_unique_trivial_non_capturing_lambdas;
      atomic_field_updater_newupdater_insns +=
          that.atomic_field_updater_newupdater_insns;
      atomic_field_updater_op_insns += that.atomic_field_updater_op_insns;
      for (size_t i = 0; i < kotlin_invoke_interface_function_insns.size();
           ++i) {
        kotlin_invoke_interface_function_insns[i] +=
            that.kotlin_invoke_interface_function_insns[i];
      }
      kotlin_lambda_type_method_params += that.kotlin_lambda_type_method_params;
      return *this;
    }

    /// Updates metrics tracked by \p mgr corresponding to these statistics.
    void report(PassManager& mgr) const;
  };

  PrintKotlinStats() : Pass("PrintKotlinStatsPass") {}

  std::string get_config_doc() override {
    return "Reports how often Kotlin-specific code shapes occur in the app "
           "(null-check intrinsic calls, default-argument methods, lambdas, "
           "companion objects, delegated properties, `FunctionN.invoke` "
           "calls and more) as pass metrics, to size optimization "
           "opportunities; it does not change any code. With method profiles "
           "configured, default-argument methods are also counted separately "
           "when hot. Classes count as Kotlin when their source file name "
           "ends in `.kt`.";
  }

  // This pass is read-only (gathers statistics without modifying code),
  // so preserve all existing analysis results.
  void set_analysis_usage(AnalysisUsage& au) const override {
    au.set_preserve_all();
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  void setup();
  void eval_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  Stats handle_method(DexMethod* method);
  Stats handle_class(DexClass* cls,
                     const method_profiles::MethodProfiles* method_profiles,
                     UniqueMethodTracker& unique_lambda_tracker);
  Stats get_stats() { return m_stats; }

 private:
  UnorderedSet<DexMethodRef*> m_kotlin_param_null_assertions;
  UnorderedSet<DexMethodRef*> m_kotlin_expr_null_assertions;
  UnorderedSet<DexMethodRef*> m_kotlin_notnull_assertions;
  DexMethodRef* m_kotlin_areequal = nullptr;
  DexMethodRef* m_kotlin_compare_int = nullptr;
  DexMethodRef* m_kotlin_compare_long = nullptr;
  DexType* m_kotlin_lambdas_base = nullptr;
  DexType* m_kotlin_coroutin_continuation_base = nullptr;
  const DexString* m_instance = nullptr;
  // `kotlin.jvm.functions.Function<i>.invoke` refs for arities 0..22, plus
  // `FunctionN.invoke(Object[])` for arities >= 23 at index 23. Entries are
  // null when the corresponding ref is absent from the program.
  std::array<DexMethodRef*, 24> m_kotlin_function_invokes{};
  // The Atomic{Reference,Integer,Long}FieldUpdater types present in the
  // program.
  UnorderedSet<const DexType*> m_atomic_field_updaters;
  const DexString* m_new_updater = nullptr;
  Stats m_stats;
};
