/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once
#include "ControlFlow.h"
#include "Pass.h"
#include "PassManager.h"

class ResolveProguardAssumeValuesPass : public Pass {
  struct Stats {
    size_t method_return_values_changed{0};
    size_t field_values_changed{0};

    Stats& operator+=(const Stats& that) {
      method_return_values_changed += that.method_return_values_changed;
      field_values_changed += that.field_values_changed;
      return *this;
    }
    void report(PassManager& mgr) const {
      mgr.incr_metric("method_return_values_changed",
                      method_return_values_changed);
      mgr.incr_metric("field_values_changed", field_values_changed);
    }
  };

 public:
  // This pass replaces the values that Proguard `-assumenosideeffects` and
  // `-assumevalues` rules assume with constants. Only boolean values and
  // `return null` are supported (`keep_rules::detail::resolve_field_matches`
  // and `keep_rules::detail::resolve_method_matches` record no other kind, and
  // record null only on members of a reference type):
  // - an `invoke-static` of a method definition that is not external has its
  //   `move-result`, if any, replaced by a const of the method's assumed
  //   value (0 for null);
  // - an `sget-boolean` or `sget-object` gets the field's assumed value
  //   written to its destination register right after its
  //   `move-result-pseudo`.
  // The invoke or sget itself stays: the pass replaces only the value it
  // produces.
  //
  // Example:
  // If we have a proguard rule that specifies getASSERTIONS_ENABLED() does not
  // have side-effects and always return false (for example in release build).
  // -assumenosideeffects class kotlinx.coroutines.DebugKt {
  //     boolean getASSERTIONS_ENABLED() return false;
  //  }
  //  This pass will convert call to getASSERTIONS_ENABLED() as follows:
  //    INVOKE_STATIC Lkotlinx/coroutines/DebugKt;.getASSERTIONS_ENABLED:()Z
  //    MOVE_RESULT v0
  //  Into:
  //    INVOKE_STATIC Lkotlinx/coroutines/DebugKt;.getASSERTIONS_ENABLED:()Z
  //    CONST v0, 0
  //  A field rule such as
  //  -assumenosideeffects class
  //  kotlinx.coroutines.internal.MainDispatcherLoader {
  //      boolean FAST_SERVICE_LOADER_ENABLED return false;
  //  }
  //  gets a `CONST v0, 0` inserted after the sget's `MOVE_RESULT_PSEUDO v0`.
  //
  ResolveProguardAssumeValuesPass() : Pass("ResolveProguardAssumeValuesPass") {}

  std::string get_config_doc() override {
    return "Uses boolean and null values from ProGuard `-assumevalues` and "
           "`-assumenosideeffects` rules in place of results from static "
           "calls to methods in the app and reads of static boolean and "
           "reference fields. "
           "It leaves the calls and reads in place; later passes can fold "
           "branches that use the constant.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  static ResolveProguardAssumeValuesPass::Stats process_for_code(
      cfg::ControlFlowGraph& cfg);
  void run_pass(DexStoresVector& stores,
                ConfigFiles&,
                PassManager& mgr) override;
};
