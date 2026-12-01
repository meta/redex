/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "GlobalTypeAnalyzer.h"
#include "Pass.h"
#include "TypeAnalysisRuntimeAssert.h"
#include "TypeAnalysisTransform.h"

/*
 * A dummy pass that runs the global type analysis only without actually
 * consuming the result.
 */
class GlobalTypeAnalysisPass : public Pass {
 public:
  struct Config {
    size_t max_global_analysis_iteration{10};
    bool insert_runtime_asserts{false};
    bool trace_global_local_diff{false};
    bool resolve_method_refs{true};
    bool use_multiple_callee_callgraph{false};
    type_analyzer::Transform::Config transform;
    type_analyzer::RuntimeAssertTransform::Config runtime_assert;
  };

  Config& get_config() { return m_config; }

  struct Stats {
    type_analyzer::Transform::Stats transform_stats;
    type_analyzer::RuntimeAssertTransform::Stats assert_stats;

    Stats& operator+=(const Stats& that) {
      transform_stats += that.transform_stats;
      assert_stats += that.assert_stats;
      return *this;
    }

    void report(PassManager& mgr) const {
      transform_stats.report(mgr);
      assert_stats.report(mgr);
    }
  };

  explicit GlobalTypeAnalysisPass(Config config)
      : Pass("GlobalTypeAnalysisPass", Pass::ANALYSIS), m_config(config) {}

  std::string get_config_doc() override {
    return "Infers types and nullness across method calls and field "
           "accesses. It can remove redundant Kotlin null assertions, fold "
           "`instance-of` checks, and rewrite calls on non-capturing Kotlin "
           "lambdas when `resolve_method_refs` is enabled. Run it before "
           "passes that need its results, such as "
           "`TypeAnalysisAwareRemoveUnreachablePass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
    };
  }

  GlobalTypeAnalysisPass() : GlobalTypeAnalysisPass(Config()) {}

  void bind_config() override {
    bind("max_global_analysis_iteration", size_t(10),
         m_config.max_global_analysis_iteration,
         "Maximum number of global iterations the analysis runs");
    bind("insert_runtime_asserts", false, m_config.insert_runtime_asserts,
         "For testing, replaces the usual null and type optimizations with "
         "checks on selected field reads and call results. Provide "
         "`com.facebook.redex.ConstantPropagationAssertHandler` with "
         "`static void fieldValueError(String)` and `static void "
         "returnValueError(String)` to handle failures. "
         "`resolve_method_refs` can still rewrite calls.");
    bind("trace_global_local_diff", false, m_config.trace_global_local_diff);
    bind("resolve_method_refs", true, m_config.resolve_method_refs,
         "Replaces an interface call on a known non-capturing Kotlin "
         "lambda with a cast and a virtual call to the resolved "
         "implementation. It skips rewrites that would introduce an "
         "illegal reference between dex stores.");
    bind("use_multiple_callee_callgraph", true,
         m_config.use_multiple_callee_callgraph,
         "Lets inferred argument and return types flow through calls with "
         "multiple possible targets. For polymorphic calls with more than "
         "five overrides containing code, the analysis does not add call "
         "edges. Turning this off limits the call graph to single-target "
         "calls.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  void optimize(
      const Scope& scope,
      const XStoreRefs& xstores,
      const type_analyzer::global::GlobalTypeAnalyzer& gta,
      const type_analyzer::Transform::NullAssertionSet& null_assertion_set,
      PassManager& mgr);

  std::shared_ptr<type_analyzer::global::GlobalTypeAnalyzer> get_result() {
    return m_result;
  }

  void destroy_analysis_result() override { m_result = nullptr; }

 private:
  Config m_config;
  std::shared_ptr<type_analyzer::global::GlobalTypeAnalyzer> m_result = nullptr;
};
