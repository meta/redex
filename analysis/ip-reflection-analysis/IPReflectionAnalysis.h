/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexClass.h"
#include "Pass.h"
#include "ReflectionAnalysis.h"

class IPReflectionAnalysisPass : public Pass {
 public:
  IPReflectionAnalysisPass()
      : Pass("IPReflectionAnalysisPass", Pass::ANALYSIS) {}

  std::string get_config_doc() override {
    return "Tracks values such as class names and `Class`, `Field`, and "
           "`Method` objects through method calls to help identify "
           "reflective lookups. It does not change the app; enable "
           "`export_results` to write the findings to "
           "`redex-reflection-analysis.txt`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {};
  }

  void bind_config() override {
    bind("max_iteration", 20U, m_max_iteration,
         "Caps whole-program analysis rounds. Fewer rounds can save build "
         "time but miss reflective values passed through calls; 0 skips "
         "the analysis and leaves the report empty.");
    bind("export_results", false, m_export_results,
         "Generate redex-reflection-analysis.txt file containing the analysis "
         "results.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  using Result = UnorderedMap<const DexMethod*, reflection::ReflectionSites>;

  std::shared_ptr<Result> get_result() { return m_result; }

  void destroy_analysis_result() override { m_result = nullptr; }

 private:
  unsigned m_max_iteration;
  bool m_export_results;
  std::shared_ptr<Result> m_result;
};
