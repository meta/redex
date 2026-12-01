/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

class CallGraphFileGenerationPass : Pass {
 public:
  CallGraphFileGenerationPass() : Pass("CallGraphFileGenerationPass") {}

  std::string get_config_doc() override {
    return "Analysis only, changes no code: writes a binary call graph of "
           "the app to the metafile `redex-callgraph.graph` for offline "
           "tools, where a virtual or interface call counts as calling every "
           "override that has code or is native. Does nothing unless "
           "`emit_graph` is set.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  void bind_config() override;
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  const char* CALL_GRAPH_FILE = "redex-callgraph.graph";
  bool m_emit_graph{false};
};
