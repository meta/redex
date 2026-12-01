/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexClass.h"
#include "IRCode.h"
#include "Pass.h"

class StripDebugInfoPass : public Pass {
 public:
  StripDebugInfoPass() : Pass("StripDebugInfoPass") {}

  std::string get_config_doc() override {
    return "Shrinks dex debug metadata. By default it removes local-variable "
           "entries, prologue and epilogue markers, empty debug tables, and "
           "class source-file names, but keeps line-number entries. The "
           "`drop_*` options control what to remove.";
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

  void bind_config() override {
    bind("drop_all_dbg_info", false, m_config.drop_all_dbg_info,
         "Discards each method's debug table, including line numbers, "
         "parameter names and local-variable entries, regardless of the "
         "individual entry settings. `drop_src_files` controls class "
         "source-file names separately.");
    bind("drop_local_variables", true, m_config.drop_local_variables,
         "Saves dex debug space by discarding the entries that tell "
         "debuggers which names and types belong to local variables. It "
         "does not strip line-number entries.");
    bind("drop_line_numbers", false, m_config.drop_line_nrs,
         "Saves dex space by removing source-line positions, so the "
         "stripped code no longer has line numbers for stack traces. "
         "`drop_all_dbg_info` implies this option.");
    bind("drop_src_files", true, m_config.drop_src_files,
         "Removes class source-file names from dex metadata. Run passes "
         "that need those names first, such as checks that use the `.kt` "
         "extension to recognize Kotlin classes.");
    bind("drop_prologue_end", true, m_config.drop_prologue_end,
         "Saves debug metadata by removing the debugger's marker for where "
         "method setup ends and user code begins, without removing "
         "line-number entries.");
    bind("drop_epilogue_begin", true, m_config.drop_epilogue_begin,
         "Saves debug metadata by removing the debugger's marker for the "
         "start of a method's exit sequence, without removing line-number "
         "entries.");
    bind("drop_all_dbg_info_if_empty",
         true,
         m_config.drop_all_dbg_info_if_empty,
         "Drops a method's entire debug table when no line positions or "
         "other debug entries remain after stripping, apart from the end "
         "marker. This saves the table bytes and discards any remaining "
         "parameter names.");
    bind("drop_synth_aggressive", false, m_config.drop_synth_aggressive,
         "Removes the whole debug table, line numbers included, from every "
         "synthetic or bridge method, a superset of what "
         "`drop_synth_conservative` removes. Stack frames in "
         "compiler-generated methods lose their line numbers.");
    bind("drop_synth_conservative", false, m_config.drop_synth_conservative,
         "Discards entire debug tables for bridge methods and synthetic "
         "methods whose names contain `access$`, even if line-number "
         "stripping is off. Unlike `drop_synth_aggressive`, this option "
         "leaves other synthetic methods alone.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void set_drop_prologue_end(bool b) { m_config.drop_prologue_end = b; }
  void set_drop_local_variables(bool b) { m_config.drop_local_variables = b; }
  void set_drop_epilogue_begin(bool b) { m_config.drop_epilogue_begin = b; }
  void set_drop_all_debug_info(bool b) { m_config.drop_all_dbg_info = b; }
  void set_drop_line_numbers(bool b) { m_config.drop_line_nrs = b; }

  struct Config {
    bool drop_all_dbg_info{false};
    bool drop_local_variables{false};
    bool drop_line_nrs{false};
    bool drop_src_files{false};
    bool drop_prologue_end{false};
    bool drop_epilogue_begin{false};
    bool drop_all_dbg_info_if_empty{false};
    bool drop_synth_aggressive{false};
    bool drop_synth_conservative{false};
  };

 private:
  Config m_config;
};

namespace strip_debug_info_impl {

struct Stats {
  int num_matches{0};
  int num_pos_dropped{0};
  int num_var_dropped{0};
  int num_prologue_dropped{0};
  int num_epilogue_dropped{0};
  int num_empty_dropped{0};
  int num_skipped_due_to_inlining{0};

  Stats& operator+=(const Stats& other);
};

class StripDebugInfo {
 public:
  explicit StripDebugInfo(const StripDebugInfoPass::Config& config)
      : m_config(config) {}

  Stats run(const Scope& scope);

  Stats run(IRCode&, bool should_drop_synth = false);

 private:
  bool drop_local_variables() const {
    return m_config.drop_local_variables || m_config.drop_all_dbg_info;
  }
  bool drop_prologue() const {
    return m_config.drop_prologue_end || m_config.drop_all_dbg_info;
  }
  bool drop_epilogue() const {
    return m_config.drop_epilogue_begin || m_config.drop_all_dbg_info;
  }
  bool drop_line_numbers() const {
    return m_config.drop_line_nrs || m_config.drop_all_dbg_info;
  }
  bool should_remove(const MethodItemEntry& mei, Stats& stats);
  bool should_drop_for_synth(const DexMethod*) const;

  const StripDebugInfoPass::Config& m_config;
};

} // namespace strip_debug_info_impl
