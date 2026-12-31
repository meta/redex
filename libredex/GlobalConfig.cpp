/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "GlobalConfig.h"

#include "Debug.h"
#include "DexVersion.h"
#include "IODIPlan.h"
#include <utility>

void InlinerConfig::bind_config() {
  bind("delete_non_virtuals", delete_non_virtuals, delete_non_virtuals,
       "Removes inlined methods that are no longer referenced and can be "
       "deleted, but leaves no-argument constructors and virtual methods "
       "that override or are overridden by another method in place. "
       "`BridgeSynthInlinePass` and `LocalMethodInlinePass` still do "
       "this cleanup when the option is off.");
  bind("virtual", virtual_inline, virtual_inline,
       "Also makes virtual methods that neither override nor are "
       "overridden by another method inlining candidates, in addition to "
       "static, private and constructor methods. Turning it off "
       "restricts inlining to direct methods and also disables "
       "`true_virtual_inline`.");
  bind("true_virtual_inline", true_virtual_inline, true_virtual_inline,
       "Lets Redex inline calls through an override hierarchy when it "
       "can prove which implementation will run, including when all "
       "targets have equivalent bodies. It may insert a receiver cast "
       "and keeps the original methods for other callers. Requires "
       "`virtual`.");
  bind("relaxed_init_inline", relaxed_init_inline, relaxed_init_inline,
       "Lets Redex inline eligible constructors at allocation sites, "
       "leaving a superclass constructor call on the new object. The "
       "relaxed rule excludes classes that may be anonymous or have a "
       "finalizer, and final-field writes still block it unless "
       "`unfinalize_relaxed_init_inline` can handle them.");
  bind("unfinalize_relaxed_init_inline", unfinalize_relaxed_init_inline,
       unfinalize_relaxed_init_inline,
       "With `relaxed_init_inline`, lets Redex inline eligible "
       "constructors that write `final` instance fields by removing "
       "`final` and adding write barriers. `unfinalize_perf_mode` can "
       "avoid barriers on hot paths; fields stay `final` if the inliner "
       "does not need to remove it.");
  bind("relaxed_init_inline_maybe_anonymous",
       relaxed_init_inline_maybe_anonymous, relaxed_init_inline_maybe_anonymous,
       "Whether relaxed init inlining, and unfinalizing fields for it, also "
       "applies to constructors of classes that may be anonymous.");
  bind("unfinalize_perf_mode", "not-cold", unfinalize_perf_mode_str,
       "one of \"none\", \"not-cold\", \"maybe-hot\", \"hot\"");
  bind("strict_throwable_init_inline", strict_throwable_init_inline,
       strict_throwable_init_inline,
       "Keeps strict constructor inlining rules for `Throwable` "
       "subclasses even when `relaxed_init_inline` is on, because "
       "inlining can change the stack trace an exception or error "
       "captures.");
  bind("intermediate_shrinking", intermediate_shrinking,
       intermediate_shrinking);
  bind("enforce_method_size_limit", enforce_method_size_limit,
       enforce_method_size_limit,
       "Rejects inlining when the estimated caller plus callee size "
       "exceeds 28,672 code units (a 32K limit that some older ART "
       "versions need, minus a margin for branch widening). Turning it "
       "off removes only this cutoff; force-inlined methods bypass it "
       "anyway.");
  bind("armv7_hard_max_instruction_size", uint64_t{0},
       armv7_hard_max_instruction_size,
       "Maximum estimated code units permitted after an inline on ARMv7. Zero "
       "disables this architecture-specific hard cap. Generic ARM, UNKNOWN, "
       "and all other architectures ignore it.");
  bind("throws", throws_inline, throws_inline,
       "Blocks an inline if the code Redex would copy contains an "
       "explicit `throw`, even for force-inlined methods. A throw "
       "removed by call-site simplification does not block the inline.");
  bind("throw_after_no_return", throw_after_no_return, throw_after_no_return,
       "When call-site analysis proves a call cannot return normally and "
       "Redex leaves it in place, inserts an unreachable `throw` and "
       "removes code that can no longer be reached.");
  bind("max_cost_for_constant_propagation", max_cost_for_constant_propagation,
       max_cost_for_constant_propagation,
       "Callees whose estimated inlined cost (in the inliner's cost "
       "units, close to code units) exceeds this are not specialized per "
       "call site: no trial copy with the site's constant arguments "
       "folded in is built, so they are judged by their whole body only. "
       "Raising it finds more call-site-specific inlining at the cost of "
       "build time and memory; it only matters with "
       "`use_call_site_summaries`.");
  bind("max_reduced_size", max_reduced_size, max_reduced_size,
       "Discards call-site-specialized copies at or above this many "
       "estimated dex code units, or when no smaller than the original. "
       "Discarding saves memory, but a copy needed for inlining must "
       "then be rebuilt, which costs build time. For discarded copies, "
       "profile-guided heat scoring uses the full callee.");
  bind("max_partially_inlined_code_units", max_partially_inlined_code_units,
       max_partially_inlined_code_units,
       "Maximum estimated code units of the hot prefix retained when partially "
       "inlining a callee.");
  bind("multiple_callers", multiple_callers, multiple_callers,
       "Lets Redex count the savings from deleting a method when "
       "deciding whether to inline it at every call site. When this is "
       "off and `use_call_site_summaries` is on, a method with several "
       "callers is inlined only by individual call-site decisions or "
       "forced inlining.");
  bind("use_call_site_summaries", use_call_site_summaries,
       use_call_site_summaries,
       "Lets Redex use known arguments and whether the return value is "
       "needed to estimate the cost of inlining a particular call. A "
       "call can then be inlined even when inlining the method "
       "everywhere would cost too much. `LocalMethodInlinePass` needs "
       "this option.");
  bind("respect_sketchy_methods", respect_sketchy_methods,
       respect_sketchy_methods,
       "Blocks certain inlines between methods with `try` regions when "
       "merging their handlers could leave an exception path without a "
       "catch-all while a lock is held. Turning it off removes this "
       "bytecode verification safeguard.");
  bind("debug", debug, debug,
       "Runs the inliner's scheduled inlining and cleanup work on one "
       "thread, which is slower but easier to debug.");
  bind("check_min_sdk_refs", check_min_sdk_refs, check_min_sdk_refs,
       "Refuses to inline a callee into another class when its code "
       "references a framework class, method or field missing from the "
       "API list of the app's min SDK level, read from the "
       "`android_sdk_api_<N>_file` config entry; without that entry the "
       "check is skipped. Force-inlined methods are exempt.");
  bind("max_relevant_invokes_when_local_only",
       max_relevant_invokes_when_local_only,
       max_relevant_invokes_when_local_only,
       "`LocalMethodInlinePass` skips inlining methods that contain more "
       "than this many calls to inlining candidates. Lower it to make "
       "the pass faster, at the cost of fewer candidates.");
  bind("run_const_prop", shrinker.run_const_prop, shrinker.run_const_prop,
       "During inliner cleanup, substitutes known constants and removes "
       "branches that cannot be taken. It also analyzes constructors to "
       "learn constant values of immutable fields.");
  bind("run_cse", shrinker.run_cse, shrinker.run_cse,
       "During inliner cleanup, reuses previously computed values "
       "instead of repeating equivalent work, including calls known to "
       "be pure.");
  bind("run_dedup_blocks", shrinker.run_dedup_blocks, shrinker.run_dedup_blocks,
       "During inliner cleanup, merges matching basic blocks within a "
       "method so several paths can share one copy of the same bytecode.");
  bind("run_branch_prefix_hoisting", shrinker.run_branch_prefix_hoisting,
       shrinker.run_branch_prefix_hoisting,
       "During inliner cleanup, moves matching instructions from the "
       "start of every branch path into a single copy before the branch, "
       "reducing duplicated code.");
  bind("run_copy_prop", shrinker.run_copy_prop, shrinker.run_copy_prop,
       "During inliner cleanup, rewrites register uses to reuse the same "
       "value and removes redundant moves and repeated string or class "
       "constant loads.");
  bind("run_reg_alloc", shrinker.run_reg_alloc, shrinker.run_reg_alloc,
       "During inliner cleanup, uses graph coloring to reuse dex "
       "registers. Use `reg_alloc_random_forest` to limit it to selected "
       "methods, or `run_fast_reg_alloc` for the simpler linear-scan "
       "approach.");
  bind("run_fast_reg_alloc", shrinker.run_fast_reg_alloc,
       shrinker.run_fast_reg_alloc,
       "During inliner cleanup, uses a linear scan to reuse dex "
       "registers whose values are not live at the same time. This is "
       "the simpler alternative to `run_reg_alloc` and does not use its "
       "model filter.");
  bind("run_local_dce", shrinker.run_local_dce, shrinker.run_local_dce,
       "During inliner cleanup, removes unused computations, including "
       "unused calls that Redex knows have no side effects.");
  bind("reg_alloc_random_forest", shrinker.reg_alloc_random_forest,
       shrinker.reg_alloc_random_forest,
       "Path to a model that selects methods for `run_reg_alloc` using "
       "counts of registers, instructions, basic blocks and edges. Empty "
       "or `none` removes the filter; an unreadable path fails the "
       "build.");
  bind("no_inline_annos", {}, no_inline_annos,
       "Marks an annotated method, or every method of an annotated class, "
       "with `dont_inline`. No pass may inline a `dont_inline` method's body "
       "into another method, or use the body to decide what a call to it "
       "returns or does. `dont_inline` alone does not forbid optimizing the "
       "method's own code, or an otherwise allowed clone of the whole method "
       "that keeps the mark; `no_optimizations` forbids the clone, and "
       "`no_optimizations_annotations` lists the few changes it allows to "
       "the method's own code. "
       "Unless its `dedup_fill_in_stack_trace` option is set, DedupBlocksPass "
       "also keeps blocks separate when they contain calls that resolve to "
       "the method.");
  bind("no_inline_blocklist", {}, no_inline_blocklist,
       "Any method matching any given prefix is marked `dont_inline`, with "
       "the meaning that `no_inline_annos` describes.");
  bind("force_inline_annos", {}, force_inline_annos,
       "When any of these annotations is present on a method or class, then "
       "this method or all methods of this class will get inlined at all "
       "callsites if possible.");
  bind("force_inline_prefixes", {}, force_inline_prefixes,
       "When a prefix matches a method then this method will get inlined at "
       "all callsites if possible.");
  bind("blocklist", {}, blocklist,
       "Any method defined in a class matching any given prefix will not get "
       "inlined at any callsite. This is problematic as Redex may move methods "
       "across classes. Avoid this annotation, prefer using "
       "no_inline_blocklist.");
  bind("caller_blocklist", {}, caller_blocklist,
       "Any method defined in a class matching any given prefix will not be "
       "inlined at all callsite if possible. This is problematic as Redex may "
       "move methods across classes.");
  bind("intradex_allowlist", {}, intradex_allowlist,
       "The purpose of this white-list is to remove black-list entries when "
       "inlining after the InterDex pass has run. (This reduces the impact of "
       "black-list entries that avoid inlining conditional control-flow and "
       "catchers that cause issues with the SwitchMethodPartitioning analysis "
       "that tends to be used by passes that run before or during InterDex.)");

  after_configuration([&]() {
    const static UnorderedMap<std::string, inliner::UnfinalizePerfMode>
        unfinalize_perf_mode_mapping = {
            {"none", inliner::UnfinalizePerfMode::NONE},
            {"not-cold", inliner::UnfinalizePerfMode::NOT_COLD},
            {"maybe-hot", inliner::UnfinalizePerfMode::MAYBE_HOT},
            {"hot", inliner::UnfinalizePerfMode::HOT}};
    always_assert_log(
        unfinalize_perf_mode_mapping.count(unfinalize_perf_mode_str) > 0,
        "Unexpected unfinalize perf mode input provided %s",
        unfinalize_perf_mode_str.c_str());
    unfinalize_perf_mode =
        unfinalize_perf_mode_mapping.at(unfinalize_perf_mode_str);
  });
}

void IRTypeCheckerConfig::bind_config() {
  bind("run_after_each_pass", run_after_each_pass, run_after_each_pass,
       "Type-checks the program after each pass so invalid code is "
       "caught where it first appears. Turning it off saves build time; "
       "use `run_after_passes` for selected checkpoints. The final check "
       "still runs.");
  bind("verify_moves", verify_moves, verify_moves,
       "Rejects `move` and `move-object` instructions that read an "
       "undefined or conflicting register. Turn it off to allow those "
       "reads, as the Android verifier does.");
  bind("validate_invoke_super", validate_invoke_super, validate_invoke_super,
       "Rejects `invoke-super` calls to known non-virtual methods, calls "
       "naming a known interface that is provably neither the class of the "
       "caller nor one of its superinterfaces, and, in input older than dex "
       "037, calls naming an interface the app defines with only app "
       "interfaces above it.");
  bind("run_after_passes", {}, run_after_passes,
       "With `run_after_each_pass` off, type-check the program after "
       "these named passes to narrow down where invalid code appeared. "
       "Use exact names from the pass list, including aliases.");
  bind("check_no_overwrite_this", check_no_overwrite_this,
       check_no_overwrite_this);
  bind("annotated_cfg_on_error", annotated_cfg_on_error, annotated_cfg_on_error,
       "In a method type error report, shows inferred register types "
       "alongside the code. Only the failing method with the fewest "
       "instructions is dumped.");
  bind("annotated_cfg_on_error_reduced", annotated_cfg_on_error_reduced,
       annotated_cfg_on_error_reduced,
       "With `annotated_cfg_on_error`, shows each instruction's input "
       "and output register types and marks the failing instruction when "
       "known. Turn it off to print the full register state before every "
       "instruction instead.");
  bind("check_classes", check_classes, check_classes,
       "Each type check also runs class-level checks first: supertypes "
       "the runtime would refuse to link (cycles, final superclasses, "
       "class/interface mismatches), concrete classes with abstract "
       "methods, and final methods overridden in subclasses. "
       "`external_check` and `definition_check` only run when this is "
       "on.");
  bind("armv7_jit_loop_max_score", armv7_jit_loop_max_score,
       armv7_jit_loop_max_score,
       "Fail the build if a method has a loop that would make the Android "
       "10/11 ARMv7 JIT emit at least this many stack-to-stack copies at the "
       "loop's merge block (weighted for large frames). Offenders in the "
       "input are only reported. 0 disables.");
  bind("armv7_jit_loop_large_frame_carried_values",
       armv7_jit_loop_large_frame_carried_values,
       armv7_jit_loop_large_frame_carried_values,
       "Carried values past which the frame passes 4 KB and copies cost more.");
  bind("armv7_jit_loop_large_frame_weight_divisor",
       armv7_jit_loop_large_frame_weight_divisor,
       armv7_jit_loop_large_frame_weight_divisor,
       "Scale of the large-frame weighting. 0 disables it.");
  bind("run_on_input", run_on_input, run_on_input,
       "Type-checks the input before any pass runs and aborts if it is "
       "invalid, so input defects are not blamed on a pass; "
       "`run_on_input_ignore_access` can let access-only failures "
       "through. Turning it off does not affect the later checks.");
  bind("run_on_input_ignore_access", run_on_input_ignore_access,
       run_on_input_ignore_access,
       "When the input fails its type check, re-checks it without access "
       "checks and continues with a warning if that passes, instead of "
       "aborting. Use it for input whose only problems are inaccessible "
       "member references, for example when `MakePublicPass` will fix "
       "them.");
  bind("external_check", external_check, external_check,
       "ON/OFF switch for dex code validation in external class and internal "
       "class hierarchy - no external class should be inheriting internal "
       "class");
  bind(
      "definition_check", definition_check, definition_check,
      "ON/OFF switch for dex code validation in class definition - all classes "
      "in internal class's hierarchy should be either internal class or "
      "external class");
  bind("external_check_allowlist", {}, external_check_allowlist,
       "Allow certain classes to bypass external_check");
  bind("definition_check_allowlist_temporary", {}, definition_check_allowlist,
       "Temporary allow certain classes to bypass definition_check, this list "
       "is to be cleaned up.");
  std::vector<Json::Value> official_definition_check_allowlist;
  bind("definition_check_allowlist", {}, official_definition_check_allowlist,
       "Allow certain classes to bypass definition_check, define in list of "
       "dictionary with classes list and a reason string.");
  for (auto it = official_definition_check_allowlist.begin();
       it != official_definition_check_allowlist.end();
       ++it) {
    const auto& value = *it;
    always_assert_log(value.isObject(),
                      "[IRTypeChecker] Wrong specification: allowlist in array "
                      "not an object");
    JsonWrapper allowlist_item = JsonWrapper(value);
    std::string reason;
    allowlist_item.get("reason", "", reason);
    always_assert_log(
        reason.length() > 10,
        "Please provide a detailed reason for why the classes are allowlisted");
    UnorderedSet<std::string> classes;
    allowlist_item.get("classes", {}, classes);
    insert_unordered_iterable(definition_check_allowlist, classes);
  }
  bind("external_check_allowlist_prefixes", {},
       external_check_allowlist_prefixes,
       "Allow classes that start with given prefixes bypass external_check");
  bind("definition_check_allowlist_prefixes", {},
       definition_check_allowlist_prefixes,
       "Allow classes that start with given prefixes bypass "
       "definition_check");
}

void HasherConfig::bind_config() {
  bind("run_after_each_pass", {}, run_after_each_pass,
       "Records hashes of code, registers, debug positions, and "
       "signatures before the first pass and after each pass. Compare "
       "runs to find the first stage with a different hash; "
       "`--disable-dex-hasher` overrides this setting.");
}

void AssessorConfig::bind_config() {
  bind("run_after_each_pass", run_after_each_pass, run_after_each_pass,
       "Adds `~assessment~` metrics after every pass, including class "
       "and method counts, estimated code size, and source-block "
       "coverage. Use them to see what each pass changed, at the cost of "
       "scanning the program after every pass.");
  bind("run_initially", run_initially, run_initially,
       "Measures the input program before the first pass runs and "
       "records the results as `~PREassessment~` metrics of the first "
       "pass, giving a baseline to compare the per-pass or final "
       "assessments against. Source-block coverage is not included.");
  bind("run_finally", run_finally, run_finally,
       "Records the `~assessment~` metrics once, after the last pass, "
       "without measuring every pass. Adds nothing when "
       "`run_after_each_pass` is already on.");
  bind("run_sb_consistency", run_sb_consistency, run_sb_consistency,
       "Reports, in the `~consistency~check~violations` metric, source "
       "blocks removed in a way that breaks the dominance relationships "
       "recorded when `InsertSourceBlocksPass` ran. Needs "
       "`run_after_each_pass` or `run_finally`, which run the check.");
}

void CheckUniqueDeobfuscatedNamesConfig::bind_config() {
  bind("run_after_each_pass", run_after_each_pass, run_after_each_pass,
       "After each pass, aborts the build on duplicate deobfuscated "
       "method or field names and reports which pass just ran.");
  bind("run_initially", run_initially, run_initially,
       "Aborts the build before any pass runs if two methods, or two "
       "fields, of the input share a deobfuscated name.");
  bind("run_finally", run_finally, run_finally,
       "Aborts the build if two methods, or two fields, share a "
       "deobfuscated name in the final program, checked once after all "
       "passes and the final type check.");
}

void MethodProfileOrderingConfig::bind_config() {
  bind("method_sorting_allowlisted_substrings",
       method_sorting_allowlisted_substrings,
       method_sorting_allowlisted_substrings,
       "Methods that the profiles leave unranked get a cold-start rank "
       "if their deobfuscated name contains one of these strings, so "
       "profile-based orderings place them with the cold-start code.");
  bind("min_appear_percent", min_appear_percent, min_appear_percent,
       "A method must appear in at least this percentage of an "
       "interaction's profiled runs to qualify for primary layout. The "
       "first qualifying interaction wins, with cold start first; "
       "lowering the threshold gives more methods priority.");
  bind("second_min_appear_percent", second_min_appear_percent,
       second_min_appear_percent,
       "Methods that meet this percentage but never qualify for primary "
       "layout are placed after the primary groups. For profile-based "
       "bytecode ordering, this fallback is inactive unless it is below "
       "`min_appear_percent`.");
  bind("skip_similarity_reordering", skip_similarity_reordering,
       skip_similarity_reordering,
       "When code is ordered by method similarity, keeps every method of "
       "a class that has a profile-placed method (judged by this "
       "section's thresholds and substrings) at the front in its "
       "existing order, and reorders only the remaining methods by "
       "similarity. Has no effect when method profiles are missing.");
}

void MethodSimilarityOrderingConfig::bind_config() {
  bind("use_class_level_perf_sensitivity", use_class_level_perf_sensitivity,
       use_class_level_perf_sensitivity,
       "When code is ordered by method similarity, keeps every method of "
       "a perf-sensitive class (such as the classes placed by the "
       "cold-start class ordering) at the front in its existing order, "
       "and reorders only the remaining methods. Can be combined with "
       "`method_profile_order.skip_similarity_reordering`.");
  bind("use_compression_conscious_order", use_compression_conscious_order,
       use_compression_conscious_order,
       "When sorting by method similarity, groups methods using shared "
       "byte sequences in their encoded code, rather than the default "
       "greedy instruction comparison. Both aim to improve DEX "
       "compression.");
  bind("disable", disable, disable,
       "While true, `method_similarity_order` in `bytecode_sort_mode` is "
       "ignored. Set it to false to let that mode place methods with "
       "similar code next to each other in each dex, to improve "
       "compression of the APK.");
  bind("store_name_to_disable", store_name_to_disable, store_name_to_disable,
       "Skip similarity sorting for this DEX store. Other configured "
       "sort modes still apply.");
}

void ProguardConfig::bind_config() {
  bind("evaluate_if_rules", evaluate_if_rules, evaluate_if_rules,
       "Evaluate -if conditions by class/member presence. Disabled by default; "
       "when disabled, following keep rules remain unconditional.");
  bind("blocklist", blocklist, blocklist,
       "Removes input keep rules matching the class, member, and "
       "modifier specifications in this ProGuard rule text. Matching "
       "ignores spelling differences such as whitespace and can also "
       "remove an input rule that uses a different keep command with the "
       "same specifications.");
  bind("disable_default_blocklist", disable_default_blocklist,
       disable_default_blocklist,
       "Stops Redex from automatically removing the broad resource-field "
       "rule `-keepclassmembers class **.R$* { public static <fields>; "
       "}` and `-keepnames class *`. Your explicit `blocklist` still "
       "applies.");
  bind("fail_on_unknown_commands", fail_on_unknown_commands,
       fail_on_unknown_commands,
       "Fails on stray text where a ProGuard command is expected, such "
       "as a class specification with no `-keep` command. Unrecognized "
       "options and unsupported commands, and `-if` unless "
       "`proguard.evaluate_if_rules` is set, are skipped instead.");
  bind("frozen_basedirectory", frozen_basedirectory, frozen_basedirectory,
       "When set, ignore -basedirectory directives in the proguard "
       "configuration file and use the given value instead.");
}

void PassManagerConfig::bind_config() {
  bind("pass_aliases", pass_aliases, pass_aliases,
       "Maps alias names to registered pass names, so a pass can appear "
       "in `redex.passes` under an alias (for example to run it twice "
       "with different settings); each alias reads its own config "
       "section named after the alias. Only passes that support cloning "
       "can be aliased; others abort at startup.");
  bind("jemalloc_full_stats", jemalloc_full_stats, jemalloc_full_stats,
       "In Redex builds that use jemalloc, writes the allocator's full "
       "statistics as JSON to `jemalloc.<pass>.<run>.json` in the `meta` "
       "output directory after every pass, in addition to the summary "
       "memory metrics. Has no effect in builds without jemalloc.");
  bind("check_pass_order_properties", check_pass_order_properties,
       check_pass_order_properties,
       "Checks pass ordering before optimization and fails if a pass "
       "would run without a required property or the final pipeline "
       "would violate its declared requirements. This checks pass "
       "declarations, not bytecode.");
  bind("check_properties_deep", check_properties_deep, check_properties_deep,
       "Checks the actual program before the first pass and after each "
       "pass to verify expected properties, such as DEX reference "
       "limits. This helps pinpoint violations but can add whole-program "
       "scans.");
  bind("dump_mrefs", dump_mrefs, dump_mrefs,
       "From `InterDexPass` onward, records the distinct method "
       "references in each main-store DEX and their sum after every "
       "pass. Use the per-DEX counts to track headroom under the 64K "
       "limit.");

  // This setting moved to its own config. Unbound keys are silently dropped by
  // Configurable, so without this an old config would keep parsing and quietly
  // stop tracking anything -- the worst outcome for a diagnostic feature.
  bool moved_violations_tracking = false;
  bind("violations_tracking", false, moved_violations_tracking,
       "Removed: set `violations_tracking.enabled` at the top level instead.");
  always_assert_log(!moved_violations_tracking,
                    "pass_manager.violations_tracking has moved. Set "
                    "violations_tracking.enabled instead:\n"
                    "  \"violations_tracking\": { \"enabled\": true }");
}

void ViolationsTrackingConfig::bind_config() {
  bind("enabled", enabled, enabled,
       "Track how many source-block violations each pass introduces, and "
       "report them as `~violation~tracking` metrics of that pass.");
  bind("violation_kinds", violation_kinds, violation_kinds,
       "Which kinds of violation to track. Valid names are ChainAndDom, "
       "HotImmediateDomNotHot, HotAllChildrenCold, HotMethodColdEntry, "
       "UncoveredSourceBlocks, HotNoHotPred and "
       "UncoveredThrowDelineatedBlocks. Several kinds share one pass over the "
       "scope, so naming more than one costs little extra. With a single kind "
       "the metrics are reported flat; with several, each kind gets a "
       "sub-scope named after it. Note that sharing the pass also shares the "
       "CFG: kinds whose counters need unreachable blocks removed do so for "
       "the whole method, so a kind that would otherwise see those blocks "
       "counts fewer violations when co-configured with one of them. Counts "
       "are therefore only comparable between runs that name the same set of "
       "kinds.");
  bind("top_n", top_n, top_n,
       "How many of the worst-offending methods to report per pass.");
  bind("methods_to_vis", methods_to_vis, methods_to_vis,
       "Methods whose violating blocks are printed in full, in addition to "
       "the aggregate counts.");
  bind("source_blocks_to_track", source_blocks_to_track, source_blocks_to_track,
       "Track only the methods that carry these source blocks, instead of the "
       "whole scope. Each entry is a `<method>@<id>` descriptor as printed by "
       "SourceBlock::show, or a bare `<method>` to match every block "
       "attributed to it. Descriptors are re-resolved every pass, so a block "
       "is followed as inlining moves or duplicates it, and every carrier "
       "method is reported even when it has no violations.");
  bind("track_intermethod_violations", track_intermethod_violations,
       track_intermethod_violations,
       "Also track inter-method (hot callee with all-cold callers) "
       "violations. This builds a call graph twice per pass.");
  bind("print_all_violations", print_all_violations, print_all_violations,
       "Print every violating block of every method, not just the ones named "
       "by methods_to_vis.");
  bind("ignore_undefined", ignore_undefined, ignore_undefined,
       "Do not count source blocks with undefined values as violations.");
}

void ResourceConfig::bind_config() {
  bind("customized_r_classes", {}, customized_r_classes,
       "List exact DEX class descriptors, such as "
       "`Lcom/example/ResourceIds;`, for custom resource ID holders. "
       "Redex treats them like generated R classes when renumbering "
       "resources, but allows extra methods.");
  bind("canonical_entry_types", {}, canonical_entry_types,
       "With `finalize_resource_table`, identical entry data within each "
       "named APK resource type and configuration is stored once. For "
       "app bundles, a non-empty list tells resource obfuscation to "
       "enable deduplication in `BundleConfig.pb`, if present.");
  bind("sort_key_strings", false, sort_key_strings,
       "When the `finalize_resource_table` step rewrites an APK's "
       "resource table, sorts each package's resource name (key) strings "
       "in the order the Android runtime's binary search expects and "
       "marks the pool as sorted, so name lookups can use binary search "
       "instead of a linear scan. Has no effect on app bundles.");
}

void DexOutputConfig::bind_config() {
  bind("parallel_dex_writing", parallel_dex_writing, parallel_dex_writing,
       "Prepare multi-dex output and write dex bytes in parallel, while "
       "preserving serial debug registration, symbol output, and metrics. "
       "Supports both compression-conscious and greedy method-similarity "
       "ordering. Disable to use the sequential dex writer.");
  bind("parallel_dex_writing_max_batch_size",
       parallel_dex_writing_max_batch_size, parallel_dex_writing_max_batch_size,
       "Maximum simultaneous dex output buffers; must be positive. Batches "
       "complete in dex order.");
  always_assert_log(parallel_dex_writing_max_batch_size > 0,
                    "parallel_dex_writing_max_batch_size must be positive");
  bind("write_class_sizes", write_class_sizes, write_class_sizes,
       "Writes `meta/redex-class-sizes.csv` with each class's "
       "deobfuscated name and the size in bytes of its encoded field and "
       "method lists, excluding method code. Classes without class data "
       "are omitted.");
  bind("write_method_sizes", write_method_sizes, write_method_sizes,
       "Record the authoritative post-lowering per-method code_item byte size "
       "into enhanced_dex_stats_t::method_size. Forced on by --emit-dexvt.");
  bind(
      "emit_class_order_sample", emit_class_order_sample,
      emit_class_order_sample,
      "Emit a segment-aware, sampled class-placement fingerprint for "
      "root-store (main-APK) classes into output_stats.class_order_sample, "
      "used to compare class placement across builds per dex-ordering regime.");
  bind("class_order_sample_cap", class_order_sample_cap, class_order_sample_cap,
       "Target number of sampled classes in the cold (cross-dex-ref-minimized) "
       "segment when emit_class_order_sample is set; the primary and betamap "
       "segments are always kept in full.");
}

void Dex2oatConfig::bind_config() {
  bind("huge_method_max", huge_method_max, huge_method_max,
       "dex2oat does not compile a method with more code units than this. "
       "Mirrors ART's `huge_method_threshold_`, whose default is 10000 and "
       "which dex2oat applies with a strict `>`. Raise it beyond any real "
       "method to disable the gate.");
}

void JarLoaderConfig::bind_config() {
  bind("legacy_mode", legacy_mode, legacy_mode,
       "For library JAR classes that duplicate app DEX classes, legacy "
       "mode keeps the DEX definition unless the descriptor starts with "
       "`Landroid` (including `androidx`). Turn it off to use "
       "`allowed_prefixes` instead; duplicates on Redex's "
       "duplicate-class allowlist bypass both policies.");
  bind("allowed_prefixes", allowed_prefixes, allowed_prefixes,
       "With `legacy_mode` off, allow library JAR classes to duplicate "
       "app DEX classes whose descriptors start with these prefixes, "
       "such as `Lcom/example/`. Redex keeps the DEX definition; an "
       "empty list adds no exceptions to the duplicate check.");
}

void GlobalConfig::bind_config() {
  bool bool_param;
  std::string string_param;
  std::unordered_map<std::string, std::string> string_map_param;
  std::vector<std::string> string_vector_param;
  uint32_t uint32_param;
  int64_t int64_param;
  size_t size_t_param;
  double double_param;
  Json::Value json_param;
  // Sorted alphabetically
  bind("agg_method_stats_files", {}, string_vector_param,
       "CSV files with per-method execution statistics. Redex uses them "
       "to identify frequently run code, order method bodies, and select "
       "baseline profile entries. It retries unmatched rows after each "
       "pass so they can match newly created methods.");
  bind("baseline_profile_agg_method_stats_files", {}, string_vector_param,
       "Adds CSVs in `agg_method_stats_files` format for baseline "
       "profile generation. Redex looks here only when it cannot find "
       "the requested interaction in the main profiles or an applicable "
       "manual profile.");
  bind("agg_method_stats_ignore_split_methods", false, bool_param,
       "Never match split methods (names containing `$split$`) to method "
       "profile rows by name. Split names give a position, not the code, so "
       "the split with a given name can hold different code from the "
       "profiled one.");
  bind("android_sdk_api_15_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 15. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_16_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 16. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_17_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 17. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_18_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 18. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_19_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 19. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_21_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 21. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_23_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 23. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_25_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 25. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_26_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 26. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_27_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 27. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_28_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 28. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("android_sdk_api_29_file", "", string_param,
       "Supplies the list of framework classes, methods, and fields to "
       "use when the app's minimum SDK is 29. Redex consults it before "
       "moving or merging code so it does not introduce references to "
       "framework APIs unavailable at that level.");
  bind("bytecode_sort_mode", {}, string_vector_param,
       "Orders method bodies within each output dex; earlier keys take "
       "precedence. `class_order` follows class layout, `clinit_order` "
       "puts static initializers first, `method_profiled_order` uses "
       "method profile data, `method_coldstart_order` follows "
       "`coldstart_methods_file`, and `method_similarity_order` groups "
       "similar code for compression. Unrecognized keys, and an empty "
       "list, sort by class, method name and signature.");
  bind("class_frequencies", "", string_param,
       "Supplies per-class usage frequencies for dex layout. List "
       "space-separated interaction names on the first line, then one "
       "`Lcom/foo/Bar;,n1 n2 ...` row per class, with one percentage per "
       "interaction. With `InterDexPass.move_coldstart_classes`, include "
       "`ColdStart` so Redex can move eligible classes toward the "
       "interactions that use them more.");
  bind("coldstart_classes", "", string_param,
       "Lists classes in startup order as whitespace-separated entries "
       "such as `com/foo/Bar.class`. `InterDexPass` uses the list to "
       "guide dex layout, and baseline profile generation can use it to "
       "identify startup classes. Redex translates the names through "
       "`proguard_map`.");
  bind("coldstart_methods_file", "", string_param,
       "Lists method descriptors in startup order, separated by "
       "whitespace, for example `Lcom/foo/Bar;.run:()V`. Use "
       "`bytecode_sort_mode` with `method_coldstart_order` to place "
       "listed methods first, or `SortRemainingClassesPass` with "
       "`sort_for_speed` to guide class layout. Both ignore unknown "
       "methods and reject duplicate definitions in the list.");
  bind("compute_xml_reachability", false, bool_param,
       "Keeps classes and methods that Android can load or call through "
       "the manifest or layout XML, including views and "
       "`android:onClick` handlers. This is on unless explicitly set to "
       "false and requires an unpacked app directory (`apk_dir`).");
  bind("deep_data_enabled_interactions", {}, string_vector_param,
       "Filters the method and block profiles that `redex.py` reads from "
       "`--packed-profiles` by interaction name. When "
       "`--baseline-profile-config` is supplied, method profiles needed "
       "by it are passed through as well. An empty list does not filter, "
       "and `--deep-data-enabled-interactions` overrides it.");
  bind("unused_keep_rule_abort", false, bool_param,
       "Fails the run and lists any keep rules that Redex reports as "
       "unused. Use it to catch stale rules early.");
  bind("debug_info_kind", "", string_param,
       "Empty or `no_custom_symbolication` keeps the original line "
       "numbers, which can be misleading for inlined code. "
       "`per_method_debug` writes remapped positions, while "
       "`no_positions` omits them from the dex and writes a separate "
       "map. `iodi` and `iodi2` use instruction offsets so methods can "
       "share debug data and reduce dex size.");
  bind("default_class_frequencies", "", string_param,
       "Fallback for `class_frequencies`, used only when "
       "`class_frequencies` is empty, so a per-build value can override "
       "one configured by default.");
  bind("default_coldstart_classes", "", string_param,
       "Fallback for `coldstart_classes`, used only when "
       "`coldstart_classes` is empty, so a per-build value can override "
       "one configured by default.");
  bind("dex_output_buffer_size", size_t{64} * 1024 * 1024, size_t_param,
       "Sets the size limit in bytes for each output dex. Redex aborts "
       "if a dex reaches the limit, so raise it only if a single dex "
       "needs more room. `bytecode_debugger` doubles the effective "
       "limit.");
  bind("disable_violation_fixes", false, bool_param,
       "Undoes the fixes to block-level execution counts made since September "
       "2025, so that a build with them can be compared with one without: "
       "optimizations then create, copy and combine those counts as they did "
       "before the fixes, and `preserve_count_integrity` has no effect.");
  bind("emit_class_method_info_map", false, bool_param,
       "Writes `redex-class-method-info-map.txt` in the metadata "
       "directory. It lists original and output names, method counts per "
       "class, and each method's instruction size in 16-bit code units, "
       "so you can see which methods account for the most bytecode.");
  bind("emit_dexvt", false, bool_param,
       "Writes newline-delimited JSON and companion files for inspecting "
       "optimized code offline. The export includes method disassembly "
       "before instruction lowering, final code sizes, profile data, "
       "callers, and class and field records.");
  bind("iodi_layer_mode", "full", string_param,
       "IODI layer mode. One of \"full\", \"skip-layer-0-at-api-26\" or "
       "\"always-skip-layer-0\"");
  bind("iodi_program_byte_weight", iodi::kDefaultProgramByteWeight,
       double_param,
       "What one byte of a shared IODI debug program costs against one byte "
       "of a method's own debug info when the dex writer picks which "
       "methods use IODI. Must be finite and not negative; 1.0 counts both "
       "as written. IODI program entries are one repeated byte, so an app "
       "whose dex ships compressed pays far less for them and can set a "
       "value below 1. At 0 the plan ignores program bytes; the dexlayout "
       "limits still apply.");
  bind("iodi_share_sparse_programs", false, bool_param,
       "Lets methods that IODI's dense debug programs leave out share sparse "
       "programs, with a line entry at each offset where a user's position "
       "starts rather than at every offset, "
       "instead of each keeping its normal debug info, wherever a shared "
       "program writes fewer bytes. Stays within the same dexlayout limits.");
  bind("force_single_dex", false, bool_param,
       "Combines the input dex files into one before the passes run. "
       "InterDex then keeps everything in that one dex instead of "
       "splitting it to stay under dex reference limits, so writing the "
       "result fails if it does not fit.");
  bind("emit_incoming_hashes", false, bool_param,
       "Writes class, field and method hashes to "
       "`meta/incoming_hashes.txt` before optimization passes run. "
       "Compare reports to spot input changes, not to prove two inputs "
       "are identical.");
  bind("emit_outgoing_hashes", false, bool_param,
       "Writes class, field and method hashes to "
       "`meta/outgoing_hashes.txt` after the optimization passes. "
       "Compare reports to spot changes in optimized code before it is "
       "written to dex.");
  bind(
      "emit_stable_class_keys", false, bool_param,
      "When true, compute the stable name of every input class whose name "
      "carries a compiler ordinal (`Feed$1`, `Feed$$ExternalSyntheticLambda0`) "
      "and write `meta/redex-stable-class-keys.txt` (UTF-8) beside the final "
      "output dexes, as lines that pair an output class, by its deobfuscated "
      "name, with a value. An input class's value is its stable name or, for "
      "a class without an ordinal, its own deobfuscated name when no other "
      "input class has that name; a class Redex created has none. An output "
      "class with an ordinal gets a line with its value, or `-` when it has "
      "none. A class that absorbed input classes in a merge gets its own line "
      "first (its value or `-`), then one line per distinct value of the "
      "classes it absorbed, other than its own; but a merger without an "
      "ordinal gets no lines unless one of those classes has a value. A "
      "deobfuscated name several output classes share gets no line. A class "
      "without an ordinal whose name reads as a stable name gives no line, as "
      "an absorbed class or as a merger. With `preserve_input_dexes`, write "
      "nothing; stable names are then computed only when the config, or a "
      "list whose stable names Redex reads, contains text in a stable name's "
      "form. Changes no output dex.");
  bind("enable_check_cast_value_preservation", false, bool_param,
       "When true, constant propagation keeps a `check-cast` operand's value "
       "across the cast, instead of carrying only null");
  bind("enable_param_exit_value_summary", false, bool_param,
       "When true, infer a per-parameter exit-value summary via IPCP and use "
       "it to refine no-throw facts on statically-dispatched invoke edges");
  bind("ignore_no_keep_rules", {}, bool_param,
       "By default Redex refuses to run, with an error, when the "
       "ProGuard configuration contains no keep rules at all, because "
       "without them it cannot tell which code is reached by reflection, "
       "from native code or from classes that are not part of the app. Set "
       "this to run anyway, e.g. for test inputs or apps whose entry points "
       "are all kept by other means.");
  bind("instruction_size_bitwidth_limit", 0u, uint32_param,
       "When nonzero (valid values 0 to 31), Redex aborts while writing "
       "the output if any method's encoded code item -- header, "
       "instructions, try entries and handler tables, in bytes -- "
       "exceeds 2 to the power of this value. A guard for consumers that "
       "cannot handle large methods; 0 disables the check.");
  bind("instrument_pass_enabled", false, bool_param,
       "Enables tracing and profiling in `InstrumentPass`. Unlike "
       "`--enable-instrument-pass`, this does not tell other passes that "
       "the build is instrumented.");
  bind("json_serde_supercls", {}, string_vector_param,
       "Lists base class descriptors for generated JSON serializers and "
       "deserializers. Redex excludes subclasses of those bases from a "
       "rewrite that changes the return types of methods that never "
       "return.");
  bind("keep_all_annotation_classes", true, bool_param,
       "Protects every annotation class from removal and renaming unless "
       "a keep rule explicitly allows it; their members are not covered. "
       "Set to false to let unused annotation types be removed and "
       "renamed.");
  bind("record_accessed_rules", true, bool_param,
       "Writes sorted ProGuard rule reports to "
       "`meta/redex-used-proguard-rules.txt` and "
       "`meta/redex-unused-proguard-rules.txt`, covering keep rules and "
       "`-assumenosideeffects` and `-assumevalues`. Use the unused "
       "report to investigate stale rules.");
  bind("keep_methods", {}, string_vector_param);
  bind("keep_packages", {}, string_vector_param,
       "Lists class descriptor prefixes, such as `Lcom/example/json/`, "
       "whose matching classes and subclasses Redex treats as referenced "
       "by name. With `relaxed_keep_class_members`, this can let member "
       "keep rules still keep instance members of a reachable matching "
       "class. Use keep rules to protect the classes themselves.");
  bind("lower_with_cfg", {}, bool_param,
       "Just before instruction lowering, rebuilds and re-linearizes "
       "every method's control-flow graph once more, which removes empty "
       "blocks (a block holding only a `goto`) that dex2oat on Android "
       "6.0 is known to compile into bogus machine code. The code treats "
       "an unset key as true, so this runs unless explicitly set to "
       "false.");
  bind("mem_stats", true, bool_param,
       "On Linux, records peak and current resident memory in bytes at "
       "the end of each pass, along with changes since the pass started. "
       "Enabling `STATS` tracing also turns on collection and prints the "
       "measurements.");
  bind("mem_stats_per_pass", true, bool_param,
       "When memory collection is enabled, Redex tries to reset the "
       "Linux peak resident memory counter before each pass and selected "
       "output stages. Disable this to keep the whole-run peak.");
  bind("min_sdk_override", 0, int64_param,
       "A positive Android API level that Redex uses instead of the "
       "manifest's `minSdkVersion` when deciding which platform APIs and "
       "runtime behavior it may rely on. Use only a level the app really "
       "supports; 0 or a negative value keeps the detected level.");
  bind("no_optimizations_annotations", {}, string_vector_param,
       "Lists annotation descriptors such as "
       "`Lcom/example/DoNotOptimize;`. A method carrying one is marked "
       "`no_optimizations`, which requires Redex to treat its code as "
       "unknown and leave it as written. No pass may inline anything into "
       "it, or rewrite its code except in four ways. Register allocation "
       "may still rework its registers. Reference resolution may still "
       "rewrite a method or field reference to name the definition it "
       "already resolves to. For example, if `Child` inherits `m` from "
       "`Base`, a call that names `Child.m` may name `Base.m` instead. That "
       "changes how the reference is spelled, not what it refers to. A pass "
       "that generates a placeholder's body may write it. Some static "
       "fields hold ids that Redex may renumber at build time, such as "
       "dependency-injection ids. Redex may replace a read of such a field "
       "with the id's final value, which still selects the same target. "
       "Once no code references the field, the mark does not prevent Redex "
       "from removing it, even while the marked method remains. No pass may "
       "copy the marked method's body, or learn anything from the body for use "
       "elsewhere, such as what a call to it returns or does. While the method "
       "exists, the classes, methods and fields it still references after "
       "these rewrites must stay. Their names may change, but their types and "
       "whether they are static may not. Use it when the code that runs may "
       "differ from the code Redex sees, or may depend on where it runs. "
       "Annotating a class does not set `no_optimizations` on its methods.");
  bind("no_optimizations_blocklist", {}, string_vector_param,
       "Lists class descriptor prefixes such as `Lcom/example/legacy/`. "
       "Methods in matching classes and their subclasses are marked "
       "`no_optimizations`, with the meaning that "
       "`no_optimizations_annotations` describes.");
  bind("polymorphic_zero_constants", false, bool_param,
       "Keeps a `const 0` both the int 0 and null after an int or reference "
       "read, as Android's verifiers do, so passes still know the register "
       "is null and may emit code that reads one zero both ways. When off, "
       "the first such read makes the zero an int or a reference.");
  bind("relaxed_constructor_this_escape_check", false, bool_param,
       "Controls how `FinalInlinePassV2` and global type analysis check "
       "whether other code can read a field while a constructor is still "
       "running. When on, Redex does not count a store of the object under "
       "construction into one of its own fields as an escape (a point after "
       "which other code may reach the object). Redex must know that the "
       "target is the object, and a class of the app must declare the field, "
       "as in `this.self = this`. This applies to stores in the constructor "
       "and in the methods it calls; Redex then treats loads of that field as "
       "possibly yielding the object. When off, Redex counts every store of "
       "the unfinished object into a field as an escape and assumes that other "
       "code may read any of its fields from there on. `FinalInlinePassV2` may "
       "then keep a field read that it could replace with a constant, and "
       "global type analysis may leave a field's type unknown.");
  bind("preserve_count_integrity", false, bool_param,
       "Use this with block-level profiles that contain execution "
       "counts. When supported rewrites copy or combine blocks, Redex "
       "apportions or adds counts instead of treating them like hot/cold "
       "markers.");
  bind("preserve_input_dexes", {}, bool_param,
       "Runs the passes but skips writing optimized dex files, so "
       "`redex.py` keeps the original dex files when repackaging. Use "
       "this to collect reports without replacing the app's bytecode; "
       "resource passes can still change the package.");
  bind("proguard_map", "", string_param,
       "Path to the ProGuard-style mapping file for already obfuscated "
       "input. Redex uses the original names for keep-rule matching and "
       "reports where the map provides them, and fails if the specified "
       "file cannot be opened.");
  bind("prune_unexported_components", {}, string_vector_param,
       "List `activity`, `activity-alias`, or both to let Redex remove "
       "unused target classes of those manifest entries that are not "
       "exported and have no intent filters. These classes are not "
       "renamed and their manifest entries stay in place. The setting "
       "only applies when XML reachability is enabled for the unpacked "
       "app.");
  // Relies on L33: Redex takes the listed methods as pure without checking
  // their bodies.
  bind("pure_methods", {}, string_vector_param,
       "Lists full method descriptors, such as "
       "`Lcom/example/Util;.hash:(Ljava/lang/String;)I`, for calls Redex "
       "may remove if unused or reuse if repeated. List only methods "
       "with no observable side effects whose results depend solely on "
       "their arguments.");
  bind("finalish_field_names", {}, string_vector_param,
       "Lists simple field names, such as `mValue`, whose reads Redex "
       "may reuse across calls during common-subexpression elimination. "
       "A name applies across classes, so list it only if matching "
       "fields are not reassigned after initialization.");
  bind("record_keep_reasons", {}, bool_param,
       "Records which keep rules and entry-point checks marked classes, "
       "methods, and fields. Enable it with `dump_keep_reasons` or "
       "`dump_proguard_lens` to see why Redex kept a definition.");
  bind("dump_keep_reasons", {}, bool_param,
       "Writes `redex-keep-reasons.txt` in the metadata directory so you "
       "can see why classes, methods, and fields were marked to keep "
       "before optimization. Requires `record_keep_reasons`.");
  bind("dump_proguard_lens", false, bool_param,
       "Writes two JSON reports in the metadata directory to help "
       "explain why code was kept or removed. "
       "`redex-proguard-lens-initial.json` shows keep and assume rule "
       "matches, parser warnings, and the initial state of classes and "
       "members; `redex-proguard-lens-final.json` shows names and keep "
       "state after the passes. Enable `record_keep_reasons` for "
       "per-item explanations.");
  bind("string_sort_mode", "", string_param,
       "Changes where string data sits in each dex, not the sorted "
       "string ID table. `class_order` puts type and static-initializer "
       "strings ahead of other method strings for locality; "
       "`class_strings` puts class descriptors first; `coldstart_strings` "
       "puts the strings that cold-start code references first, where "
       "cold-start code is a method whose `ColdStart` method profile, or a "
       "block whose positive `ColdStart` source-block value, appears in at "
       "least `method_profile_order.min_appear_percent` of the samples; "
       "its `const-string` literals come first, then the type, member and "
       "proto strings it references. Other values use the normal sorted "
       "layout.");
  bind("write_cfg_each_pass", false, bool_param,
       "With `dump_cfg_classes` set, saves the accumulated control-flow "
       "graph dump to `meta/redex-cfg-dumps.cfg` after each pass instead "
       "of waiting until the end. This lets you inspect earlier passes "
       "when a later pass fails.");
  bind("dump_cfg_classes", "", string_param,
       "Give class descriptors back to back, such as "
       "`Lcom/foo/Bar;Lcom/foo/Baz;`, to trace how passes change their "
       "methods. Redex writes `redex-cfg-dumps.cfg` in c1visualizer "
       "format in the metadata directory. Set `write_cfg_each_pass` to "
       "save the report as the run progresses.");
  bind("slow_invariants_debug", false, bool_param,
       "Enables extra checks on method references, control-flow graphs, "
       "and some pass results. Use it to diagnose Redex failures; the "
       "extra checks can slow the run.");
  bind("insert_remarks", false, bool_param);
  bind("use_thread_pool", false, bool_param,
       "Runs the workers of Redex's work queues and priority thread pools "
       "on one pool of reused threads, instead of starting and joining new "
       "threads each time. The pool grows to the largest number of workers "
       "running at once and keeps those threads until Redex exits. It has "
       "no effect when Redex runs on macOS.");
  // Enabled for ease of testing, apps expected to opt-out
  bind("enable_bleeding_edge_app_bundle_support", true, bool_param);
  bind("no_devirtualize_annos", {}, string_vector_param,
       "Lists annotation descriptors such as "
       "`Lcom/example/DoNotStaticize;`. `MethodDevirtualizationPass` "
       "will not make annotated methods static, and "
       "`RemoveUnusedArgsPass` will not change signatures in their "
       "override groups.");
  bind("create_init_class_insns", true, bool_param,
       "Preserves class initialization when optimizations remove a "
       "trigger such as a static field read. Setting it to false lets "
       "those optimizations drop the trigger, which can delay or skip "
       "side effects from the static initializer.");
  bind("finalize_resource_table", false, bool_param,
       "After all passes, rewrites `resources.arsc` once to drop global "
       "strings and per-package key strings that no resource entry "
       "references any more, such as those left behind by passes that "
       "remove resources or shorten names. It needs `apk_dir` and leaves "
       "the proto resource tables of app bundles unchanged. It is also "
       "the step that applies `resources.sort_key_strings`.");
  bind("check_required_resources", {}, string_vector_param,
       "Resource entry names (bare names such as `app_name`, without "
       "package or type) that must exist in the app's resource table. "
       "Redex checks them before running passes and again after writing "
       "the final resources, and aborts if any is missing, guarding "
       "against resource removal deleting something the app looks up at "
       "runtime.");
  bind("update_method_profiles_stats", false, bool_param,
       "Carries method profile data to replacements made by class "
       "merging and to the methods that survive duplicate removal in "
       "`VirtualMergingPass`. It adds call counts and keeps the earliest "
       "profile order, so later profile-guided passes can still see "
       "those calls.");
  bind("complement_betamap_with_method_profiles_symbols", "", string_param,
       "Adds classes from the `ColdStart` method profile to the "
       "`coldstart_classes` list, inserting them before the list's "
       "`ColdStart20PctEnd` and `ColdStart1PctEnd` markers. `all` "
       "considers methods seen in at least 1% of cold starts, `anon` "
       "limits this to likely anonymous classes, and `all-20pct` uses "
       "only methods seen in at least 20%. Empty or `disabled` leaves "
       "the list unchanged.");
  bind("recognize_betamap_coldstart_pct_marker", false, bool_param,
       "When class merging groups classes by `coldstart_classes`, use "
       "`ColdStart20PctEnd` and `ColdStart1PctEnd` as additional group "
       "boundaries. This keeps more startup groups separate without "
       "making the markers dex boundaries.");
  bind("baseline_profile", {}, json_param,
       "Maps baseline profile names to settings such as which recorded "
       "interactions to use and which manual profile files to include. A "
       "non-empty object must contain `default`. A directory set in "
       "`baseline_profile_config` takes precedence.");
  bind("baseline_profile_config", "", string_param,
       "Directory containing `baseline_profile_configs.json`, which has "
       "the same structure as `baseline_profile` and replaces it when "
       "set. File names in each entry's `manual_profiles` are resolved "
       "relative to this directory.");
  bind("preprocessed_baseline_profile_directory", "", string_param,
       "Directory of class lists for `ArtProfileWriterPass`, named "
       "`<config>-baseline-profile.txt` (`manual-baseline-profile.txt` "
       "for the manual profile). List one original class descriptor per "
       "line to add classes to the corresponding ART profile.");
  bind("evaluate_package_name", true, bool_param,
       "When true, AndroidManifest.xml will be consulted for the application "
       "package name, and applied during constant propagation.");
  bind("enforce_class_order", false, bool_param,
       "When true, check class order is obeyed to fulfill dex37 verifier "
       "requirements.");
  bind("support_dex_version", dex_version::kBaseline, uint32_param,
       "Dex Version to support. Officially support 35 for now. Allow "
       "configuring for experiment. Do not use higher version.");

  for (const auto& entry : m_registry) {
    m_global_configs.emplace(entry.name,
                             entry.bind_operation(this, entry.name));
  }
}

GlobalConfigRegistryEntry::GlobalConfigRegistryEntry(
    std::string name, BindOperationFn bind_operation)
    : name(std::move(name)), bind_operation(std::move(bind_operation)) {}

GlobalConfigRegistry& GlobalConfig::default_registry() {
  static GlobalConfigRegistry registry{
      register_as<InlinerConfig>("inliner"),
      register_as<IRTypeCheckerConfig>("ir_type_checker"),
      register_as<HasherConfig>("hasher"),
      register_as<AssessorConfig>("assessor"),
      register_as<CheckUniqueDeobfuscatedNamesConfig>(
          "check_unique_deobfuscated_names"),
      register_as<MethodProfileOrderingConfig>("method_profile_order"),
      register_as<MethodSimilarityOrderingConfig>("method_similarity_order"),
      register_as<ProguardConfig>("proguard"),
      register_as<PassManagerConfig>("pass_manager"),
      register_as<ViolationsTrackingConfig>("violations_tracking"),
      register_as<ResourceConfig>("resources"),
      register_as<DexOutputConfig>("dex_output"),
      register_as<JarLoaderConfig>("jar_loader"),
      register_as<Dex2oatConfig>("dex2oat"),
  };
  return registry;
}
