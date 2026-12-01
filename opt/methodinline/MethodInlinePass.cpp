/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodInlinePass.h"
#include "ConfigFiles.h"
#include "Debug.h"
#include "PassManager.h"

void MethodInlinePass::bind_config() {
  size_t cost_invoke;
  bind("cost_invoke",
       (size_t)(DEFAULT_COST_CONFIG.cost_invoke * 100),
       cost_invoke,
       "Estimated size of a call that inlining removes, in hundredths of "
       "a code unit (370 means 3.7 code units). The move-result and "
       "argument moves are priced separately.");
  m_inliner_cost_config.cost_invoke = (float)cost_invoke / (float)100;
  size_t cost_move_result;
  bind("cost_move_result",
       (size_t)(DEFAULT_COST_CONFIG.cost_move_result * 100),
       cost_move_result,
       "Estimated size, in hundredths of a code unit, of the move-result "
       "after a call whose result is used (300 means 3 code units); "
       "inlining such a call is credited with this saving on top of the "
       "call itself. Raising it favors inlining calls whose return value "
       "is consumed.");
  m_inliner_cost_config.cost_move_result = (float)cost_move_result / (float)100;
  bind("cost_method",
       DEFAULT_COST_CONFIG.cost_method,
       m_inliner_cost_config.cost_method,
       "Fixed size, in code units, credited for deleting a method (its "
       "metadata, beyond its body) when every call to it can be inlined. "
       "Only matters when the global inliner allows inlining callees "
       "with multiple callers; raising it favors inlining such callees "
       "everywhere so they can be removed.");
  bind("unused_args_discount",
       DEFAULT_COST_CONFIG.unused_args_discount,
       m_inliner_cost_config.unused_args_discount,
       "Code units subtracted from a callee's estimated inlined size for "
       "each argument the inlined body no longer reads, since the caller "
       "may stop computing it. An argument of unknown value counts once; "
       "known values are weighted by the matching "
       "`unused_arg_*_multiplier`.");
  bind("reg_threshold_1",
       DEFAULT_COST_CONFIG.reg_threshold_1,
       m_inliner_cost_config.reg_threshold_1,
       "Above this many register operands, an instruction is charged "
       "extra estimated code units for likely register moves: half its "
       "operand count, or the full count once it exceeds this value plus "
       "`reg_threshold_2`. For the removed call, the callee's argument "
       "count is used.");
  bind("reg_threshold_2",
       DEFAULT_COST_CONFIG.reg_threshold_2,
       m_inliner_cost_config.reg_threshold_2,
       "How many registers beyond `reg_threshold_1` an instruction may "
       "use while its extra estimated register-move cost stays at half "
       "its register count; past that the extra cost is its full "
       "register count.");
  bind("op_init_class_cost",
       DEFAULT_COST_CONFIG.op_init_class_cost,
       m_inliner_cost_config.op_init_class_cost,
       "Estimated code units charged for each pending "
       "class-initialization instruction in a callee (an internal marker "
       "that is later lowered to a static field read that triggers the "
       "class's static initializer, or removed).");
  bind("op_injection_id_cost",
       DEFAULT_COST_CONFIG.op_injection_id_cost,
       m_inliner_cost_config.op_injection_id_cost,
       "Estimated code units charged for each dependency-injection "
       "binding-id placeholder in copied code, which Redex later turns "
       "into a constant load.");
  bind("op_unreachable_cost",
       DEFAULT_COST_CONFIG.op_unreachable_cost,
       m_inliner_cost_config.op_unreachable_cost,
       "Estimated code units charged for each placeholder value Redex "
       "inserts where execution cannot continue normally, such as after "
       "a call known not to return.");
  bind("op_move_exception_cost",
       DEFAULT_COST_CONFIG.op_move_exception_cost,
       m_inliner_cost_config.op_move_exception_cost,
       "Extra estimated code units charged for each move-exception "
       "(catch handler entry) in a callee, standing in for the try/catch "
       "bookkeeping a handler adds to the dex. Raising it discourages "
       "inlining callees with exception handlers.");
  bind("insn_cost_1",
       DEFAULT_COST_CONFIG.insn_cost_1,
       m_inliner_cost_config.insn_cost_1,
       "Extra estimated code units for each ordinary callee instruction "
       "that references a method, field, type or string.");
  bind("insn_has_data_cost",
       DEFAULT_COST_CONFIG.insn_has_data_cost,
       m_inliner_cost_config.insn_has_data_cost,
       "Extra estimated code units for each callee instruction with an "
       "attached data payload (such as `fill-array-data`), added "
       "together with the payload's own size.");
  bind("insn_has_lit_cost_1",
       DEFAULT_COST_CONFIG.insn_has_lit_cost_1,
       m_inliner_cost_config.insn_has_lit_cost_1,
       "Extra estimated code units for each callee instruction whose "
       "literal does not fit in 32 bits (a wide constant).");
  bind("insn_has_lit_cost_2",
       DEFAULT_COST_CONFIG.insn_has_lit_cost_2,
       m_inliner_cost_config.insn_has_lit_cost_2,
       "Extra estimated code units for each callee instruction whose "
       "literal fits in 32 but not 16 bits; also used for resource-id "
       "constants.");
  bind("insn_has_lit_cost_3",
       DEFAULT_COST_CONFIG.insn_has_lit_cost_3,
       m_inliner_cost_config.insn_has_lit_cost_3,
       "Extra estimated code units for each callee instruction whose "
       "literal fits in 16 bits but is too large for the short form "
       "(outside -8..7 for constant loads, -128..127 for other "
       "instructions).");
  bind("cross_dex_penalty_coe1",
       DEFAULT_COST_CONFIG.cross_dex_penalty_coe1,
       m_inliner_cost_config.cross_dex_penalty_coe1,
       "Estimated code units charged per distinct reference to an app "
       "method that inlining copies from a non-private callee into "
       "another class. Raising it discourages inlining callees that "
       "carry many such references.");
  bind("cross_dex_penalty_coe2",
       DEFAULT_COST_CONFIG.cross_dex_penalty_coe2,
       m_inliner_cost_config.cross_dex_penalty_coe2,
       "Estimated code units charged per distinct app field or type "
       "reference that inlining copies from a non-private callee into "
       "another class. When deciding whether to inline all calls, it "
       "applies only if the callers span several classes.");
  bind("cross_dex_penalty_const",
       DEFAULT_COST_CONFIG.cross_dex_penalty_const,
       m_inliner_cost_config.cross_dex_penalty_const,
       "Flat cost, in code units, added when inlining would copy any "
       "internal method, field or type reference into a different class, "
       "under the same conditions as `cross_dex_penalty_coe2`. Raising "
       "it discourages cross-class inlining of callees that reference "
       "other app code at all.");
  bind("cross_dex_bonus_const",
       DEFAULT_COST_CONFIG.cross_dex_bonus_const,
       m_inliner_cost_config.cross_dex_bonus_const,
       "Code units credited when inlining every call would let the "
       "callee be removed and the callee references no other method. "
       "Zero gives no credit.");
  bind("unused_arg_zero_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_zero_multiplier,
       m_inliner_cost_config.unused_arg_zero_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is known to be zero or null. Lower it if dropping such "
       "arguments saves little in the caller.");
  bind("unused_arg_non_zero_constant_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_non_zero_constant_multiplier,
       m_inliner_cost_config.unused_arg_non_zero_constant_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is a known non-zero numeric constant. Lower it if "
       "dropping such arguments saves little in the caller.");
  bind("unused_arg_nez_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_nez_multiplier,
       m_inliner_cost_config.unused_arg_nez_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is known to be non-zero or non-null without a known "
       "exact value. Lower it if dropping such arguments saves little in "
       "the caller.");
  bind("unused_arg_interval_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_interval_multiplier,
       m_inliner_cost_config.unused_arg_interval_multiplier,
       "Scales `unused_args_discount` for an unused argument whose "
       "numeric value is partly known but is neither an exact constant "
       "nor known to be non-zero. An argument of unknown value counts as "
       "1.");
  bind("unused_arg_singleton_object_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_singleton_object_multiplier,
       m_inliner_cost_config.unused_arg_singleton_object_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is a known object uniquely held by a static field. "
       "Lower it if dropping such arguments saves little in the caller.");
  bind("unused_arg_object_with_immutable_attr_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_object_with_immutable_attr_multiplier,
       m_inliner_cost_config.unused_arg_object_with_immutable_attr_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is an object with known immutable attributes (such as a "
       "cached boxed integer). Lower it if dropping such arguments saves "
       "little in the caller.");
  bind("unused_arg_string_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_string_multiplier,
       m_inliner_cost_config.unused_arg_string_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is a known string constant. Lower it if dropping such "
       "arguments saves little in the caller.");
  bind("unused_arg_class_object_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_class_object_multiplier,
       m_inliner_cost_config.unused_arg_class_object_multiplier,
       "Weight, relative to 1 for an argument of unknown value, with "
       "which an unused callee parameter counts toward "
       "`unused_args_discount` when the call-site analysis shows the "
       "argument is a known class literal. Lower it if dropping such "
       "arguments saves little in the caller.");
  bind("unused_arg_new_object_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_new_object_multiplier,
       m_inliner_cost_config.unused_arg_new_object_multiplier,
       "Scales `unused_args_discount` for an unused argument that "
       "call-site analysis identifies as a newly created object or "
       "array. An argument of unknown value counts as 1.");
  bind("unused_arg_other_object_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_other_object_multiplier,
       m_inliner_cost_config.unused_arg_other_object_multiplier);
  bind("unused_arg_not_top_multiplier",
       DEFAULT_COST_CONFIG.unused_arg_not_top_multiplier,
       m_inliner_cost_config.unused_arg_not_top_multiplier);
  bind("inline_hot_callsite_count_percentile",
       DEFAULT_COST_CONFIG.inline_hot_callsite_count_percentile,
       m_inliner_cost_config.inline_hot_callsite_count_percentile,
       "If in (0,100], a callsite whose block execution count is at or above "
       "this rank percentile (high = hot; 95 = hottest 5%) of profiled "
       "(positive-count) callsites gets its local inline cost scaled by "
       "inline_hot_callsite_count_discount. Any value <= 0 (the default, -1) "
       "disables (NFC).");
  bind("inline_hot_callsite_count_discount",
       DEFAULT_COST_CONFIG.inline_hot_callsite_count_discount,
       m_inliner_cost_config.inline_hot_callsite_count_discount,
       "Multiplier (< 1 favors inlining) applied to the local inline cost of a "
       "callsite selected as hot by inline_hot_callsite_count_percentile; only "
       "used when that lever is > 0. With a ramp configured this is the "
       "discount at inline_hot_callsite_count_percentile, not a flat value.");
  bind("inline_hot_callsite_count_top_percentile",
       DEFAULT_COST_CONFIG.inline_hot_callsite_count_top_percentile,
       m_inliner_cost_config.inline_hot_callsite_count_top_percentile,
       "Percentile at which inline_hot_callsite_count_top_discount is reached. "
       "Between it and inline_hot_callsite_count_percentile the discount ramps "
       "geometrically. Unset (-1) gives a flat step instead of a ramp.");
  bind("inline_hot_callsite_count_top_discount",
       DEFAULT_COST_CONFIG.inline_hot_callsite_count_top_discount,
       m_inliner_cost_config.inline_hot_callsite_count_top_discount,
       "Discount at inline_hot_callsite_count_top_percentile, i.e. the cap. "
       "Must be <= inline_hot_callsite_count_discount.");
  std::string hot_cold_inlining_behavior_str;
  bind("hot_cold_inlining_behavior", "none", hot_cold_inlining_behavior_str,
       "Uses source-block profile data to keep callees larger than 27 "
       "estimated code units from being inlined into favored callers "
       "unless the callee is favored too. `respect-not-cold` favors "
       "methods where any block ran or lacks source blocks; "
       "`respect-maybe-hot` looks only at the entry block and also "
       "favors unknown profile values; `none` disables this.");
  bind("partial_hot_hot", false, m_partial_hot_hot,
       "At hot call sites, copies only the hot opening paths of an "
       "eligible callee that can return early, with a call to the "
       "original method on the remaining paths. Needs source-block "
       "profile data; the copied code is capped by the global inliner's "
       "`max_partially_inlined_code_units`, and it applies only to the "
       "pass's first run and not in instrumentation builds.");
  after_configuration([this, hot_cold_inlining_behavior_str =
                                 std::move(hot_cold_inlining_behavior_str)]() {
    always_assert(!hot_cold_inlining_behavior_str.empty());
    m_hot_cold_inlining_behavior = inliner::parse_hot_cold_inlining_behavior(
        hot_cold_inlining_behavior_str);
  });
}

void MethodInlinePass::run_pass(DexStoresVector& stores,
                                ConfigFiles& conf,
                                PassManager& mgr) {
  inliner::run_inliner(stores, mgr, conf, m_inliner_cost_config,
                       m_hot_cold_inlining_behavior, m_partial_hot_hot);
  // For partial inlining, we only consider the first time the pass runs, to
  // avoid repeated partial inlining. (This shouldn't be necessary as the
  // partial inlining fallback invocation is marked as cold, but just in case
  // some other Redex optimization disturbs that hotness data.)
  if (m_partial_hot_hot) {
    m_partial_hot_hot = false;
  }
}

static MethodInlinePass s_pass;
