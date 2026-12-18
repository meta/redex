/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "CFGMutation.h"
#include "ConstantEnvironment.h"
#include "ConstantPropagationAnalysis.h"
#include "ConstantPropagationState.h"
#include "ConstantPropagationWholeProgramState.h"
#include "DeterministicContainers.h"
#include "DexStore.h"
#include "IRCode.h"
#include "Liveness.h"
#include "NullPointerExceptionUtil.h"

class ScopedMetrics;

namespace constant_propagation {
// Verify that Intrinsics.areEqual delegates to first.equals(second).
// Must be called after dex loading, before any parallel walk.
// Returns std::nullopt on success, or an error message on failure.
std::optional<std::string> verify_areequal_semantics();

/*
 * Whether a rewrite may make the code of a method of `declaring_type` refer to
 * `type`, which that code may not refer to yet: the store rules of `xstores`
 * must allow the reference. Without `xstores`, no type may be added.
 *
 * With `x_dex_refs`, the snapshot of every dex's references taken after
 * InterDex packed the dexes up to their limits, the dex of `declaring_type`
 * must also refer to `type` already, so that no dex refers to more types than
 * before. The snapshot does not change while methods are rewritten, so the
 * answer does not depend on the order in which they are rewritten.
 */
bool can_add_type_ref(const XStoreRefs* xstores,
                      const XDexMethodRefs* x_dex_refs,
                      const DexType* declaring_type,
                      const DexType* type);

/*
 * Whether a value is known to be non-null.
 */
bool is_known_non_null(const ConstantValue& val);

struct TransformTestHelper;

/**
 * Optimize the given code by:
 *   - removing dead branches
 *   - converting instructions to `const` when the values are known
 *   - removing a field write whose value the field is known to hold already
 *   - replacing `Class.isInstance` and `Class.cast` calls when the analysis
 *     proves that the receiver `c` is `Foo.class` and `can_add_type_ref` lets
 *     the method refer to `Foo`. Then `c.isInstance(o)` becomes an
 *     `instance-of` test of `o` against `Foo`, and `c.cast(o)` becomes a
 *     `check-cast` of `o` to `Foo`. For a `Foo.class` literal,
 *     `ConstantClassObjectAnalyzer` records `Foo`, the class that the
 *     replacement names; `PrimitiveAnalyzer` records only that the literal is
 *     non-null, which is not enough for this rewrite.
 */
class Transform final {
 public:
  struct Config {
    bool replace_moves_with_consts{true};
    bool replace_move_result_with_consts{false};
    bool remove_dead_switch{true};
    bool add_param_const{true};
    bool to_int_lit8{true};
    bool to_int_lit16{false}; // Does not seem beneficial by default.
    const DexType* class_under_init{nullptr};
    // Set instead of `class_under_init` in a constructor analyzed with
    // ConstructorFieldAnalyzer, whose class is then the class under init. Its
    // field values describe `this`, so a store to another instance is not
    // redundant.
    const ConstructorFieldAnalyzerState* constructor_fields{nullptr};
    // These methods are known pure, we can replace their results with constant
    // value.
    const ConcurrentSet<DexMethod*>* getter_methods_for_immutable_fields{
        nullptr};
    const UnorderedSet<DexMethodRef*>* pure_methods{nullptr};
    // Set when the code is rewritten after InterDex; see `can_add_type_ref`.
    const XDexMethodRefs* x_dex_refs{nullptr};
    // Swap the arguments of a call to Kotlin's `Intrinsics.areEqual` when only
    // the second is known non-null and both have a symmetric `equals`, so the
    // call can become a call to `equals` on it. The other rewrites replay the
    // analysis over the swapped call, where facts about each parameter would
    // land on the other argument. So this needs an analysis that does not
    // narrow a call's argument registers by what the callee does with each
    // parameter, as interprocedural constant propagation does with
    // `enable_param_exit_value_summary`.
    bool swap_kotlin_areequal{true};
    // Forward branch targets after the other rewrites: an edge into a block
    // whose branch the analysis decides on that edge goes straight to the
    // decided successor, past the blocks in between.
    bool forward_targets{true};
    Config() {}
  };

  struct Stats {
    size_t branches_removed{0};
    size_t branches_forwarded{0};
    size_t materialized_consts{0};
    size_t added_param_const{0};
    size_t throws{0};
    size_t null_checks{0};
    size_t null_checks_method_calls{0};
    size_t unreachable_instructions_removed{0};
    size_t redundant_puts_removed{0};
    size_t class_isinstance_replaced{0};
    size_t class_cast_replaced{0};
    size_t kotlin_areequal_swapped{0};
    size_t kotlin_areequal_replaced{0};
    // Conditional branches in reachable code for which the analysis finds
    // neither successor feasible.
    size_t branches_with_both_successors_infeasible{0};
    size_t attribute_getter_calls_removed{0};

    Stats& operator+=(const Stats& that) {
      branches_removed += that.branches_removed;
      branches_forwarded += that.branches_forwarded;
      materialized_consts += that.materialized_consts;
      added_param_const += that.added_param_const;
      throws += that.throws;
      null_checks += that.null_checks;
      null_checks_method_calls += that.null_checks_method_calls;
      unreachable_instructions_removed += that.unreachable_instructions_removed;
      redundant_puts_removed += that.redundant_puts_removed;
      class_cast_replaced += that.class_cast_replaced;
      kotlin_areequal_swapped += that.kotlin_areequal_swapped;
      kotlin_areequal_replaced += that.kotlin_areequal_replaced;
      branches_with_both_successors_infeasible +=
          that.branches_with_both_successors_infeasible;
      attribute_getter_calls_removed += that.attribute_getter_calls_removed;
      return *this;
    }

    void log_metrics(ScopedMetrics& sm, bool with_scope = true) const;
  };

  explicit Transform(Config config, const NullCheckMethods& state)
      : m_config(config), m_null_check_methods(state) {
    always_assert_log(config.class_under_init == nullptr ||
                          config.constructor_fields == nullptr,
                      "The constructor fields name the class under init");
  }

  /*
   * Rewrite `cfg`, the code of a method of `declaring_type` with prototype
   * `proto`, with what `fp_iter`, a fixpoint over `cfg`, knows, in this order:
   *   - swap the arguments of `Intrinsics.areEqual` calls, if
   *     `Config::swap_kotlin_areequal`;
   *   - the rewrites listed above the class, which also remove the edges
   *     the analysis finds infeasible;
   *   - forward branch targets, if `Config::forward_targets`.
   *
   * Without `preserve_count_integrity`, and unless `disable_violation_fixes`
   * is set, removing the infeasible edges bounds the source blocks of each
   * block that loses inflow by what its remaining predecessors hand to it
   * (`source_blocks::scale_source_blocks`): a block whose predecessor no
   * longer reaches it or can no longer run, and a successor of a block the
   * bound lowers.
   *
   * Branch forwarding does not run in instrumentation mode, which needs the
   * source blocks of the blocks it skips tracked exactly. It also does not
   * run in a method
   * with a catch block that may return a value of a class that is not part
   * of the app, or of one of another store than `declaring_type`'s
   * (`xstores`; without it, no class is of another store): such a return
   * near a try region triggers an Android verifier bug.
   *
   * `declaring_type` and `proto` may be null only for code that belongs to
   * no method, with `Config::swap_kotlin_areequal` off.
   *
   * May run cfg.calculate_exit_block as a side-effect.
   */
  void apply(const intraprocedural::FixpointIterator& fp_iter,
             const WholeProgramState& wps,
             cfg::ControlFlowGraph& cfg,
             const XStoreRefs* xstores,
             bool is_static,
             DexType* declaring_type,
             DexProto* proto);

  const Stats& get_stats() const { return m_stats; }

  struct Context;

 private:
  /*
   * The methods in this class queue up their transformations. After they are
   * all done, the apply_changes() method does the actual modifications.
   */
  void apply_changes(cfg::ControlFlowGraph&);

  // Unit tests run branch forwarding alone.
  friend struct TransformTestHelper;

  // The rewrites listed above the class; the second step of `apply`.
  void apply_constants_and_prune_unreachable(
      const intraprocedural::FixpointIterator&,
      const WholeProgramState&,
      cfg::ControlFlowGraph&,
      const XStoreRefs*,
      const DexType*);

  // Branch forwarding; the last step of `apply`. Runs
  // cfg.calculate_exit_block as a side-effect.
  void apply_forward_targets(const intraprocedural::FixpointIterator&,
                             cfg::ControlFlowGraph&,
                             bool is_static,
                             DexType* declaring_type,
                             DexProto*,
                             const XStoreRefs*);

  void simplify_instruction(const ConstantEnvironment&,
                            const WholeProgramState& wps,
                            const cfg::InstructionIterator& cfg_it,
                            const XStoreRefs*,
                            const DexType*,
                            Context&);

  bool replace_with_const(const ConstantEnvironment&,
                          const cfg::InstructionIterator& cfg_it,
                          const XStoreRefs*,
                          const DexType*);
  bool replace_primary_with_const(
      const ConstantValue& value,
      const cfg::InstructionIterator& move_result_it,
      const XStoreRefs*,
      const DexType*);
  void generate_const_param(const ConstantEnvironment&,
                            const cfg::InstructionIterator& cfg_it,
                            const XStoreRefs*,
                            const DexType*);

  bool eliminate_redundant_put(const ConstantEnvironment&,
                               const WholeProgramState& wps,
                               const cfg::InstructionIterator& cfg_it);
  bool eliminate_redundant_null_check(const ConstantEnvironment&,
                                      const WholeProgramState& wps,
                                      const cfg::InstructionIterator& cfg_it);
  // Whether `insn` calls Intrinsics.areEqual on a known non-null first
  // argument, which replace_kotlin_areequal turns into a call to equals.
  bool can_replace_kotlin_areequal(const ConstantEnvironment&,
                                   const IRInstruction* insn) const;
  void replace_kotlin_areequal(IRInstruction* insn);
  bool replace_with_throw(const ConstantEnvironment&,
                          const cfg::InstructionIterator& cfg_it,
                          npe::NullPointerExceptionCreator* npe_creator);
  void swap_kotlin_areequal(const intraprocedural::FixpointIterator&,
                            cfg::ControlFlowGraph&,
                            bool is_static,
                            const DexType* declaring_type,
                            DexProto* proto);

  void remove_dead_switch(const intraprocedural::FixpointIterator& intra_cp,
                          const ConstantEnvironment&,
                          cfg::ControlFlowGraph&,
                          cfg::Block*);

  void eliminate_dead_branch(const intraprocedural::FixpointIterator&,
                             const ConstantEnvironment&,
                             cfg::ControlFlowGraph&,
                             cfg::Block*);

  void forward_targets(
      const intraprocedural::FixpointIterator&,
      const ConstantEnvironment&,
      cfg::ControlFlowGraph&,
      cfg::Block*,
      std::unique_ptr<LivenessFixpointIterator>& liveness_fixpoint_iter);

  // Check whether the code can return a value of a unavailable/external type,
  // or a type defined in a store different from the one where the method is
  // defined in.
  bool has_problematic_return(cfg::ControlFlowGraph&,
                              bool is_static,
                              DexType* declaring_type,
                              DexProto* proto,
                              const XStoreRefs*);

  void remove_attribute_getter_call(const ConstantEnvironment& env,
                                    const cfg::InstructionIterator& cfg_it,
                                    const XStoreRefs* xstores,
                                    const DexType* declaring_type);
  bool assumenosideeffects(DexMethodRef* ref, DexMethod* meth) const;

  const Config m_config;
  std::unique_ptr<cfg::CFGMutation> m_mutation;
  std::vector<IRInstruction*> m_added_param_values;
  UnorderedSet<IRInstruction*> m_redundant_move_results;
  std::vector<cfg::Edge*> m_edge_deletes;
  std::vector<std::tuple<cfg::Block*, cfg::Block*, cfg::EdgeType>> m_edge_adds;
  Stats m_stats;

  const NullCheckMethods& m_null_check_methods;
};

/*
 * Generates an appropriate const-* instruction for a given ConstantValue.
 */
class value_to_instruction_visitor final
    : public boost::static_visitor<std::vector<IRInstruction*>> {
 public:
  // `xstores`, `x_dex_refs` and `declaring_type` decide whether a constant
  // may name a type, as `can_add_type_ref` says.
  explicit value_to_instruction_visitor(const IRInstruction* original,
                                        const XStoreRefs* xstores,
                                        const XDexMethodRefs* x_dex_refs,
                                        const DexType* declaring_type)
      : m_original(original),
        m_xstores(xstores),
        m_x_dex_refs(x_dex_refs),
        m_declaring_type(declaring_type) {}

  std::vector<IRInstruction*> operator()(
      const SignedConstantDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return {};
    }
    IRInstruction* insn = new IRInstruction(
        m_original->dest_is_wide() ? OPCODE_CONST_WIDE : OPCODE_CONST);
    insn->set_literal(*cst);
    insn->set_dest(m_original->dest());
    return {insn};
  }

  // Relies on L19: adds a const-string for a known string.
  std::vector<IRInstruction*> operator()(const StringDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return {};
    }
    IRInstruction* insn = new IRInstruction(OPCODE_CONST_STRING);
    insn->set_string(*cst);
    return {insn, (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                      ->set_dest(m_original->dest())};
  }

  std::vector<IRInstruction*> operator()(
      const ConstantClassObjectDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return {};
    }
    auto* type = (*cst)->to_mutable();
    if (!can_add_type_ref(m_xstores, m_x_dex_refs, m_declaring_type, type)) {
      return {};
    }
    IRInstruction* insn = new IRInstruction(OPCODE_CONST_CLASS);
    insn->set_type(type);
    return {insn, (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))
                      ->set_dest(m_original->dest())};
  }

  std::vector<IRInstruction*> operator()(
      const ConstantResourceIdDomain& dom) const {
    auto cst = dom.get_constant();
    if (!cst) {
      return {};
    }
    IRInstruction* insn = new IRInstruction(IOPCODE_R_CONST);
    insn->set_literal(cst->id);
    insn->set_dest(m_original->dest());
    return {insn};
  }

  template <typename Domain>
  std::vector<IRInstruction*> operator()(const Domain& /*dom*/) const {
    return {};
  }

 private:
  const IRInstruction* m_original;
  const XStoreRefs* m_xstores;
  const XDexMethodRefs* m_x_dex_refs;
  const DexType* m_declaring_type;
};

} // namespace constant_propagation
