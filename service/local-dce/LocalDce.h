/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DeterministicContainers.h"
#include "IRCode.h"
#include "InitClassPruner.h"
#include "InitClassesWithSideEffects.h"
#include "MethodOverrideGraph.h"

#include <boost/dynamic_bitset.hpp>

class DexMethod;
class DexMethodRef;

namespace cfg {
class Block;
class ControlFlowGraph;
class Edge;
} // namespace cfg

class LocalDce {
 public:
  struct Stats {
    size_t npe_instruction_count{0};
    size_t init_class_instructions_added{0};
    size_t dead_instruction_count{0};
    size_t unreachable_instruction_count{0};
    size_t aliased_new_instances{0};
    size_t normalized_new_instances{0};
    init_classes::Stats init_classes;

    Stats& operator+=(const Stats& that) {
      npe_instruction_count += that.npe_instruction_count;
      init_class_instructions_added += that.init_class_instructions_added;
      dead_instruction_count += that.dead_instruction_count;
      unreachable_instruction_count += that.unreachable_instruction_count;
      aliased_new_instances += that.aliased_new_instances;
      normalized_new_instances += that.normalized_new_instances;
      init_classes += that.init_classes;
      return *this;
    }
  };

  /*
   * Eliminate dead code using a standard backward dataflow analysis for
   * liveness.  The algorithm is as follows:
   *
   * - Maintain a bitvector for each block representing the liveness for each
   *   register.  Function call results are represented by bit #num_regs.
   *
   * - Walk the blocks in postorder. Compute each block's output state by
   *   OR-ing the liveness of its successors
   *
   * - Walk each block's instructions in reverse to determine its input state.
   *   An instruction's input registers are live if (a) it has side effects, or
   *   (b) its output registers are live.
   *
   * - If the liveness of any block changes during a pass, repeat it.  Since
   *   anything live in one pass is guaranteed to be live in the next, this is
   *   guaranteed to reach a fixed point and terminate.  Visiting blocks in
   *   postorder guarantees a minimum number of passes.
   *
   * - Catch blocks are handled slightly differently; since any instruction
   *   inside a `try` region can jump to a catch block, we assume that any
   *   registers that are live-in to a catch block must be kept live throughout
   *   the `try` region.  (This is actually conservative, since only
   *   potentially-excepting instructions can jump to a catch.)
   */

  explicit LocalDce(
      const init_classes::InitClassesWithSideEffects*
          init_classes_with_side_effects,
      const UnorderedSet<DexMethodRef*>& pure_methods,
      const method_override_graph::Graph* method_override_graph = nullptr,
      bool may_allocate_registers = false,
      bool ignore_pure_method_init_classes = false,
      bool may_remove_nops = true)
      : m_init_classes_with_side_effects(init_classes_with_side_effects),
        m_pure_methods(pure_methods),
        m_method_override_graph(method_override_graph),
        m_may_allocate_registers(may_allocate_registers),
        m_ignore_pure_method_init_classes(ignore_pure_method_init_classes),
        m_may_remove_nops(may_remove_nops) {}

  const Stats& get_stats() const { return m_stats; }

  void dce(IRCode*, bool normalize_new_instances = true);
  void dce(cfg::ControlFlowGraph&, bool normalize_new_instances = true);
  // As above; when init-class instructions remain and this `LocalDce` has an
  // `InitClassesWithSideEffects`, it then prunes them with
  // `init_classes::InitClassPruner`. The code is that of a method declared by
  // `declaring_type` (a static method if `is_static`). No pruning when
  // `declaring_type` is null.
  void dce(IRCode*,
           bool normalize_new_instances,
           bool is_static,
           DexType* declaring_type);
  void dce(cfg::ControlFlowGraph&,
           bool normalize_new_instances,
           bool is_static,
           DexType* declaring_type);
  std::vector<std::pair<cfg::Block*, IRList::iterator>> get_dead_instructions(
      const cfg::ControlFlowGraph& cfg,
      const std::vector<cfg::Block*>& blocks,
      bool* any_init_class_insns);

 private:
  const init_classes::InitClassesWithSideEffects*
      m_init_classes_with_side_effects;
  const UnorderedSet<DexMethodRef*>& m_pure_methods;
  const method_override_graph::Graph* m_method_override_graph;
  const bool m_may_allocate_registers;
  const bool m_ignore_pure_method_init_classes;
  const bool m_may_remove_nops;
  Stats m_stats;

  // Beyond side effects and live results: an instruction whose result is
  // unused is dead even if it may throw (an `iget` on null, a failing
  // `check-cast`), as L05 allows. An `sget` of a field marked
  // `rstate.init_class()` is always required. Without
  // InitClassesWithSideEffects, `new-instance` and `sget` are always
  // required too, and so is `invoke-static` unless
  // `ignore_pure_method_init_classes` is set and its method reference is in
  // `pure_methods`; with it, `dce()` replaces a dead `sget`, `new-instance`
  // or `invoke-static` by an `init-class` when `create_init_class_insn`
  // makes one, and removes it otherwise. Removing a dead allocation relies on
  // L14; removing an unused `const-string` relies on L19.
  bool is_required(const cfg::ControlFlowGraph& cfg,
                   cfg::Block* b,
                   IRInstruction* inst,
                   const boost::dynamic_bitset<>& bliveness);
  bool assumenosideeffects(DexMethodRef* ref, DexMethod* meth);
  // Relies on L14: moving a new-instance to its constructor
  // call can delay its allocation failure.
  void normalize_new_instances(cfg::ControlFlowGraph& cfg);
  void prune_init_classes(cfg::ControlFlowGraph& cfg,
                          bool is_static,
                          DexType* declaring_type);
};
