/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstdint>
#include <optional>
#include <vector>

#include <boost/functional/hash.hpp>

#include <sparta/PatriciaTreeSet.h>

#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "IRInstruction.h"
#include "Lazy.h"
#include "ReachingDefinitions.h"

class IRCode;

/*
 * This module renumbers registers so that they represent live ranges. Live
 * ranges are the union of use-def chains that share defs in common. See e.g.
 * Muchnick's Advanced Compiler Design & Implementation, Section 16.3.3 for
 * details.
 */

namespace live_range {

// Every IRInstruction has at most one def, so we can represent defs by
// instructions
using Def = IRInstruction*;

struct Use {
  IRInstruction* insn;
  src_index_t src_index;
  bool operator==(const Use&) const;
};

} // namespace live_range

namespace std {

template <>
struct hash<live_range::Use> {
  size_t operator()(const live_range::Use& use) const {
    size_t seed = boost::hash<IRInstruction*>()(use.insn);
    boost::hash_combine(seed, use.src_index);
    return seed;
  }
};

} // namespace std

namespace live_range {

using UseDefChains = UnorderedMap<Use, sparta::PatriciaTreeSet<Def>>;
using Uses = UnorderedSet<Use>;
using DefUseChains = UnorderedMap<Def, UnorderedSet<Use>>;

/*
 * Use-def and def-use chains whose definitions are the instructions that
 * write the register a use reads, register copies and move-results included.
 * An instruction that `filter` rejects is never reported as a definition.
 */
class Chains {
 public:
  explicit Chains(const cfg::ControlFlowGraph& cfg,
                  bool ignore_unreachable = false,
                  reaching_defs::Filter filter = nullptr);
  UseDefChains get_use_def_chains() const;
  DefUseChains get_def_use_chains() const;
  const reaching_defs::FixpointIterator& get_fp_iter() const {
    return m_fp_iter;
  }

 private:
  const cfg::ControlFlowGraph& m_cfg;
  reaching_defs::FixpointIterator m_fp_iter;
  bool m_ignore_unreachable;
};

/*
 * Use-def and def-use chains that look through register copies and
 * move-results: a register copy forwards the definitions of its source, and
 * for a move-result these chains report the instruction that produced the
 * result. So a definition may write a different register from the one the
 * use reads, or no register at all. To find the instructions that write the
 * register a use reads, use `Chains`. An instruction that `filter` rejects is
 * never reported as a definition.
 */
class MoveAwareChains {
 public:
  explicit MoveAwareChains(const cfg::ControlFlowGraph& cfg,
                           bool ignore_unreachable = false,
                           reaching_defs::Filter filter = nullptr);
  UseDefChains get_use_def_chains() const;
  DefUseChains get_def_use_chains() const;
  const reaching_defs::MoveAwareFixpointIterator& get_fp_iter() const {
    return m_fp_iter;
  }

  /*
   * Whether the value `def` defines reaches a use that another definition's
   * value reaches too, where the verifier merges their types; or, for
   * `element_depth` > 0, whether an element `aget-object` reads from it does,
   * at up to that many levels of array nesting. For a value of array type `t`,
   * pass `type::get_array_level(t) - 1`: the elements of an `I[][]` are arrays
   * that can merge too, those of an `I[]` are not. For a value a move-result
   * receives, `def` is its primary instruction, as these chains see it. A null
   * constant merges with any reference to that reference, so it does not
   * count, nor does a use in an unreachable block. This replays the analysis
   * once per level, visiting every reachable instruction, and processes further
   * only the uses that the values in question reach, so it builds no chains of
   * other values. Per use, it does membership tests in the number of the values
   * in question or of the use's definitions, whichever is smaller; it
   * classifies each distinct set of reaching definitions once. It adds the
   * tests and the definitions it classifies to `*steps` if given.
   */
  bool reaches_merge(Def def,
                     size_t element_depth = 0,
                     size_t* steps = nullptr) const;

 private:
  const cfg::ControlFlowGraph& m_cfg;
  reaching_defs::MoveAwareFixpointIterator m_fp_iter;
  bool m_ignore_unreachable;
};

/*
 * `MoveAwareChains`, each map built on first use.
 */
struct LazyMoveAwareChains {
  live_range::MoveAwareChains chains;
  Lazy<live_range::DefUseChains> def_use_chains;
  Lazy<live_range::UseDefChains> use_def_chains;
  explicit LazyMoveAwareChains(const cfg::ControlFlowGraph& cfg)
      : chains(cfg),
        def_use_chains([this] { return chains.get_def_use_chains(); }),
        use_def_chains([this] { return chains.get_use_def_chains(); }) {}
};

/*
 * The only definition that reaches source `src_index` of `insn`, or nullptr
 * when none or several can.
 */
Def get_single_def(const UseDefChains& use_defs,
                   const IRInstruction* insn,
                   src_index_t src_index);

/*
 * Up to two definitions in a set of reaching definitions that are not a null
 * constant, which merges with any reference to that reference. Each distinct
 * set is classified once; visiting each definition adds to `*steps` if given.
 */
class NonNullDefs {
 public:
  const std::vector<Def>& find(const sparta::PatriciaTreeSet<Def>& defs,
                               size_t* steps = nullptr);

 private:
  struct Hash {
    size_t operator()(const sparta::PatriciaTreeSet<Def>& set) const {
      return set.hash();
    }
  };
  struct Equal {
    bool operator()(const sparta::PatriciaTreeSet<Def>& a,
                    const sparta::PatriciaTreeSet<Def>& b) const {
      return a.equals(b);
    }
  };
  UnorderedMap<sparta::PatriciaTreeSet<Def>, std::vector<Def>, Hash, Equal>
      m_cache;
};

/*
 * width_aware means that the renumbering process will allocate 2 slots per
 * wide register. In general, callers should use the default (true) value.
 */
void renumber_registers(IRCode*, bool width_aware = true);

/*
 * The type that `use` requires of the register it reads, given the return type
 * of the method the instruction is in. Returns nullptr when the demand cannot
 * be determined.
 */
const DexType* get_type_demand(DexType* method_rtype, const Use& use);

/*
 * The types that the uses of the receiver of non-static `method` require, or
 * nullopt when one of them cannot be determined.
 */
std::optional<UnorderedSet<const DexType*>> get_receiver_type_demands(
    const DexMethod* method);

/*
 * The one type among `type_demands` that satisfies all of them, or nullptr when
 * there is none.
 */
const DexType* reduce_type_demands(
    const UnorderedSet<const DexType*>& type_demands);

} // namespace live_range
