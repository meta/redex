/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ZeroLiveRanges.h"

#include <algorithm>
#include <optional>
#include <vector>

#include "CFGMutation.h"
#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "IRInstruction.h"
#include "LiveRange.h"
#include "RegisterType.h"
#include "Timer.h"

/*
 * The register allocator gives every live range one RegisterType, which picks
 * the instruction it uses to copy the range's value: `move` for NORMAL (an int
 * or a float), `move-object` for OBJECT; see interference::Node::type(). Every
 * DEX verifier types a register loaded by `const 0` as zero, which int and
 * reference uses both accept, so one `const 0` may be read both ways:
 *
 *   const v0, 0
 *   invoke-static {v0, v0}, LFoo;.take:(ILjava/lang/Object;)V
 *
 * Such a live range has no single type. split_zero_live_ranges() splits it
 * into a NORMAL part, which keeps the register, and an OBJECT part, which gets
 * a fresh one:
 *
 *   const v0, 0
 *   const v1, 0
 *   invoke-static {v0, v1}, LFoo;.take:(ILjava/lang/Object;)V
 *
 * - A use reads the part of the kind its instruction reads. `if-eqz`,
 *   `if-nez`, `if-eq` and `if-ne` read either kind: such a use reads the kind
 *   of the definitions other than `const 0` that reach it, else NORMAL.
 * - A definition other than `const 0` writes the part of its kind. A live
 *   range holds every definition connected to the `const 0` through shared
 *   uses, such as a 5 that reaches an int use the zero reaches too, so the
 *   range can hold an int at one point and a reference at another, and typing
 *   it as a zero would not be enough.
 * - A `const 0` writes the part of each kind of use it reaches; one that
 *   reaches both gets a second `const 0` for the fresh register.
 *
 * Every use then reads a register that each definition reaching it writes,
 * provided each definition other than `const 0` that reaches a use writes the
 * use's kind. A range where one does not keeps its shape, and
 * interference::GraphBuilder still rejects it.
 *
 * The allocator types a move's destination by its opcode (`move`: NORMAL,
 * `move-object`: OBJECT), so a copy of a zero is a definition of one kind,
 * which a read of the other kind defeats. turn_zero_copies_into_constants()
 * runs first: a `move` or `move-object` whose source only `const 0`s define,
 * looking through moves, and whose destination's live range has no single
 * type, becomes a `const 0`,
 * which split_zero_live_ranges() then handles like any other. A copy or
 * `const 0` of a zero left without a read is deleted.
 */

namespace regalloc {

namespace {

AccumulatingTimer s_split_timer("split_zero_live_ranges");
AccumulatingTimer s_copies_timer("turn_zero_copies_into_constants");

using live_range::Def;
using live_range::Use;

bool is_zero_const(const IRInstruction* insn) {
  return insn->opcode() == OPCODE_CONST && insn->get_literal() == 0;
}

bool is_narrow_move(const IRInstruction* insn) {
  return insn->opcode() == OPCODE_MOVE || insn->opcode() == OPCODE_MOVE_OBJECT;
}

// Whether the instruction accepts an int and a reference in each source:
// src_reg_type() returns UNKNOWN for these, but also for the ordered
// comparisons and `switch`, which read only ints.
bool reads_either_kind(const IRInstruction* insn) {
  const auto op = insn->opcode();
  return opcode::is_if_eqz(op) || opcode::is_if_nez(op) ||
         opcode::is_if_eq(op) || opcode::is_if_ne(op);
}

// The registers whose live range has no single RegisterType, ascending: the
// meet of the types their definitions write and their uses read, as
// interference::GraphBuilder computes it, is CONFLICT. Requires renumbered
// registers below `cfg.get_registers_size()`.
std::vector<reg_t> find_conflicting_live_ranges(
    const cfg::ControlFlowGraph& cfg) {
  std::vector<RegisterTypeDomain> types(
      cfg.get_registers_size(), RegisterTypeDomain(RegisterType::UNKNOWN));
  for (const auto& mie : cfg::ConstInstructionIterable(cfg)) {
    auto* insn = mie.insn;
    if (insn->has_dest()) {
      types.at(insn->dest()).meet_with(RegisterTypeDomain(dest_reg_type(insn)));
    }
    for (src_index_t i = 0; i < insn->srcs_size(); ++i) {
      types.at(insn->src(i))
          .meet_with(RegisterTypeDomain(src_reg_type(insn, i)));
    }
  }
  std::vector<reg_t> conflicting;
  for (reg_t reg = 0; reg < types.size(); ++reg) {
    if (types[reg].is_bottom()) {
      conflicting.push_back(reg);
    }
  }
  return conflicting;
}

// The definitions and uses of one live range, in the order of the code.
struct DefsAndUses {
  std::vector<cfg::InstructionIterator> defs;
  std::vector<Use> uses;
};

UnorderedMap<reg_t, DefsAndUses> collect_defs_and_uses(
    cfg::ControlFlowGraph& cfg, const std::vector<reg_t>& regs) {
  UnorderedMap<reg_t, DefsAndUses> ranges;
  for (auto reg : regs) {
    ranges.emplace(reg, DefsAndUses());
  }
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    auto* insn = it->insn;
    if (insn->has_dest()) {
      auto range_it = ranges.find(insn->dest());
      if (range_it != ranges.end()) {
        range_it->second.defs.push_back(it);
      }
    }
    for (src_index_t i = 0; i < insn->srcs_size(); ++i) {
      auto range_it = ranges.find(insn->src(i));
      if (range_it != ranges.end()) {
        range_it->second.uses.push_back(Use{insn, i});
      }
    }
  }
  return ranges;
}

// NORMAL or OBJECT: the kinds a split separates.
bool is_kind(RegisterType type) {
  return type == RegisterType::NORMAL || type == RegisterType::OBJECT;
}

// The kind of register each use of a live range reads.
using UseKinds = UnorderedMap<Use, RegisterType>;

class Planner {
 public:
  explicit Planner(const live_range::UseDefChains& use_defs)
      : m_use_defs(use_defs) {}

  // The kind each use of `range` reads; nullopt when the range has a
  // definition or use of another type, or a definition other than `const 0`
  // that reaches a use of the other kind. A live range with no single
  // RegisterType that passes these checks reads both kinds.
  std::optional<UseKinds> plan_use_kinds(const DefsAndUses& range) const {
    for (const auto& it : range.defs) {
      if (!is_zero_const(it->insn) && !is_kind(dest_reg_type(it->insn))) {
        return std::nullopt;
      }
    }
    UseKinds use_kinds;
    for (const auto& use : range.uses) {
      auto kind = infer_use_kind(use);
      if (!kind) {
        return std::nullopt;
      }
      const auto& defs = m_use_defs.at(use);
      if (!std::all_of(defs.begin(), defs.end(), [&](const Def def) {
            return is_zero_const(def) || dest_reg_type(def) == *kind;
          })) {
        return std::nullopt;
      }
      use_kinds.emplace(use, *kind);
    }
    return use_kinds;
  }

 private:
  // The kind of the definitions other than `const 0` that reach `use`:
  // OBJECT if any writes a reference, else NORMAL if any reaches it.
  std::optional<RegisterType> infer_written_kind(const Use& use) const {
    std::optional<RegisterType> kind;
    for (auto* def : m_use_defs.at(use)) {
      if (is_zero_const(def)) {
        continue;
      }
      if (dest_reg_type(def) == RegisterType::OBJECT) {
        return RegisterType::OBJECT;
      }
      kind = RegisterType::NORMAL;
    }
    return kind;
  }

  std::optional<RegisterType> infer_use_kind(const Use& use) const {
    auto type = src_reg_type(use.insn, use.src_index);
    if (is_kind(type)) {
      return type;
    }
    if (type != RegisterType::UNKNOWN) {
      return std::nullopt;
    }
    if (!reads_either_kind(use.insn)) {
      return RegisterType::NORMAL;
    }
    return infer_written_kind(use).value_or(RegisterType::NORMAL);
  }

  const live_range::UseDefChains& m_use_defs;
};

// Splits `range` by `use_kinds`: OBJECT definitions and uses move to
// `ref_reg`, and each `const 0` writes the register of each kind of use it
// reaches.
void apply_split(const DefsAndUses& range,
                 const UseKinds& use_kinds,
                 const live_range::DefUseChains& def_uses,
                 reg_t ref_reg,
                 cfg::CFGMutation* mutation) {
  for (const auto& [use, kind] : UnorderedIterable(use_kinds)) {
    if (kind == RegisterType::OBJECT) {
      use.insn->set_src(use.src_index, ref_reg);
    }
  }
  for (const auto& it : range.defs) {
    auto* insn = it->insn;
    if (!is_zero_const(insn)) {
      if (dest_reg_type(insn) == RegisterType::OBJECT) {
        insn->set_dest(ref_reg);
      }
      continue;
    }
    auto reaches = [&](RegisterType kind) {
      auto du_it = def_uses.find(insn);
      return du_it != def_uses.end() &&
             unordered_any_of(du_it->second, [&](const Use& use) {
               auto use_it = use_kinds.find(use);
               return use_it != use_kinds.end() && use_it->second == kind;
             });
    };
    if (!reaches(RegisterType::OBJECT)) {
      continue;
    }
    if (reaches(RegisterType::NORMAL)) {
      mutation->insert_after(it,
                             {(new IRInstruction(OPCODE_CONST))
                                  ->set_dest(ref_reg)
                                  ->set_literal(0)});
    } else {
      insn->set_dest(ref_reg);
    }
  }
}

} // namespace

size_t turn_zero_copies_into_constants(cfg::ControlFlowGraph& cfg) {
  auto timer_scope = s_copies_timer.scope();
  auto conflicting = find_conflicting_live_ranges(cfg);
  if (conflicting.empty()) {
    return 0;
  }
  UnorderedSet<reg_t> conflicting_regs;
  insert_unordered_iterable(conflicting_regs, conflicting);

  std::vector<cfg::InstructionIterator> candidates;
  auto ii = cfg::InstructionIterable(cfg);
  for (auto it = ii.begin(); it != ii.end(); ++it) {
    if (is_zero_const(it->insn) || is_narrow_move(it->insn)) {
      candidates.push_back(it);
    }
  }
  // The zeros: `const 0`s, and moves whose source only `const 0`s define,
  // looking through moves, around loops too.
  auto origins = live_range::MoveAwareChains(cfg).get_use_def_chains();
  UnorderedSet<const IRInstruction*> zeros;
  for (const auto& it : candidates) {
    auto* insn = it->insn;
    if (is_zero_const(insn)) {
      zeros.insert(insn);
      continue;
    }
    const auto& defs = origins.at(Use{insn, 0});
    if (std::all_of(defs.begin(), defs.end(), is_zero_const)) {
      zeros.insert(insn);
    }
  }

  // The moves of a zero into a conflicting live range become `const 0`, which
  // reads nothing; a zero, or a copy of one, whose every read is such a move
  // or goes away, goes away too.
  UnorderedSet<const IRInstruction*> turned;
  for (const auto& it : candidates) {
    auto* insn = it->insn;
    if (is_narrow_move(insn) && zeros.contains(insn) &&
        conflicting_regs.contains(insn->dest())) {
      turned.insert(insn);
    }
  }
  if (turned.empty()) {
    return 0;
  }
  // A second analysis: the cleanup needs each move's own reads, which
  // MoveAwareChains does not record, as it does not treat a move as a
  // definition. It runs only once some move is turned.
  auto def_uses = live_range::Chains(cfg).get_def_use_chains();
  UnorderedSet<const IRInstruction*> removed;
  auto is_dropped = [&](const Use& use) {
    return turned.contains(use.insn) || removed.contains(use.insn);
  };
  for (bool changed = true; changed;) {
    changed = false;
    for (const auto& it : candidates) {
      auto* insn = it->insn;
      if (!zeros.contains(insn) || removed.contains(insn)) {
        continue;
      }
      auto du_it = def_uses.find(insn);
      if (du_it != def_uses.end() && !du_it->second.empty() &&
          unordered_all_of(du_it->second, is_dropped)) {
        removed.insert(insn);
        changed = true;
      }
    }
  }

  cfg::CFGMutation mutation(cfg);
  size_t turned_count{0};
  for (const auto& it : candidates) {
    auto* insn = it->insn;
    if (removed.contains(insn)) {
      mutation.remove(it);
    } else if (turned.contains(insn)) {
      mutation.replace(it,
                       {(new IRInstruction(OPCODE_CONST))
                            ->set_dest(insn->dest())
                            ->set_literal(0)});
      ++turned_count;
    }
  }
  mutation.flush();
  return turned_count;
}

size_t split_zero_live_ranges(cfg::ControlFlowGraph& cfg) {
  auto timer_scope = s_split_timer.scope();
  auto conflicting = find_conflicting_live_ranges(cfg);
  if (conflicting.empty()) {
    return 0;
  }
  auto ranges = collect_defs_and_uses(cfg, conflicting);
  live_range::Chains chains(cfg);
  auto use_defs = chains.get_use_def_chains();
  auto def_uses = chains.get_def_use_chains();
  Planner planner(use_defs);

  cfg::CFGMutation mutation(cfg);
  size_t split_count{0};
  for (auto reg : conflicting) {
    const auto& range = ranges.at(reg);
    auto use_kinds = planner.plan_use_kinds(range);
    if (!use_kinds) {
      continue;
    }
    apply_split(range, *use_kinds, def_uses, cfg.allocate_temp(), &mutation);
    ++split_count;
  }
  mutation.flush();
  return split_count;
}

} // namespace regalloc
