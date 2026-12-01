/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "LiveRange.h"

#include <algorithm>

#include <boost/pending/disjoint_sets.hpp>
#include <boost/property_map/property_map.hpp>

#include "ControlFlow.h"
#include "Debug.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "IRCode.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "Timer.h"
#include "TypeUtil.h"

namespace {

AccumulatingTimer s_timer("live_range");

using namespace live_range;

/*
 * Type aliases for disjoint_sets
 */
using Rank = UnorderedMap<Def, size_t>;
using Parent = UnorderedMap<Def, Def>;
using RankPMap = boost::associative_property_map<Rank>;
using ParentPMap = boost::associative_property_map<Parent>;
using DefSets = boost::disjoint_sets<RankPMap, ParentPMap>;

/*
 * Allocates a unique symbolic register for every disjoint set of defs.
 */
class SymRegMapper {
 public:
  explicit SymRegMapper(bool width_aware) : m_width_aware(width_aware) {}

  reg_t make(Def def) {
    if (m_def_to_reg.find(def) == m_def_to_reg.end()) {
      if (m_width_aware) {
        m_def_to_reg[def] = m_next_symreg;
        m_next_symreg += def->dest_is_wide() ? 2 : 1;
      } else {
        m_def_to_reg[def] = m_next_symreg++;
      }
    }
    return m_def_to_reg.at(def);
  }

  reg_t at(Def def) { return m_def_to_reg.at(def); }

  reg_t regs_size() const { return m_next_symreg; }

 private:
  bool m_width_aware;
  reg_t m_next_symreg{0};
  UnorderedMap<Def, reg_t> m_def_to_reg;
};

/*
 * Put all defs with a use in common into the same set.
 */
void unify_defs(const UseDefChains& chains, DefSets* def_sets) {
  for (const auto& chain : UnorderedIterable(chains)) {
    const auto& defs = chain.second;
    auto it = defs.begin();
    Def first = *it;
    auto end = defs.end();
    for (++it; it != end; ++it) {
      def_sets->union_set(first, *it);
    }
  }
}

template <typename Iter, typename Fn>
void replay_analysis_with_callback(const cfg::ControlFlowGraph& cfg,
                                   const Iter& iter,
                                   bool ignore_unreachable,
                                   Fn f) {
  auto timer_scope = s_timer.scope();

  for (cfg::Block* block : cfg.blocks()) {
    auto defs_in = iter.get_entry_state_at(block);
    if (ignore_unreachable && defs_in.is_bottom()) {
      continue;
    }
    for (const auto& mie : InstructionIterable(block)) {
      auto* insn = mie.insn;
      for (src_index_t i = 0; i < insn->srcs_size(); ++i) {
        Use use{insn, i};
        auto src = insn->src(i);
        const auto& defs = defs_in.get(src);
        if (defs.is_top() || defs.empty()) {
          if (iter.has_filter()) {
            continue;
          }
          not_reached_log("Found use without def when processing [0x%p]%s",
                          &mie, SHOW(insn));
        }
        always_assert_log(!defs.is_bottom(),
                          "Found unreachable use when processing [0x%p]%s",
                          &mie, SHOW(insn));
        f(use, defs);
      }
      iter.analyze_instruction(insn, &defs_in);
    }
  }
}

template <typename Iter>
UseDefChains get_use_def_chains_impl(const cfg::ControlFlowGraph& cfg,
                                     const Iter& iter,
                                     bool ignore_unreachable) {
  UseDefChains chains;
  replay_analysis_with_callback(
      cfg, iter, ignore_unreachable,
      [&chains](const Use& use, const reaching_defs::Domain& defs) {
        chains[use] = defs.elements();
      });
  return chains;
}

template <typename Iter>
DefUseChains get_def_use_chains_impl(const cfg::ControlFlowGraph& cfg,
                                     const Iter& iter,
                                     bool ignore_unreachable) {
  DefUseChains chains;
  replay_analysis_with_callback(
      cfg, iter, ignore_unreachable,
      [&chains](const Use& use, const reaching_defs::Domain& defs) {
        for (auto* def : defs.elements()) {
          chains[def].emplace(use);
        }
      });
  return chains;
}

} // namespace

namespace live_range {

bool Use::operator==(const Use& that) const {
  return insn == that.insn && src_index == that.src_index;
}

Chains::Chains(const cfg::ControlFlowGraph& cfg,
               bool ignore_unreachable,
               reaching_defs::Filter filter)
    : m_cfg(cfg),
      m_fp_iter(cfg, std::move(filter)),
      m_ignore_unreachable(ignore_unreachable) {
  auto timer_scope = s_timer.scope();
  m_fp_iter.run(reaching_defs::Environment());
}

UseDefChains Chains::get_use_def_chains() const {
  return get_use_def_chains_impl(m_cfg, m_fp_iter, m_ignore_unreachable);
}

DefUseChains Chains::get_def_use_chains() const {
  return get_def_use_chains_impl(m_cfg, m_fp_iter, m_ignore_unreachable);
}

MoveAwareChains::MoveAwareChains(const cfg::ControlFlowGraph& cfg,
                                 bool ignore_unreachable,
                                 reaching_defs::Filter filter)
    : m_cfg(cfg),
      m_fp_iter(cfg, std::move(filter)),
      m_ignore_unreachable(ignore_unreachable) {
  auto timer_scope = s_timer.scope();
  m_fp_iter.run(reaching_defs::Environment());
}

UseDefChains MoveAwareChains::get_use_def_chains() const {
  return get_use_def_chains_impl(m_cfg, m_fp_iter, m_ignore_unreachable);
}

DefUseChains MoveAwareChains::get_def_use_chains() const {
  return get_def_use_chains_impl(m_cfg, m_fp_iter, m_ignore_unreachable);
}

void renumber_registers(IRCode* code, bool width_aware) {
  cfg::ScopedCFG cfg(code);

  auto ud_chains = Chains(*cfg).get_use_def_chains();

  Rank rank;
  Parent parent;
  DefSets def_sets((RankPMap(rank)), (ParentPMap(parent)));
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (mie.insn->has_dest()) {
      def_sets.make_set(mie.insn);
    }
  }
  unify_defs(ud_chains, &def_sets);
  SymRegMapper sym_reg_mapper(width_aware);
  for (auto& mie : cfg::InstructionIterable(*cfg)) {
    auto* insn = mie.insn;
    if (insn->has_dest()) {
      auto sym_reg = sym_reg_mapper.make(def_sets.find_set(insn));
      insn->set_dest(sym_reg);
    }
  }
  for (auto& mie : cfg::InstructionIterable(*cfg)) {
    auto* insn = mie.insn;
    for (src_index_t i = 0; i < insn->srcs_size(); ++i) {
      auto defs = ud_chains.find(Use{insn, i});
      always_assert_log(defs != ud_chains.end(),
                        "No defs found for use %s src %u", SHOW(insn), i);
      insn->set_src(
          i, sym_reg_mapper.at(def_sets.find_set(*(defs->second).begin())));
    }
  }
  cfg->set_registers_size(sym_reg_mapper.regs_size());
}

Def get_single_def(const UseDefChains& use_defs,
                   const IRInstruction* insn,
                   src_index_t src_index) {
  auto it = use_defs.find(Use{const_cast<IRInstruction*>(insn), src_index});
  if (it == use_defs.end() || it->second.size() != 1) {
    return nullptr;
  }
  return *it->second.begin();
}

namespace {

/*
 * The one of `defs` that is among `use_defs`, if any. It walks the smaller of
 * the two, as far as it can tell without counting the larger one, so it does
 * at most 2 * min(|defs|, |use_defs|) membership tests, which it adds to
 * `*steps`.
 */
Def find_def_among(const UnorderedSet<Def>& defs,
                   const sparta::PatriciaTreeSet<Def>& use_defs,
                   size_t* steps) {
  size_t walked = 0;
  for (auto* d : use_defs) {
    if (walked == defs.size()) {
      // `use_defs` is the larger one: look its elements up from `defs`.
      auto it = unordered_find_if(defs, [&](Def def) {
        ++*steps;
        return use_defs.contains(def);
      });
      return it == defs.end() ? nullptr : *it;
    }
    ++walked;
    ++*steps;
    if (defs.count(d) != 0) {
      return d;
    }
  }
  return nullptr;
}

} // namespace

const std::vector<Def>& NonNullDefs::find(
    const sparta::PatriciaTreeSet<Def>& defs, size_t* steps) {
  auto it = m_cache.find(defs);
  if (it != m_cache.end()) {
    return it->second;
  }
  std::vector<Def> non_null;
  for (auto* d : defs) {
    if (steps != nullptr) {
      ++*steps;
    }
    if (d->opcode() != OPCODE_CONST || d->get_literal() != 0) {
      non_null.push_back(d);
      if (non_null.size() == 2) {
        break;
      }
    }
  }
  return m_cache.emplace(defs, std::move(non_null)).first->second;
}

bool MoveAwareChains::reaches_merge(Def def,
                                    size_t element_depth,
                                    size_t* steps) const {
  size_t ignored_steps = 0;
  if (steps == nullptr) {
    steps = &ignored_steps;
  }
  // The uses of a register mostly share the set of definitions reaching them,
  // so each set is classified once.
  NonNullDefs non_null_defs;
  UnorderedSet<Def> defs{def};
  while (!defs.empty()) {
    UnorderedSet<Def> elements;
    bool merges = false;
    // The verifier checks only reachable code, and a handler can outlive its
    // throwing instructions.
    replay_analysis_with_callback(
        m_cfg, m_fp_iter, /* ignore_unreachable */ true,
        [&](const Use& use, const reaching_defs::Domain& use_defs) {
          if (merges) {
            return;
          }
          const auto& elements_of_use = use_defs.elements();
          auto* cur = find_def_among(defs, elements_of_use, steps);
          if (cur == nullptr) {
            return;
          }
          const auto& non_null = non_null_defs.find(elements_of_use, steps);
          if (non_null.size() == 2 ||
              (non_null.size() == 1 && non_null.front() != cur)) {
            merges = true;
            return;
          }
          if (element_depth > 0 && use.insn->opcode() == OPCODE_AGET_OBJECT &&
              use.src_index == 0) {
            elements.insert(use.insn);
          }
        });
    if (merges) {
      return true;
    }
    if (element_depth == 0) {
      return false;
    }
    --element_depth;
    defs = std::move(elements);
  }
  return false;
}

const DexType* get_type_demand(DexType* method_rtype, const Use& use) {
  switch (use.insn->opcode()) {
  case OPCODE_RETURN_OBJECT:
    always_assert(use.src_index == 0);
    return method_rtype;
  case OPCODE_MONITOR_ENTER:
  case OPCODE_MONITOR_EXIT:
  case OPCODE_CHECK_CAST:
  case OPCODE_INSTANCE_OF:
    always_assert(use.src_index == 0);
    return type::java_lang_Object();
  case OPCODE_THROW:
    always_assert(use.src_index == 0);
    return type::java_lang_Throwable();
  case OPCODE_FILLED_NEW_ARRAY:
    return type::make_array_component_type(use.insn->get_type());
  case OPCODE_INVOKE_POLYMORPHIC:
  case OPCODE_INVOKE_CUSTOM:
  case OPCODE_INVOKE_VIRTUAL:
  case OPCODE_INVOKE_SUPER:
  case OPCODE_INVOKE_DIRECT:
  case OPCODE_INVOKE_STATIC:
  case OPCODE_INVOKE_INTERFACE:
    return use.insn->get_invoke_src_type(use.src_index);
  default:
    if (opcode::is_a_conditional_branch(use.insn->opcode())) {
      return type::java_lang_Object();
    }
    if (opcode::is_an_iget(use.insn->opcode())) {
      always_assert(use.src_index == 0);
      return use.insn->get_field()->get_class();
    }
    if (opcode::is_an_iput(use.insn->opcode()) ||
        opcode::is_an_sput(use.insn->opcode())) {
      if (use.src_index == 0) {
        return use.insn->get_field()->get_type();
      } else {
        always_assert(use.src_index == 1);
        return use.insn->get_field()->get_class();
      }
    }
    if (opcode::is_an_aput(use.insn->opcode())) {
      always_assert(use.src_index == 0);
      // TODO: Use type inference to figure out required array (component) type.
      // For now, we just play it save and give up.
      return nullptr;
    }
    not_reached_log("Unsupported instruction {%s} in get_type_demand\n",
                    SHOW(use.insn));
  }
}

std::optional<UnorderedSet<const DexType*>> get_receiver_type_demands(
    const DexMethod* method) {
  always_assert(!is_static(method));
  const auto& cfg = method->get_code()->cfg();
  auto* first_load_param = cfg.get_first_param_instruction();
  MoveAwareChains chains(
      cfg, /* ignore_unreachable */ true,
      [first_load_param](auto* insn) { return insn == first_load_param; });
  auto def_use_chains = chains.get_def_use_chains();
  UnorderedSet<const DexType*> type_demands;
  for (const auto& use : UnorderedIterable(def_use_chains[first_load_param])) {
    if (opcode::is_a_move(use.insn->opcode())) {
      continue;
    }
    const auto* type_demand =
        get_type_demand(method->get_proto()->get_rtype(), use);
    if (type_demand == nullptr) {
      return std::nullopt;
    }
    type_demands.insert(type_demand);
  }
  return type_demands;
}

const DexType* reduce_type_demands(
    const UnorderedSet<const DexType*>& type_demands) {
  // The most specific type, if one is more specific than every other.
  const DexType* result = nullptr;
  for (const auto* u : UnorderedIterable(type_demands)) {
    if (unordered_any_of(type_demands, [u](const DexType* t) {
          return t != u && type::check_cast(t, u);
        })) {
      continue;
    }
    if (result != nullptr) {
      return nullptr;
    }
    result = u;
  }
  return result;
}

} // namespace live_range
