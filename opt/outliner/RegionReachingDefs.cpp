/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RegionReachingDefs.h"

#include <sparta/MonotonicFixpointIterator.h>
#include <sparta/PatriciaTreeMapAbstractPartition.h>
#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "Debug.h"
#include "IROpcode.h"
#include "RegionGrowth.h"

namespace method_splitting_impl {

namespace {

// The definitions a register may currently hold.
using Defs = sparta::PatriciaTreeSetAbstractDomain<const IRInstruction*>;
// A partition, not an environment, so that a kill erases one register only.
// In an environment, binding any key to bottom collapses the WHOLE
// environment to bottom. Killing a register by binding it to "no definitions"
// would then silently discard the state of every other register. A partition
// gives unbound keys bottom and treats binding bottom as erasing the key,
// which is exactly what a kill means.
using Env = sparta::PatriciaTreeMapAbstractPartition<reg_t, Defs>;

// The region subgraph: the region's blocks, and only the edges BETWEEN them.
// Edges that leave are left out on purpose. A path that leaves the region and
// re-enters it is not a path through the split, so it must not carry flow.
struct Subgraph {
  cfg::Block* entry{nullptr};
  UnorderedSet<cfg::Block*> blocks;
  UnorderedMap<cfg::Block*, std::vector<cfg::Edge*>> succs;
  UnorderedMap<cfg::Block*, std::vector<cfg::Edge*>> preds;
};

class SubgraphInterface {
 public:
  using Graph = Subgraph;
  using NodeId = cfg::Block*;
  using EdgeId = cfg::Edge*;

  static NodeId entry(const Graph& g) { return g.entry; }
  static const std::vector<cfg::Edge*>& predecessors(const Graph& g,
                                                     const NodeId& b) {
    return g.preds.at(b);
  }
  static const std::vector<cfg::Edge*>& successors(const Graph& g,
                                                   const NodeId& b) {
    return g.succs.at(b);
  }
  static NodeId source(const Graph&, const EdgeId& e) { return e->src(); }
  static NodeId target(const Graph&, const EdgeId& e) { return e->target(); }
};

void assign(Env* env, reg_t reg, bool wide, const Defs& defs) {
  env->set(reg, defs);
  if (wide) {
    // A wide value occupies the pair. Tracking only the low half would both
    // miss flow through it and fail to kill it.
    env->set(reg + 1, defs);
  }
}

// What a register holds, in one of two views. `Writers`: the instruction that
// last wrote it. `Values`: the value it carries, which is a register's entry
// value or the result of one of the region's producers. `Values` follows a
// value through copies, and from a producer to the `move-result` that reads
// it.
enum class Track : uint8_t { Writers, Values };

class DefsAnalyzer
    : public sparta::MonotonicFixpointIterator<SubgraphInterface, Env> {
 public:
  DefsAnalyzer(const Subgraph& graph, size_t num_blocks, Track track)
      : sparta::MonotonicFixpointIterator<SubgraphInterface, Env>(graph,
                                                                  num_blocks),
        m_track(track) {}

  void analyze_node(cfg::Block* const& block, Env* env) const override {
    for (auto& mie : ir_list::InstructionIterable(block)) {
      analyze_instruction(mie.insn, env);
    }
  }

  Env analyze_edge(cfg::Edge* const&, const Env& exit_state) const override {
    return exit_state;
  }

 private:
  void analyze_instruction(const IRInstruction* insn, Env* env) const {
    if (!insn->has_dest()) {
      if (m_track == Track::Values && insn->has_move_result_any()) {
        env->set(RESULT_REGISTER, Defs(insn));
      }
      return;
    }
    Defs defs = Defs(insn);
    if (m_track == Track::Values) {
      // In dex only the `move` family copies both a value and its static
      // type. A `check-cast` keeps runtime identity but refines the static
      // type, so for the type of what a split returns its result is a new
      // definition.
      if (opcode::is_a_move(insn->opcode())) {
        defs = Defs::bottom();
        for (auto src : insn->srcs()) {
          defs.join_with(env->get(src));
        }
      } else if (opcode::is_move_result_any(insn->opcode())) {
        defs = env->get(RESULT_REGISTER);
      }
    }
    // Bottom erases the binding: the register holds nothing tracked.
    assign(env, insn->dest(), insn->dest_is_wide(), defs);
  }

  Track m_track;
};

} // namespace

struct RegionReachingDefs::Analysis {
  Subgraph graph;
  // The region's blocks in the caller's order, which `at` walks them in;
  // `graph.blocks` only answers membership.
  std::vector<cfg::Block*> blocks;
  // `Entry(r)` for every tracked `r`; owned here so the analysis can hold
  // them in its sets like any other definition.
  UnorderedMap<reg_t, std::unique_ptr<IRInstruction>> entry_defs;
  UnorderedMap<const IRInstruction*, reg_t> entry_reg;
  std::unique_ptr<DefsAnalyzer> writers;
  std::unique_ptr<DefsAnalyzer> values;
};

std::optional<RegionReachingDefs> RegionReachingDefs::make(
    const std::vector<cfg::Block*>& region_blocks,
    cfg::Block* entry_block,
    const UnorderedSet<reg_t>& regs) {
  always_assert(entry_block != nullptr);
  UnorderedSet<cfg::Block*> blocks(region_blocks.begin(), region_blocks.end());
  always_assert_log(blocks.contains(entry_block),
                    "region entry block B%zu is not one of the region's blocks",
                    (size_t)entry_block->id());
  // A region that control can enter at a block other than the entry. The state
  // at such a block is not only what flowed from the entry, and dropping the
  // edge from outside would UNDER-report.
  if (!has_single_entry(blocks, entry_block)) {
    return std::nullopt;
  }
  // A region that holds a `load-param`. The transfer treats every instruction
  // with a dest as a write that kills what the register held. A `load-param`
  // instead places a parameter value the method received, so the analysis
  // would report a region write where the register holds a passed-in value.
  for (auto* b : region_blocks) {
    for (auto& mie : ir_list::InstructionIterable(b)) {
      if (opcode::is_a_load_param(mie.insn->opcode())) {
        return std::nullopt;
      }
    }
  }
  return RegionReachingDefs(region_blocks, entry_block, regs);
}

RegionReachingDefs::RegionReachingDefs(
    const std::vector<cfg::Block*>& region_blocks,
    cfg::Block* entry_block,
    const UnorderedSet<reg_t>& regs)
    : m_regs(regs), m_analysis(std::make_unique<Analysis>()) {
  auto& graph = m_analysis->graph;
  m_analysis->blocks = region_blocks;
  graph.entry = entry_block;
  for (auto* b : region_blocks) {
    graph.blocks.insert(b);
  }
  for (auto* b : region_blocks) {
    auto& succs = graph.succs[b];
    auto& preds = graph.preds[b];
    for (auto* e : b->succs()) {
      if (graph.blocks.contains(e->target())) {
        succs.push_back(e);
      }
    }
    for (auto* e : b->preds()) {
      if (graph.blocks.contains(e->src())) {
        preds.push_back(e);
      }
    }
  }

  Env initial;
  for (auto reg : UnorderedIterable(regs)) {
    auto def = std::make_unique<IRInstruction>(IOPCODE_LOAD_PARAM);
    def->set_dest(reg);
    Defs entry;
    entry.add(def.get());
    initial.set(reg, entry);
    m_analysis->entry_reg.emplace(def.get(), reg);
    m_analysis->entry_defs.emplace(reg, std::move(def));
  }
  m_analysis->writers = std::make_unique<DefsAnalyzer>(
      graph, region_blocks.size(), Track::Writers);
  m_analysis->writers->run(initial);
  m_analysis->values = std::make_unique<DefsAnalyzer>(
      graph, region_blocks.size(), Track::Values);
  m_analysis->values->run(initial);
}

RegionReachingDefs::~RegionReachingDefs() = default;
RegionReachingDefs::RegionReachingDefs(RegionReachingDefs&&) noexcept = default;
RegionReachingDefs& RegionReachingDefs::operator=(
    RegionReachingDefs&&) noexcept = default;

const RegionReachingDefs::AtExit& RegionReachingDefs::at(
    cfg::Block* exit) const {
  auto it = m_at_exit.find(exit);
  if (it != m_at_exit.end()) {
    return it->second;
  }
  const auto& graph = m_analysis->graph;
  always_assert_log(!graph.blocks.contains(exit),
                    "exit block B%zu is one of the region's blocks",
                    (size_t)exit->id());
  // The state where control leaves for `exit`: the join of the exit states of
  // the members with an edge to `exit`.
  auto leaving = [&](const DefsAnalyzer& analyzer) {
    Env state = Env::bottom();
    for (auto* b : m_analysis->blocks) {
      if (std::any_of(
              b->succs().begin(), b->succs().end(),
              [exit](const cfg::Edge* e) { return e->target() == exit; })) {
        state.join_with(analyzer.get_exit_state_at(b));
      }
    }
    return state;
  };
  const auto writers = leaving(*m_analysis->writers);
  const auto values = leaving(*m_analysis->values);
  AtExit res;
  for (auto reg : UnorderedIterable(m_regs)) {
    auto& exit_defs = res.defs[reg];
    const auto& written = writers.get(reg);
    always_assert(!written.is_top());
    if (!written.is_bottom()) {
      for (const auto* def : written.elements()) {
        if (m_analysis->entry_reg.count(def) == 0u) {
          exit_defs.writers.insert(def);
        }
      }
    }
    const auto& held = values.get(reg);
    always_assert(!held.is_top());
    if (held.is_bottom()) {
      continue;
    }
    for (const auto* def : held.elements()) {
      auto e = m_analysis->entry_reg.find(def);
      if (e != m_analysis->entry_reg.end()) {
        exit_defs.handed_in.insert(e->second);
      } else {
        exit_defs.producers.insert(def);
      }
    }
  }
  return m_at_exit.emplace(exit, std::move(res)).first->second;
}

RegionReachingDefs::ExitDefs RegionReachingDefs::defs_at(cfg::Block* exit,
                                                         reg_t reg) const {
  always_assert_log(m_regs.contains(reg), "v%u was not tracked", reg);
  return at(exit).defs.at(reg);
}

} // namespace method_splitting_impl
