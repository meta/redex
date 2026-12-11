/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <boost/dynamic_bitset/dynamic_bitset.hpp>
#include <utility>
#include <vector>

#include "ControlFlow.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "Liveness.h"
#include "RegisterType.h"

namespace regalloc {

using vreg_t = uint16_t;
using reg_pair_t = uint64_t;

inline vreg_t max_unsigned_value(bit_width_t bits) { return (1 << bits) - 1; }

/*
 * Tracks which instructions that can be encoded in range form should take
 * that form.
 *
 * It's essentially just a set that tracks insertion order (so we can
 * allocate these instructions in a deterministic fashion.)
 */
class RangeSet {
 public:
  void emplace(const IRInstruction* insn) {
    if (contains(insn)) {
      return;
    }
    m_range_set.emplace(const_cast<IRInstruction*>(insn));
    m_range_vec.emplace_back(const_cast<IRInstruction*>(insn));
  }
  bool contains(const IRInstruction* insn) const {
    return m_range_set.find(const_cast<IRInstruction*>(insn)) !=
           m_range_set.end();
  }
  std::vector<IRInstruction*>::iterator begin() { return m_range_vec.begin(); }
  std::vector<IRInstruction*>::iterator end() { return m_range_vec.end(); }
  std::vector<IRInstruction*>::const_iterator begin() const {
    return m_range_vec.begin();
  }
  std::vector<IRInstruction*>::const_iterator end() const {
    return m_range_vec.end();
  }
  size_t size() const { return m_range_vec.size(); }
  // Changes order, preferring instructions with more src registers
  void prioritize() {
    std::stable_sort(m_range_vec.begin(),
                     m_range_vec.end(),
                     [](IRInstruction* a, IRInstruction* b) {
                       return a->srcs_size() > b->srcs_size();
                     });
  }

 private:
  std::vector<IRInstruction*> m_range_vec;
  UnorderedSet<IRInstruction*> m_range_set;
};

namespace interference {

namespace impl {

class GraphBuilder;

inline reg_pair_t build_containment_edge(reg_t u, reg_t v) {
  reg_pair_t hi = static_cast<reg_pair_t>(u);
  reg_pair_t lo = static_cast<reg_pair_t>(v);
  return (hi << (sizeof(reg_t) * 8)) | lo;
}

inline reg_pair_t build_edge(reg_t u, reg_t v) {
  reg_pair_t hi = static_cast<reg_pair_t>(u);
  reg_pair_t lo = static_cast<reg_pair_t>(v);
  if (u > v) {
    std::swap(hi, lo);
  }
  return (hi << (sizeof(reg_t) * 8)) | lo;
}

/*
 * The interference edges between registers, as a lower-triangular bit matrix:
 * register r's row has one bit per register numbered below r, and grows only
 * as far as r's highest-numbered neighbor below r. A nearly complete graph on
 * n registers takes about n^2/16 bytes. A graph with few edges can take as
 * much, since a row's length follows its highest-numbered neighbor, not its
 * number of edges: the n - 1 edges between registers k and k + 1 also take
 * about n^2/16 bytes.
 *
 * A second matrix with the same layout marks the edges that may be coalesced.
 * Its rows grow like the first matrix's wherever an edge is marked, and no
 * row shrinks when a mark is cleared, so the two together can take up to
 * about n^2/8 bytes, plus the vectors' spare capacity.
 */
class AdjacencyMatrix {
 public:
  bool contains(reg_t u, reg_t v) const {
    auto [hi, lo] = ordered(u, v);
    return test(m_adjacent, hi, lo);
  }

  // True for absent edges.
  bool is_coalesceable(reg_t u, reg_t v) const {
    auto [hi, lo] = ordered(u, v);
    return !test(m_adjacent, hi, lo) || test(m_coalesceable, hi, lo);
  }

  // Adds the edge, if absent. The edge stays coalesceable only while every add
  // of it is. Returns whether it was absent. u and v must differ.
  bool add(reg_t u, reg_t v, bool coalesceable) {
    always_assert(u != v);
    auto [hi, lo] = ordered(u, v);
    bool added = set(m_adjacent, hi, lo);
    if (added && coalesceable) {
      set(m_coalesceable, hi, lo);
    } else if (!added && !coalesceable) {
      clear(m_coalesceable, hi, lo);
    }
    return added;
  }

 private:
  using Rows = std::vector<boost::dynamic_bitset<>>;

  // An edge's bit is in the row of its higher-numbered register.
  static std::pair<reg_t, reg_t> ordered(reg_t u, reg_t v) {
    return u < v ? std::make_pair(v, u) : std::make_pair(u, v);
  }

  static bool test(const Rows& rows, reg_t hi, reg_t lo) {
    return hi < rows.size() && lo < rows[hi].size() && rows[hi].test(lo);
  }

  // Returns whether the bit was clear.
  static bool set(Rows& rows, reg_t hi, reg_t lo) {
    if (hi >= rows.size()) {
      rows.resize(static_cast<size_t>(hi) + 1);
    }
    auto& row = rows[hi];
    if (lo >= row.size()) {
      row.resize(static_cast<size_t>(lo) + 1);
    }
    return !row.test_set(lo);
  }

  static void clear(Rows& rows, reg_t hi, reg_t lo) {
    if (hi < rows.size() && lo < rows[hi].size()) {
      rows[hi].reset(lo);
    }
  }

  Rows m_adjacent;
  Rows m_coalesceable;
};

} // namespace impl

class Node {
 public:
  Node() { m_props.set(ACTIVE); }

  uint8_t width() const { return m_width; }

  /*
   * Whether this node corresponds to the short live range generated by a
   * spill. We don't want to re-spill these ranges.
   */
  bool is_spilt() const { return m_props[SPILL]; }

  /*
   * Nodes become inactive when they are coalesced or taken out of the graph
   * during simplification.
   */
  bool is_active() const { return m_props[ACTIVE]; }

  bool is_param() const { return m_props[PARAM]; }

  /*
   * Whether this register is ever used by a range instruction.
   */
  bool is_range() const { return m_props[RANGE]; }

  uint32_t weight() const { return m_weight; }

  uint32_t colorable_limit() const;

  bool definitely_colorable() const;

  /*
   * The number of moves that would need to be inserted if we were to spill
   * this node.
   */
  uint32_t spill_cost() const { return m_spill_cost; }

  /*
   * The maximum vreg this node can be mapped to without spilling. Since
   * different opcodes have different maximums, this ends up being a per-node
   * value instead of a global value.
   */
  vreg_t max_vreg() const { return m_max_vreg; }

  /*
   * Every live range has exactly one RegisterType, never CONFLICT: it picks the
   * opcode of each move that spills or splits the range. A `const 0` that
   * valid code reads both as an int and as a reference can give its live
   * range two; before the graph is built, register allocation splits the
   * ranges that split_zero_live_ranges() supports (ZeroLiveRanges.h).
   * GraphBuilder::build asserts that no conflict remains.
   */
  RegisterType type() const { return m_type_domain.element(); }

  const std::vector<reg_t>& adjacent() const { return m_adjacent; }

  enum Property { PARAM, RANGE, SPILL, ACTIVE, PROPS_SIZE };

 private:
  uint32_t m_weight{0};
  uint32_t m_spill_cost{0};
  vreg_t m_max_vreg{max_unsigned_value(16)};
  // While the width is implicit in the register type, looking up the type to
  // determine the width is a little more expensive than storing the width
  // directly. Since the width() function is quite hot, it's worth optimizing.
  uint8_t m_width{0};
  std::bitset<PROPS_SIZE> m_props;
  RegisterTypeDomain m_type_domain{RegisterType::UNKNOWN};
  std::vector<reg_t> m_adjacent;

  friend class Graph;
  friend class impl::GraphBuilder;
};

class Graph {
 public:
  const Node& get_node(reg_t) const;

  const UnorderedMap<reg_t, Node>& nodes() const { return m_nodes; }

  UnorderedMap<reg_t, Node>& nodes() { return m_nodes; }

  bool is_adjacent(reg_t u, reg_t v) const {
    return m_adj_matrix.find(impl::build_edge(u, v)) != m_adj_matrix.end();
  }

  bool is_coalesceable(reg_t u, reg_t v) const {
    return !is_adjacent(u, v) || !m_adj_matrix.at(impl::build_edge(u, v));
  }

  bool has_containment_edge(reg_t u, reg_t v) const {
    return m_containment_graph.find(impl::build_containment_edge(u, v)) !=
           m_containment_graph.end();
  }

  void remove_node(reg_t);

  /*
   * Combines v into u. Gives u all of v's neighbors and marks v as inactive.
   */
  void combine(reg_t u, reg_t v);

  /*
   * Print the graph in the DOT graph description language.
   */
  std::ostream& write_dot_format(std::ostream&) const;

  uint32_t edge_weight(const Node&, const Node&) const;

  Graph() = default;
  void add_edge(reg_t, reg_t, bool can_coalesce = false);
  void add_coalesceable_edge(reg_t u, reg_t v) { add_edge(u, v, true); }
  void add_containment_edge(reg_t u, reg_t v) {
    if (u == v) {
      return;
    }
    m_containment_graph.emplace(impl::build_containment_edge(u, v));
  }

 private:
  UnorderedMap<reg_t, Node> m_nodes;
  UnorderedMap<reg_pair_t, bool> m_adj_matrix;
  UnorderedSet<reg_pair_t> m_containment_graph;

  friend class impl::GraphBuilder;
};

/*
 * The number of bits that will be available for encoding the dest register of
 * the given IROpcode when it is converted to a DexInstruction in the
 * instruction lowering process.
 */
size_t dest_bit_width(const cfg::InstructionIterator& it);

/*
 * The largest valid register that we can map the symreg in insn->src(src_index)
 * to.
 */
vreg_t max_value_for_src(const IRInstruction* insn,
                         size_t src_index,
                         bool src_is_wide);

namespace impl {

/* Returns ⌈a/b⌉ */
inline uint32_t div_ceil(uint32_t a, uint32_t b) { return (a + b - 1) / b; }

/*
 * This class is a friend of Graph and Node. It allows them to expose a more
 * limited public interface.
 */
class GraphBuilder {
  static void update_node_constraints(const cfg::InstructionIterator&,
                                      const RangeSet&,
                                      Graph*);

 public:
  static Graph build(const LivenessFixpointIterator&,
                     cfg::ControlFlowGraph&,
                     reg_t initial_regs,
                     const RangeSet&,
                     bool containment_edges = true);

  // For unit tests
  static Graph create_empty() { return Graph(); }
  static void make_node(Graph*, reg_t, RegisterType, vreg_t max_vreg);
  static void add_edge(Graph*, reg_t, reg_t);
};

uint32_t edge_weight_helper(uint8_t, uint8_t);

} // namespace impl

inline Graph build_graph(const LivenessFixpointIterator& fixpoint_iter,
                         cfg::ControlFlowGraph& cfg,
                         reg_t initial_regs,
                         const RangeSet& range_set,
                         bool containment_edges = true) {
  return impl::GraphBuilder::build(
      fixpoint_iter, cfg, initial_regs, range_set, containment_edges);
}

} // namespace interference

} // namespace regalloc
