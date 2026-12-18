/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "NoOptimizationsCodeUnchangedChecker.h"

#include <algorithm>
#include <fstream>
#include <sstream>
#include <utility>
#include <vector>

#include <boost/functional/hash.hpp>

#include "ConcurrentContainers.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "DexAnnotation.h"
#include "DexClass.h"
#include "DexInstruction.h"
#include "DexPosition.h"
#include "DexUtil.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "PassManager.h"
#include "Resolver.h"
#include "Show.h"
#include "Trace.h"
#include "Walkers.h"
#include "WorkQueue.h"

namespace {

using Fingerprint =
    redex_properties::NoOptimizationsCodeUnchangedChecker::Fingerprint;
using InstructionKey =
    redex_properties::NoOptimizationsCodeUnchangedChecker::InstructionKey;

constexpr const char* kChangesFile = "redex-no-optimizations-changes.txt";
constexpr const char* kChangedCodeFile =
    "redex-no-optimizations-changes-code.txt";

size_t hash_opcode_and_operand(const IRInstruction* insn) {
  size_t h = 0;
  boost::hash_combine(h, static_cast<uint16_t>(insn->opcode()));
  if (insn->has_literal()) {
    boost::hash_combine(h, insn->get_literal());
  } else if (insn->has_string()) {
    boost::hash_combine(h, insn->get_string());
  } else if (insn->has_type()) {
    boost::hash_combine(h, insn->get_type());
  } else if (insn->has_field()) {
    // Track which field an instruction names. `DexFieldRef::change` can move
    // or retype that field without changing its address, so include its
    // class and type. Ignore a rename alone: the `no_optimizations` mark
    // does not protect names; a keep rule can.
    const auto* field = insn->get_field();
    boost::hash_combine(h, field);
    boost::hash_combine(h, field->get_class());
    boost::hash_combine(h, field->get_type());
  } else if (insn->has_method()) {
    // As for fields (`DexMethodRef::change`), with the prototype as the type.
    const auto* method = insn->get_method();
    boost::hash_combine(h, method);
    boost::hash_combine(h, method->get_class());
    boost::hash_combine(h, method->get_proto());
  } else if (insn->has_signature_polymorphic()) {
    boost::hash_combine(h, insn->get_signature_polymorphic()->method());
    boost::hash_combine(h, insn->get_callsite_proto());
  } else if (insn->has_callsite()) {
    boost::hash_combine(h, insn->get_callsite());
  } else if (insn->has_methodhandle()) {
    boost::hash_combine(h, insn->get_methodhandle());
  } else if (insn->has_proto()) {
    boost::hash_combine(h, insn->get_proto());
  } else if (insn->has_data()) {
    const auto* data = insn->get_data();
    for (size_t i = 0; i < data->data_size(); i++) {
      boost::hash_combine(h, data->data()[i]);
    }
  }
  return h;
}

std::optional<int64_t> loaded_value(const IRInstruction* insn) {
  if (insn->opcode() == OPCODE_CONST ||
      opcode::is_injection_id(insn->opcode())) {
    return insn->get_literal();
  }
  if (insn->opcode() == OPCODE_SGET) {
    const auto* field = resolve_field(insn->get_field(), FieldSearch::Static);
    const auto* value = field == nullptr || !is_final(field)
                            ? nullptr
                            : field->get_static_value();
    if (value != nullptr && value->evtype() == DEVT_INT) {
      return static_cast<int64_t>(value->value());
    }
  }
  return std::nullopt;
}

// Whether `after` is `before`, or a rewrite of the build-time id `before`
// loads (see `changed_kinds`).
bool same_up_to_build_time_id(const InstructionKey& before,
                              const InstructionKey& after) {
  if (before.hash == after.hash && before.opcode == after.opcode) {
    return true;
  }
  if (opcode::is_injection_id(after.opcode)) {
    return opcode::is_injection_id(before.opcode) ||
           (before.opcode == OPCODE_SGET && before.value &&
            before.value == after.value);
  }
  return opcode::is_injection_id(before.opcode) &&
         after.opcode == OPCODE_CONST && before.value == after.value;
}

// The move-result-pseudo that stores the result of the instruction at `it`
// in `block`, or nullptr if there is none. Like
// `ControlFlowGraph::move_result_of`, it looks at the next opcode in `block`
// or, when `it` ends `block`, at the first opcode reached through
// `goes_to()`, skipping empty blocks.
const IRInstruction* move_result_pseudo_of(const cfg::Block& block,
                                           const IRList::const_iterator& it) {
  auto pseudo_or_null = [](const IRInstruction* insn) {
    return opcode::is_a_move_result_pseudo(insn->opcode()) ? insn : nullptr;
  };
  for (auto next = std::next(it); next != block.end(); ++next) {
    if (next->type == MFLOW_OPCODE) {
      return pseudo_or_null(next->insn);
    }
  }
  UnorderedSet<const cfg::Block*> visited;
  for (const cfg::Block* b = block.goes_to();
       b != nullptr && visited.insert(b).second;
       b = b->goes_to()) {
    auto first = b->get_first_insn();
    if (first != b->end()) {
      return pseudo_or_null(first->insn);
    }
  }
  return nullptr;
}

// Whether `after` lines up with `before` instruction by instruction, each
// one unchanged or a rewrite of the build-time id it loads, with every
// occurrence of an injection id renumbered or lowered to a single new value.
bool same_up_to_build_time_ids(const std::vector<InstructionKey>& before,
                               const std::vector<InstructionKey>& after) {
  if (before.size() != after.size()) {
    return false;
  }
  UnorderedMap<int64_t, int64_t> new_ids;
  for (size_t i = 0; i < before.size(); i++) {
    if (!same_up_to_build_time_id(before[i], after[i])) {
      return false;
    }
    if (opcode::is_injection_id(before[i].opcode)) {
      auto [it, inserted] = new_ids.emplace(*before[i].value, *after[i].value);
      if (it->second != *after[i].value) {
        return false;
      }
    }
  }
  return true;
}

void hash_position(size_t& h, const DexPosition* pos) {
  boost::hash_combine(h, pos->line);
  boost::hash_combine(h, pos->method);
  boost::hash_combine(h, pos->file);
}

// The outgoing edges of `block` ordered by what they are, not by the order
// in which the CFG happens to hold them: by edge type, then by case key or
// catch index, which no two edges of one block share.
std::vector<const cfg::Edge*> sorted_succs(const cfg::Block* block) {
  std::vector<const cfg::Edge*> succs(block->succs().begin(),
                                      block->succs().end());
  auto key = [](const cfg::Edge* edge) {
    int64_t index = 0;
    if (edge->type() == cfg::EDGE_THROW) {
      index = edge->throw_info()->index;
    } else if (edge->case_key()) {
      index = *edge->case_key();
    }
    return std::make_pair(edge->type(), index);
  };
  std::sort(succs.begin(), succs.end(), [&](const auto* a, const auto* b) {
    return key(a) < key(b);
  });
  return succs;
}

// The blocks of `cfg` in depth-first preorder from the entry block, following
// `sorted_succs`. Rebuilding a CFG from unchanged code gives its blocks new
// ids, but the same order. Blocks the entry block does not reach, which
// `ControlFlowGraph::simplify()` removes, come last, by id.
std::vector<const cfg::Block*> blocks_in_depth_first_order(
    const cfg::ControlFlowGraph& cfg) {
  std::vector<const cfg::Block*> order;
  UnorderedSet<const cfg::Block*> visited;
  std::vector<const cfg::Block*> stack{cfg.entry_block()};
  while (!stack.empty()) {
    const auto* block = stack.back();
    stack.pop_back();
    if (!visited.insert(block).second) {
      continue;
    }
    order.push_back(block);
    auto succs = sorted_succs(block);
    for (auto it = succs.rbegin(); it != succs.rend(); ++it) {
      stack.push_back((*it)->target());
    }
  }
  for (const auto* block : cfg.blocks()) {
    if (visited.insert(block).second) {
      order.push_back(block);
    }
  }
  return order;
}

Fingerprint fingerprint(const DexMethod* method,
                        const cfg::ControlFlowGraph& cfg) {
  Fingerprint fp;
  fp.proto = method->get_proto();
  const auto blocks = blocks_in_depth_first_order(cfg);
  UnorderedMap<const cfg::Block*, size_t> block_index;
  for (size_t i = 0; i < blocks.size(); i++) {
    block_index.emplace(blocks[i], i);
  }
  for (size_t i = 0; i < blocks.size(); i++) {
    const auto* block = blocks[i];
    boost::hash_combine(fp.control_flow, i);
    for (auto it = block->begin(); it != block->end(); ++it) {
      if (it->type == MFLOW_OPCODE) {
        const auto* insn = it->insn;
        auto insn_hash = hash_opcode_and_operand(insn);
        // A sum is blind to order: a multiset.
        fp.instructions += insn_hash;
        boost::hash_combine(fp.order, insn_hash);
        // The producer determines the pseudo's opcode
        // (`opcode::move_result_pseudo_for`). Only the producer gets a key and
        // counts toward block length; the pseudo's destination is hashed with
        // the producer's registers, even when the pseudo starts a successor
        // block.
        if (opcode::is_a_move_result_pseudo(insn->opcode())) {
          continue;
        }
        for (auto src : insn->srcs()) {
          boost::hash_combine(fp.registers, src);
        }
        if (insn->has_dest()) {
          boost::hash_combine(fp.registers, insn->dest());
        } else if (insn->has_move_result_pseudo()) {
          if (const auto* pseudo = move_result_pseudo_of(*block, it)) {
            boost::hash_combine(fp.registers, pseudo->dest());
          }
        }
        fp.keys.push_back({insn_hash, insn->opcode(), loaded_value(insn)});
        boost::hash_combine(fp.control_flow, 1);
      } else if (it->type == MFLOW_POSITION) {
        hash_position(fp.positions, it->pos.get());
        if (it->pos->parent != nullptr) {
          hash_position(fp.positions, it->pos->parent);
        }
      }
    }
    for (const auto* edge : sorted_succs(block)) {
      boost::hash_combine(fp.control_flow, block_index.at(edge->target()));
      boost::hash_combine(fp.control_flow, static_cast<uint8_t>(edge->type()));
      if (edge->type() == cfg::EDGE_THROW) {
        boost::hash_combine(fp.control_flow, edge->throw_info()->index);
        boost::hash_combine(fp.control_flow, edge->throw_info()->catch_type);
      } else if (edge->case_key()) {
        boost::hash_combine(fp.control_flow, *edge->case_key());
      }
    }
  }
  fp.code = show(cfg);
  return fp;
}

// The fingerprint of `method`'s code as each check after a pass sees it: a
// CFG that `ControlFlowGraph::simplify()` has cleaned up, as the
// `PassManager` does after every pass. So that the first pass is not blamed
// for that cleanup, code without a CFG gets a simplified CFG built on a
// copy, and the method's code stays as it is.
Fingerprint fingerprint(const DexMethod* method) {
  const auto* code = method->get_code();
  if (code == nullptr) {
    Fingerprint fp;
    fp.proto = method->get_proto();
    fp.code = "(no code)\n";
    return fp;
  }
  if (code->cfg_built()) {
    return fingerprint(method, code->cfg());
  }
  IRCode copy(*code);
  copy.build_cfg();
  copy.cfg().simplify();
  return fingerprint(method, copy.cfg());
}

void write_lines(const std::string& path, const std::vector<std::string>& v) {
  std::ofstream out(path);
  for (const auto& line : v) {
    out << line;
  }
}

} // namespace

namespace redex_properties {

std::vector<std::string> NoOptimizationsCodeUnchangedChecker::changed_kinds(
    const Fingerprint& before, const Fingerprint& after) {
  std::vector<std::string> kinds;
  bool instructions_changed =
      (before.instructions != after.instructions ||
       before.order != after.order) &&
      !same_up_to_build_time_ids(before.keys, after.keys);
  if (instructions_changed) {
    kinds.emplace_back(
        before.instructions != after.instructions ? "instructions" : "order");
  }
  if (before.proto != after.proto) {
    kinds.emplace_back("signature");
  }
  if (before.control_flow != after.control_flow) {
    kinds.emplace_back("control flow");
  }
  if (before.registers != after.registers) {
    kinds.emplace_back("registers");
  }
  if (before.positions != after.positions) {
    kinds.emplace_back("positions");
  }
  return kinds;
}

void NoOptimizationsCodeUnchangedChecker::run_checker(DexStoresVector& stores,
                                                      ConfigFiles& conf,
                                                      PassManager& mgr,
                                                      bool established) {
  const auto* pass_info = mgr.get_current_pass_info();
  if (pass_info == nullptr) {
    // The check before the first pass starts a new run.
    m_fingerprints.clear();
    m_changes.clear();
    m_changed_code.clear();
  }
  if (!established) {
    return;
  }

  InsertOnlyConcurrentSet<DexMethod*> marked_set;
  const auto scope = build_class_scope(stores);
  walk::parallel::methods(scope, [&](DexMethod* method) {
    if (method->rstate.no_optimizations()) {
      marked_set.insert(method);
    }
  });
  const auto marked = unordered_to_ordered(marked_set, compare_dexmethods);
  auto fingerprints =
      workqueue_map<Fingerprint>(marked.size(), [&](size_t i, Fingerprint& fp) {
        fp = fingerprint(marked[i]);
      });

  // Methods that are gone, or no longer marked, drop out.
  UnorderedMap<const DexMethod*, Fingerprint> next;
  size_t changed = 0;
  for (size_t i = 0; i < marked.size(); i++) {
    auto& fp = fingerprints[i];
    auto it = m_fingerprints.find(marked[i]);
    if (it != m_fingerprints.end()) {
      auto kinds = changed_kinds(it->second, fp);
      if (!kinds.empty()) {
        always_assert(pass_info != nullptr);
        changed++;
        std::ostringstream line;
        line << pass_info->name << '\t' << show(marked[i]) << '\t';
        for (size_t k = 0; k < kinds.size(); k++) {
          line << (k == 0 ? "" : ", ") << kinds[k];
        }
        line << '\n';
        TRACE(PM, 1, "[%s] %s", get_name(get_property()), line.str().c_str());
        m_changes.push_back(line.str());
        m_changed_code.push_back("=== " + line.str() + "--- before\n" +
                                 it->second.code + "--- after\n" + fp.code);
      }
    }
    next.emplace(marked[i], std::move(fp));
  }
  m_fingerprints = std::move(next);

  if (pass_info != nullptr) {
    mgr.set_metric("no_optimizations_methods_changed", changed);
  }
  if (changed != 0) {
    write_lines(conf.metafile(kChangesFile), m_changes);
    write_lines(conf.metafile(kChangedCodeFile), m_changed_code);
  }
}

} // namespace redex_properties

namespace {
static redex_properties::NoOptimizationsCodeUnchangedChecker s_checker;
} // namespace
