/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ReachingDefinitions.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <limits>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "DeterministicContainers.h"
#include "IRAssembler.h"
#include "IROpcode.h"
#include "RedexTest.h"
#include "Show.h"

namespace {

class ReachingDefinitionsTest : public RedexTest {};

TEST_F(ReachingDefinitionsTest, TracksMoveResults) {
  auto code = assembler::ircode_from_string(R"((
    (new-instance "Ljava/lang/Object;")
    (move-result-pseudo-object v0)
    (return-void)
  ))");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();

  reaching_defs::MoveAwareFixpointIterator fp_iter(cfg);
  fp_iter.run({});

  auto env = fp_iter.get_exit_state_at(cfg.exit_block());
  auto defs = env.get(0);

  ASSERT_FALSE(defs.is_top());
  ASSERT_EQ(1, defs.size());
  EXPECT_EQ(OPCODE_NEW_INSTANCE, (*defs.elements().begin())->opcode());

  code->clear_cfg();
}

TEST_F(ReachingDefinitionsTest, ResetMoveResult) {
  auto code = assembler::ircode_from_string(R"((
    (new-instance "Ljava/lang/Object;")
    (move-result-pseudo-object v0)
    (move-result-pseudo-object v1)
    (return-void)
  ))");

  code->build_cfg();
  auto& cfg = code->cfg();
  cfg.calculate_exit_block();

  reaching_defs::MoveAwareFixpointIterator fp_iter(cfg);
  fp_iter.run({});

  auto env = fp_iter.get_exit_state_at(cfg.exit_block());

  auto v0_defs = env.get(0);
  ASSERT_FALSE(v0_defs.is_top());
  ASSERT_EQ(1, v0_defs.size());
  EXPECT_EQ(OPCODE_NEW_INSTANCE, (*v0_defs.elements().begin())->opcode());

  auto v1_defs = env.get(1);
  ASSERT_TRUE(v1_defs.is_top());

  code->clear_cfg();
}

} // namespace

namespace {

// Each use as the block, instruction and source index that read the
// definition, with multiplicity.
using UseSites = UnorderedMap<
    IRInstruction*,
    std::multiset<std::tuple<cfg::Block*, IRInstruction*, size_t>>>;

UseSites uses_of(const cfg::ControlFlowGraph& cfg,
                 const std::vector<IRInstruction*>& defs) {
  UseSites res;
  reaching_defs::for_each_use(
      cfg, defs,
      [&](IRInstruction* def, cfg::Block* block, IRInstruction* insn,
          size_t src) { res[def].emplace(block, insn, src); });
  return res;
}

// What a full reaching-definitions analysis finds: the uses of every
// definition, the first register (in block order) read where it may be
// undefined, and the number of unreachable blocks.
struct FullAnalysis {
  UseSites uses;
  std::optional<reg_t> undefined_read;
  size_t unreachable_blocks{0};
};

FullAnalysis analyze_fully(const cfg::ControlFlowGraph& cfg) {
  FullAnalysis res;
  reaching_defs::FixpointIterator fixpoint(cfg);
  fixpoint.run(reaching_defs::Environment());
  for (auto* block : cfg.blocks()) {
    auto env = fixpoint.get_entry_state_at(block);
    if (env.is_bottom()) {
      ++res.unreachable_blocks;
      continue;
    }
    for (const auto& mie : InstructionIterable(block)) {
      for (size_t i = 0; i < mie.insn->srcs_size(); ++i) {
        auto reaching = env.get(mie.insn->src(i));
        if (reaching.is_top()) {
          if (!res.undefined_read) {
            res.undefined_read = mie.insn->src(i);
          }
          continue;
        }
        for (auto* def : reaching.elements()) {
          res.uses[def].emplace(block, mie.insn, i);
        }
      }
      fixpoint.analyze_instruction(mie.insn, &env);
    }
  }
  return res;
}

// The register that for_each_use reports as read while undefined, if it
// asserts.
std::optional<reg_t> undefined_read_asserted(
    const cfg::ControlFlowGraph& cfg, const std::vector<IRInstruction*>& defs) {
  try {
    uses_of(cfg, defs);
  } catch (const RedexException& e) {
    constexpr std::string_view prefix = "Undefined register v";
    std::string msg = e.what();
    auto pos = msg.find(prefix);
    EXPECT_NE(pos, std::string::npos) << msg;
    if (pos == std::string::npos) {
      return std::nullopt;
    }
    return static_cast<reg_t>(std::stoul(msg.substr(pos + prefix.size())));
  }
  return std::nullopt;
}

// A random method over registers v0-v12 with branches, loops, wide values and
// try/catch; with `partial`, some registers are left undefined on some paths.
std::string random_program(std::mt19937& rng, bool partial = false) {
  auto r = [&](uint32_t n) { return static_cast<uint32_t>(rng() % n); };
  uint32_t nblocks = 2 + r(20);
  std::ostringstream o;
  o << "((load-param v0)\n";
  for (int i = 1; i < 10; ++i) {
    if (partial && rng() % 3 == 0) {
      continue;
    }
    o << "(const v" << i << " " << i << ")\n";
  }
  o << "(const-wide v10 10)\n(const-wide v12 12)\n";
  std::vector<std::string> handlers;
  auto narrow = [&]() { return "v" + std::to_string(r(10)); };
  auto wide = [&]() { return std::string(r(2) ? "v10" : "v12"); };
  for (uint32_t b = 0; b < nblocks; ++b) {
    o << "(:L" << b << ")\n";
    uint32_t n = r(5);
    for (uint32_t k = 0; k < n; ++k) {
      switch (r(7)) {
      case 0:
        o << "(const " << narrow() << " " << r(100) << ")\n";
        break;
      case 1:
        o << "(move " << narrow() << " " << narrow() << ")\n";
        break;
      case 2:
        o << "(add-int " << narrow() << " " << narrow() << " " << narrow()
          << ")\n";
        break;
      case 3:
        o << "(const-wide " << wide() << " " << r(100) << ")\n";
        break;
      case 4:
        o << "(long-to-int " << narrow() << " " << wide() << ")\n";
        break;
      case 5: {
        auto t = "t" + std::to_string(handlers.size());
        o << "(.try_start " << t << ")\n(invoke-static (" << narrow()
          << ") \"LFoo;.hunt:(I)V\")\n(.try_end " << t << ")\n";
        std::ostringstream h;
        h << "(.catch (" << t << "))\n(move-exception v" << r(10) << ")\n"
          << "(add-int " << narrow() << " " << narrow() << " " << narrow()
          << ")\n(goto :L" << r(nblocks) << ")\n";
        handlers.push_back(h.str());
        break;
      }
      default:
        o << "(move-wide v12 v10)\n";
        break;
      }
    }
    uint32_t term = r(4);
    if (b + 1 == nblocks && term == 0) {
      term = 1;
    }
    switch (term) {
    case 0:
      o << "(if-eqz " << narrow() << " :L" << r(nblocks) << ")\n";
      break;
    case 1:
      o << "(goto :L" << r(nblocks) << ")\n";
      break;
    case 2:
      o << "(return " << narrow() << ")\n";
      break;
    default:
      if (b + 1 == nblocks) {
        o << "(return " << narrow() << ")\n";
      }
      break; // fall through
    }
  }
  for (auto& h : handlers) {
    o << h;
  }
  o << ")";
  return o.str();
}
} // namespace

// for_each_use agrees with a full reaching-definitions analysis, through
// loops, redefinitions, wide registers and an unreachable block.
TEST_F(ReachingDefinitionsTest, for_each_use_match_reaching_definitions) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (const v1 1)
      (const-wide v2 2)
      (if-eqz v0 :b)
      (const v1 3)
      (:loop)
      (add-int v3 v1 v1)
      (if-nez v3 :exit)
      (const v1 4)
      (long-to-int v4 v2)
      (if-gez v4 :loop)
      (:b)
      (const-wide v2 5)
      (goto :loop)
      (:exit)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  // A block that nothing branches to, flowing into the return: its
  // definitions reach nothing.
  cfg::Block* return_block = nullptr;
  for (auto* block : cfg.blocks()) {
    for (const auto& mie : InstructionIterable(block)) {
      if (opcode::is_a_return(mie.insn->opcode())) {
        return_block = block;
      }
    }
  }
  ASSERT_NE(return_block, nullptr);
  auto* dead = cfg.create_block();
  auto* dead_const = new IRInstruction(OPCODE_CONST);
  dead_const->set_dest(1)->set_literal(6);
  auto* dead_add = new IRInstruction(OPCODE_ADD_INT);
  dead_add->set_dest(3)->set_src(0, 1)->set_src(1, 1);
  dead->push_back({dead_const, dead_add});
  cfg.add_edge(dead, return_block, cfg::EDGE_GOTO);

  std::vector<IRInstruction*> defs;
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    defs.push_back(mie.insn);
  }
  // A definition listed twice is reported once per use.
  std::vector<IRInstruction*> defs_with_duplicate = defs;
  defs_with_duplicate.push_back(defs[1]);
  auto actual = uses_of(cfg, defs_with_duplicate);

  auto expected = analyze_fully(cfg);
  EXPECT_FALSE(expected.undefined_read);
  EXPECT_FALSE(expected.uses.empty());
  EXPECT_EQ(actual, expected.uses);

  // Asking for a subset gives that subset's uses.
  std::vector<IRInstruction*> some_defs{defs[1], defs[2]};
  auto subset = uses_of(cfg, some_defs);
  EXPECT_EQ(subset.size(), 2u);
  for (auto* def : some_defs) {
    EXPECT_EQ(subset[def], expected.uses[def]);
  }
  code->clear_cfg();
}

// Reading a register where it may still be undefined fails as in the full
// analysis, whether or not one of the given definitions writes it.
TEST_F(ReachingDefinitionsTest,
       for_each_use_reject_read_of_undefined_register) {
  auto code = assembler::ircode_from_string(R"(
    (
      (load-param v0)
      (if-eqz v0 :join)
      (const v1 1)
      (:join)
      (return v1)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  std::vector<IRInstruction*> defs;
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    if (mie.insn->opcode() == OPCODE_CONST) {
      defs.push_back(mie.insn);
    }
  }
  ASSERT_EQ(defs.size(), 1u);
  EXPECT_EQ(analyze_fully(cfg).undefined_read, std::optional<reg_t>(1));
  EXPECT_EQ(undefined_read_asserted(cfg, defs), std::optional<reg_t>(1));
  EXPECT_EQ(undefined_read_asserted(cfg, {}), std::optional<reg_t>(1));
  code->clear_cfg();
}

// Reading a register that no instruction writes fails like any other read of
// an undefined register, although the registers size of the cfg, which counts
// only written registers, does not cover it. This includes the largest
// register number.
TEST_F(ReachingDefinitionsTest,
       for_each_use_reject_read_of_register_nothing_writes) {
  for (reg_t unwritten : {reg_t{7}, std::numeric_limits<reg_t>::max()}) {
    auto code = assembler::ircode_from_string(
        "((load-param v0) (const v1 1) (add-int v1 v1 v" +
        std::to_string(unwritten) + ") (return v1))");
    code->build_cfg();
    auto& cfg = code->cfg();
    ASSERT_EQ(cfg.get_registers_size(), 2u);
    std::vector<IRInstruction*> defs;
    for (const auto& mie : cfg::InstructionIterable(cfg)) {
      if (mie.insn->opcode() == OPCODE_CONST) {
        defs.push_back(mie.insn);
      }
    }
    ASSERT_EQ(defs.size(), 1u);
    EXPECT_EQ(analyze_fully(cfg).undefined_read,
              std::optional<reg_t>(unwritten));
    EXPECT_EQ(undefined_read_asserted(cfg, defs),
              std::optional<reg_t>(unwritten));
    EXPECT_EQ(undefined_read_asserted(cfg, {}),
              std::optional<reg_t>(unwritten));
    code->clear_cfg();
  }
}

// for_each_use gives the same uses as a full reaching-definitions analysis
// on random methods, for all definitions and for random subsets, also after
// some blocks were made unreachable.
TEST_F(ReachingDefinitionsTest,
       for_each_use_match_reaching_definitions_on_random_methods) {
  std::mt19937 rng(12345);
  size_t unreachable_blocks = 0;
  for (int iter = 0; iter < 3000; ++iter) {
    auto text = random_program(rng);
    auto code = assembler::ircode_from_string(text);
    code->build_cfg();
    auto& cfg = code->cfg();
    if (iter % 2 == 0) {
      // Point some gotos back at their own block, without simplifying, so
      // that the blocks after them become unreachable.
      for (auto* b : cfg.blocks()) {
        if (rng() % 3 != 0 || b == cfg.entry_block()) {
          continue;
        }
        for (auto* e : b->succs()) {
          if (e->type() == cfg::EDGE_GOTO) {
            cfg.set_edge_target(e, b);
            break;
          }
        }
      }
    }
    std::vector<IRInstruction*> defs;
    for (const auto& mie : cfg::InstructionIterable(cfg)) {
      defs.push_back(mie.insn);
    }
    auto expected = analyze_fully(cfg);
    ASSERT_FALSE(expected.undefined_read) << text;
    unreachable_blocks += expected.unreachable_blocks;
    ASSERT_EQ(uses_of(cfg, defs), expected.uses) << text << "\n" << show(cfg);
    std::vector<IRInstruction*> some;
    for (auto* def : defs) {
      if (rng() % 3 == 0) {
        some.push_back(def);
      }
    }
    auto subset = uses_of(cfg, some);
    for (const auto& [def, use_blocks] : UnorderedIterable(subset)) {
      EXPECT_NE(std::find(some.begin(), some.end(), def), some.end()) << text;
    }
    for (auto* def : some) {
      auto it = expected.uses.find(def);
      if (it == expected.uses.end()) {
        EXPECT_EQ(subset.find(def), subset.end()) << text;
      } else {
        EXPECT_EQ(subset[def], it->second) << text;
      }
    }
    code->clear_cfg();
  }
  EXPECT_GT(unreachable_blocks, 0u);
}

// With registers left undefined on some paths, for_each_use fails exactly
// where a full reaching-definitions analysis first reads an undefined
// register, whichever definitions it is given, and otherwise gives the same
// uses.
TEST_F(ReachingDefinitionsTest,
       for_each_use_reject_undefined_reads_on_random_methods) {
  std::mt19937 rng(4242);
  size_t rejected = 0;
  size_t compared = 0;
  for (int iter = 0; iter < 3000; ++iter) {
    auto text = random_program(rng, /* partial */ true);
    auto code = assembler::ircode_from_string(text);
    code->build_cfg();
    auto& cfg = code->cfg();
    std::vector<IRInstruction*> defs;
    for (const auto& mie : cfg::InstructionIterable(cfg)) {
      if (rng() % 2 == 0) {
        defs.push_back(mie.insn);
      }
    }
    auto expected = analyze_fully(cfg);
    EXPECT_EQ(undefined_read_asserted(cfg, defs), expected.undefined_read)
        << text;
    EXPECT_EQ(undefined_read_asserted(cfg, {}), expected.undefined_read)
        << text;
    if (expected.undefined_read) {
      ++rejected;
    } else {
      auto actual = uses_of(cfg, defs);
      EXPECT_EQ(actual.size(),
                std::count_if(defs.begin(), defs.end(),
                              [&](auto* def) {
                                return expected.uses.find(def) !=
                                       expected.uses.end();
                              }))
          << text;
      for (auto* def : defs) {
        auto it = expected.uses.find(def);
        if (it != expected.uses.end()) {
          EXPECT_EQ(actual[def], it->second) << text;
        }
      }
      ++compared;
    }
    code->clear_cfg();
  }
  EXPECT_GT(rejected, 0u);
  EXPECT_GT(compared, 0u);
}

// The entry block can have predecessors. A loop back to it brings the loop's
// definitions to the entry, but a register the entry reads before writing it
// is also undefined there on the first pass, so that read fails as in the full
// analysis; a register the entry writes before reading it reads only that
// write.
TEST_F(ReachingDefinitionsTest, for_each_use_entry_block_with_a_predecessor) {
  auto read_first = assembler::ircode_from_string(R"(
    (
      (:loop)
      (add-int v1 v0 v0)
      (const v0 0)
      (if-eqz v1 :loop)
      (return v1)
    )
  )");
  read_first->build_cfg();
  auto& read_first_cfg = read_first->cfg();
  bool read_first_entry_has_pred =
      !read_first_cfg.entry_block()->preds().empty();
  ASSERT_TRUE(read_first_entry_has_pred);
  std::vector<IRInstruction*> loop_defs;
  for (const auto& mie : cfg::InstructionIterable(read_first_cfg)) {
    if (mie.insn->opcode() == OPCODE_CONST) {
      loop_defs.push_back(mie.insn);
    }
  }
  ASSERT_EQ(loop_defs.size(), 1u);
  EXPECT_EQ(analyze_fully(read_first_cfg).undefined_read,
            std::optional<reg_t>(0));
  EXPECT_EQ(undefined_read_asserted(read_first_cfg, loop_defs),
            std::optional<reg_t>(0));
  EXPECT_EQ(undefined_read_asserted(read_first_cfg, {}),
            std::optional<reg_t>(0));
  read_first->clear_cfg();

  auto code = assembler::ircode_from_string(R"(
    (
      (:loop)
      (const v0 0)
      (add-int v1 v0 v0)
      (if-eqz v1 :loop)
      (const v0 1)
      (return v0)
    )
  )");
  code->build_cfg();
  auto& cfg = code->cfg();
  bool entry_has_pred = !cfg.entry_block()->preds().empty();
  ASSERT_TRUE(entry_has_pred);
  std::vector<IRInstruction*> defs;
  for (const auto& mie : cfg::InstructionIterable(cfg)) {
    defs.push_back(mie.insn);
  }
  auto expected = analyze_fully(cfg);
  EXPECT_FALSE(expected.undefined_read);
  EXPECT_EQ(uses_of(cfg, defs), expected.uses);
  code->clear_cfg();
}

// A method that writes no register: nothing is reported for `return-void`,
// and a read of a register fails as in the full analysis.
TEST_F(ReachingDefinitionsTest, for_each_use_method_writing_no_register) {
  auto void_code = assembler::ircode_from_string("((return-void))");
  void_code->build_cfg();
  EXPECT_TRUE(uses_of(void_code->cfg(), {}).empty());
  void_code->clear_cfg();

  auto read_code = assembler::ircode_from_string("((return v3))");
  read_code->build_cfg();
  auto& cfg = read_code->cfg();
  EXPECT_EQ(analyze_fully(cfg).undefined_read, std::optional<reg_t>(3));
  EXPECT_EQ(undefined_read_asserted(cfg, {}), std::optional<reg_t>(3));
  read_code->clear_cfg();
}
