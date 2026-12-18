/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <fstream>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "CFGMutation.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "NoOptimizationsCodeUnchangedChecker.h"
#include "PassManager.h"
#include "ProguardConfiguration.h"
#include "RedexPropertiesManager.h"
#include "RedexPropertyChecker.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace {

// Changes no code.
class IdlePass : public Pass {
 public:
  explicit IdlePass(const std::string& name) : Pass(name) {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {}
};

// Adds one to the literal of every `const` in every method, marked or not.
class BumpConstPass : public Pass {
 public:
  BumpConstPass() : Pass("BumpConstPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      for (auto& mie : cfg::InstructionIterable(code.cfg())) {
        if (mie.insn->opcode() == OPCODE_CONST) {
          mie.insn->set_literal(mie.insn->get_literal() + 1);
        }
      }
    });
  }
};

// Moves the field `LFoo;.f:I` to `LBar;` in place, as passes that relocate
// members do: every instruction keeps its `DexFieldRef` pointer.
class MoveFieldPass : public Pass {
 public:
  MoveFieldPass() : Pass("MoveFieldPass") {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {
    auto* field = DexField::get_field("LFoo;.f:I");
    always_assert(field != nullptr);
    field->change(DexFieldSpec(DexType::make_type("LBar;"), nullptr, nullptr));
  }
};

// Swaps the first two instructions of `LFoo;.consts:()I`, two `const`s, by
// swapping their literals and destinations.
class SwapConstsPass : public Pass {
 public:
  SwapConstsPass() : Pass("SwapConstsPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod* method, IRCode& code) {
      if (method->get_name()->str() != "consts") {
        return;
      }
      auto ii = cfg::InstructionIterable(code.cfg());
      auto it = ii.begin();
      auto* first = it->insn;
      ++it;
      auto* second = it->insn;
      always_assert(first->opcode() == OPCODE_CONST &&
                    second->opcode() == OPCODE_CONST);
      auto literal = first->get_literal();
      auto dest = first->dest();
      first->set_literal(second->get_literal())->set_dest(second->dest());
      second->set_literal(literal)->set_dest(dest);
    });
  }
};

// Makes every call to `LFoo;.a:()V` call `LFoo;.b:()V` instead.
class RedirectCallPass : public Pass {
 public:
  RedirectCallPass() : Pass("RedirectCallPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    auto* a = DexMethod::get_method("LFoo;.a:()V");
    auto* b = DexMethod::make_method("LFoo;.b:()V");
    walk::code(build_class_scope(stores), [&](DexMethod*, IRCode& code) {
      for (auto& mie : cfg::InstructionIterable(code.cfg())) {
        if (mie.insn->has_method() && mie.insn->get_method() == a) {
          mie.insn->set_method(b);
        }
      }
    });
  }
};

// Renames the field `LFoo;.f:I` to `g` in place, as obfuscation does.
class RenameFieldPass : public Pass {
 public:
  RenameFieldPass() : Pass("RenameFieldPass") {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {
    auto* field = DexField::get_field("LFoo;.f:I");
    always_assert(field != nullptr);
    field->change(DexFieldSpec(nullptr, DexString::make_string("g"), nullptr));
  }
};

// Replaces each read of `LFoo;.id:I` with an injection id holding the
// field's static value.
class IntrinsifyIdsPass : public Pass {
 public:
  IntrinsifyIdsPass() : Pass("IntrinsifyIdsPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    auto* id = DexField::get_field("LFoo;.id:I")->as_def();
    walk::code(build_class_scope(stores), [&](DexMethod*, IRCode& code) {
      auto& cfg = code.cfg();
      cfg::CFGMutation mutation(cfg);
      auto ii = cfg::InstructionIterable(cfg);
      for (auto it = ii.begin(); it != ii.end(); ++it) {
        if (opcode::is_an_sget(it->insn->opcode()) &&
            it->insn->get_field() == id) {
          auto dest = cfg.move_result_of(it)->insn->dest();
          auto value = static_cast<int64_t>(id->get_static_value()->value());
          mutation.replace(it, {(new IRInstruction(IOPCODE_INJECTION_ID))
                                    ->set_dest(dest)
                                    ->set_literal(value)});
        }
      }
      mutation.flush();
    });
  }
};

// Adds 100 to every injection id; with `bump_consts`, also adds one to the
// literal of every `const`.
class RenumberIdsPass : public Pass {
 public:
  RenumberIdsPass(const std::string& name, bool bump_consts)
      : Pass(name), m_bump_consts(bump_consts) {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [&](DexMethod*, IRCode& code) {
      for (auto& mie : cfg::InstructionIterable(code.cfg())) {
        if (opcode::is_injection_id(mie.insn->opcode())) {
          mie.insn->set_literal(mie.insn->get_literal() + 100);
        } else if (m_bump_consts && mie.insn->opcode() == OPCODE_CONST) {
          mie.insn->set_literal(mie.insn->get_literal() + 1);
        }
      }
    });
  }

 private:
  bool m_bump_consts;
};

// Gives the injection ids of each method the new values 100, 101, ... in
// instruction order, whatever their old values; with `lower_first`, lowers
// the first one to a `const` with its old value instead.
class RenumberEachIdPass : public Pass {
 public:
  RenumberEachIdPass(const std::string& name, bool lower_first)
      : Pass(name), m_lower_first(lower_first) {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [&](DexMethod*, IRCode& code) {
      int64_t next = 100;
      bool first = true;
      for (auto& mie : cfg::InstructionIterable(code.cfg())) {
        if (!opcode::is_injection_id(mie.insn->opcode())) {
          continue;
        }
        if (first && m_lower_first) {
          mie.insn->set_opcode(OPCODE_CONST);
        } else {
          mie.insn->set_literal(next++);
        }
        first = false;
      }
    });
  }

 private:
  bool m_lower_first;
};

// Turns every injection id into a `const` with the same value.
class LowerIdsPass : public Pass {
 public:
  LowerIdsPass() : Pass("LowerIdsPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      for (auto& mie : cfg::InstructionIterable(code.cfg())) {
        if (opcode::is_injection_id(mie.insn->opcode())) {
          mie.insn->set_opcode(OPCODE_CONST);
        }
      }
    });
  }
};

// Points every switch case 1 at the block of case 0. The block that case 1
// reached becomes unreachable; `ControlFlowGraph::simplify()`, which the
// `PassManager` runs after every pass, removes it and leaves a gap in the
// block ids.
class RedirectCasePass : public Pass {
 public:
  RedirectCasePass() : Pass("RedirectCasePass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      auto& cfg = code.cfg();
      auto is_case = [](int32_t key) {
        return [key](const cfg::Edge* edge) {
          return edge->type() == cfg::EDGE_BRANCH && edge->case_key() == key;
        };
      };
      for (auto* block : cfg.blocks()) {
        auto* case0 = cfg.get_succ_edge_if(block, is_case(0));
        auto* case1 = cfg.get_succ_edge_if(block, is_case(1));
        if (case0 != nullptr && case1 != nullptr) {
          cfg.set_edge_target(case1, case0->target());
        }
      }
    });
  }
};

// Clears and rebuilds the CFG of every method, as the `Shrinker` does to
// every method it tidies up. The rebuilt CFG numbers its blocks in the order
// of the code, without gaps.
class RebuildCfgPass : public Pass {
 public:
  RebuildCfgPass() : Pass("RebuildCfgPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      code.clear_cfg();
      code.build_cfg();
    });
  }
};

// Swaps the two targets of every block that ends in an `if`.
class SwapBranchTargetsPass : public Pass {
 public:
  SwapBranchTargetsPass() : Pass("SwapBranchTargetsPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      auto& cfg = code.cfg();
      for (auto* block : cfg.blocks()) {
        auto* branch = cfg.get_succ_edge_of_type(block, cfg::EDGE_BRANCH);
        auto* fallthrough = cfg.get_succ_edge_of_type(block, cfg::EDGE_GOTO);
        if (branch != nullptr && fallthrough != nullptr) {
          auto* branch_target = branch->target();
          cfg.set_edge_target(branch, fallthrough->target());
          cfg.set_edge_target(fallthrough, branch_target);
        }
      }
    });
  }
};

// Changes the key of every switch case 2 to 5.
class ChangeCaseKeyPass : public Pass {
 public:
  ChangeCaseKeyPass() : Pass("ChangeCaseKeyPass") {}
  void run_pass(DexStoresVector& stores, ConfigFiles&, PassManager&) override {
    walk::code(build_class_scope(stores), [](DexMethod*, IRCode& code) {
      for (auto* block : code.cfg().blocks()) {
        for (auto* edge : block->succs()) {
          if (edge->type() == cfg::EDGE_BRANCH && edge->case_key() == 2) {
            edge->set_case_key(5);
          }
        }
      }
    });
  }
};

// Changes no code and destroys the property, as `RegAllocPass` does.
class DestroyingPass : public Pass {
 public:
  DestroyingPass() : Pass("DestroyingPass") {}
  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {{NoOptimizationsCodeUnchanged, Destroys}};
  }
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {}
};

// The tests pass their own checker directly to the property manager. In the
// open-source build, a registry lookup alone does not pull in the object file
// that defines `s_checker`. The test checker also registers itself, so it is
// static: the registry never removes its pointer.
redex_properties::NoOptimizationsCodeUnchangedChecker& checker() {
  static redex_properties::NoOptimizationsCodeUnchangedChecker checker;
  return checker;
}

std::string read_file(const std::string& path) {
  std::ifstream in(path);
  std::stringstream ss;
  ss << in.rdbuf();
  return ss.str();
}

} // namespace

class NoOptimizationsCodeUnchangedCheckerTest : public RedexTest {
 protected:
  // Runs a marked method that reads `LFoo;.id:I` twice through
  // `IntrinsifyIdsPass` and then `RenumberEachIdPass` with `lower_first`.
  static std::pair<std::vector<int64_t>, std::string> run_two_id_reads(
      bool lower_first);

  // Runs `passes` over one class `LFoo;` holding `methods`, the field `f`
  // and the build-time id field `id` (static value 42), with only this
  // checker and `check_properties_deep` on; returns each pass's
  // `no_optimizations_methods_changed` (-1 where the checker did not run)
  // and the change report.
  static std::pair<std::vector<int64_t>, std::string> run(
      const std::vector<DexMethod*>& methods,
      const std::vector<Pass*>& passes) {
    ClassCreator creator(DexType::make_type("LFoo;"));
    creator.set_super(type::java_lang_Object());
    for (auto* method : methods) {
      creator.add_method(method);
    }
    auto* field = DexField::make_field("LFoo;.f:I")->make_concrete(ACC_STATIC);
    creator.add_field(field);
    auto* id = DexField::make_field("LFoo;.id:I")
                   ->make_concrete(ACC_STATIC | ACC_FINAL,
                                   std::make_unique<DexEncodedValuePrimitive>(
                                       DEVT_INT, 42));
    creator.add_field(id);
    DexStore store("classes");
    store.add_classes({creator.create()});
    std::vector<DexStore> stores;
    stores.push_back(std::move(store));

    Json::Value json;
    json["pass_manager"]["check_properties_deep"] = true;
    ConfigFiles config(json);
    config.parse_global_config();
    auto out_dir =
        redex::make_tmp_dir("NoOptimizationsCodeUnchangedCheckerTest%%%%%%%%");
    config.set_outdir(out_dir.path);

    redex_properties::Manager properties(config, {&checker()});
    RedexOptions options;
    PassManager manager(passes,
                        std::make_unique<keep_rules::ProguardConfiguration>(),
                        config, options, &properties);
    manager.run_passes(stores, config);

    // -1 where the checker did not run.
    std::vector<int64_t> changed;
    for (const auto& info : manager.get_pass_info()) {
      auto it = info.metrics.find("no_optimizations_methods_changed");
      changed.push_back(it == info.metrics.end() ? -1 : it->second);
    }
    return {changed,
            read_file(config.metafile("redex-no-optimizations-changes.txt"))};
  }
};

// The marked method branches and has a block nothing reaches, so its CFG
// differs from its code as loaded; untouched, it must still compare equal.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, reports_the_changing_pass) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:(I)I"
      (
        (load-param v0)
        (if-eqz v0 :zero)
        (const v1 1)
        (return v1)
        (const v1 7)
        (return v1)
        (:zero)
        (const v1 2)
        (return v1)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  auto* plain = assembler::method_from_string(R"(
    (method (public static) "LFoo;.plain:()I"
      (
        (const v0 3)
        (return v0)
      )
    )
  )");
  IdlePass before("BeforePass");
  BumpConstPass bump;
  IdlePass after("AfterPass");
  auto [changed, report] = run({marked, plain}, {&before, &bump, &after});
  EXPECT_EQ(changed, (std::vector<int64_t>{0, 1, 0}));
  EXPECT_EQ(report, "BumpConstPass#1\tLFoo;.marked:(I)I\tinstructions\n");
}

// The pass moves `f` from `LFoo;` to `LBar;`. The load still points to the
// same `DexFieldRef`, but the checker reports the move.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, sees_a_moved_reference) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:()I"
      (
        (sget "LFoo;.f:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  MoveFieldPass move;
  auto [changed, report] = run({marked}, {&move});
  EXPECT_EQ(changed, (std::vector<int64_t>{1}));
  EXPECT_EQ(report, "MoveFieldPass#1\tLFoo;.marked:()I\tinstructions\n");
}

// The first pass removes a block, which leaves a gap in the block ids. The
// second only rebuilds the CFG, which numbers the same blocks without the
// gap. The third changes a switch case's key. The checker reports that the
// first and the third pass changed the method, and not the second.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, ignores_renumbered_blocks) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:(I)I"
      (
        (load-param v0)
        (switch v0 (:a :b :c))
        (const v1 0)
        (return v1)
        (:a 0)
        (const v1 1)
        (return v1)
        (:b 1)
        (const v1 2)
        (return v1)
        (:c 2)
        (const v1 3)
        (return v1)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  RedirectCasePass redirect;
  RebuildCfgPass rebuild;
  ChangeCaseKeyPass change_key;
  auto [changed, report] = run({marked}, {&redirect, &rebuild, &change_key});
  EXPECT_EQ(changed, (std::vector<int64_t>{1, 0, 1}));
  EXPECT_EQ(
      report,
      "RedirectCasePass#1\tLFoo;.marked:(I)I\tinstructions, control flow, "
      "registers\n"
      "ChangeCaseKeyPass#1\tLFoo;.marked:(I)I\tcontrol flow\n");
}

// The two targets of the `if` each hold two instructions and return, so
// swapping them leaves the blocks and edges in the same shape, and the line
// does not say `control flow`. The depth-first walk meets the two targets'
// instructions in the other order, so the line says `order`.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, reports_swapped_targets) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:(I)I"
      (
        (load-param v0)
        (if-eqz v0 :zero)
        (const v1 1)
        (return v1)
        (:zero)
        (const v1 2)
        (return v1)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  SwapBranchTargetsPass swap;
  auto [changed, report] = run({marked}, {&swap});
  EXPECT_EQ(changed, (std::vector<int64_t>{1}));
  EXPECT_EQ(report, "SwapBranchTargetsPass#1\tLFoo;.marked:(I)I\torder\n");
}

// After a pass destroys the property, changes go unreported.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, stops_once_destroyed) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:()I"
      (
        (const v0 1)
        (return v0)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  DestroyingPass destroy;
  BumpConstPass bump;
  auto [changed, report] = run({marked}, {&destroy, &bump});
  EXPECT_EQ(changed, (std::vector<int64_t>{-1, -1}));
  EXPECT_EQ(report, "");
}

// Instructions that only moved, and a call of another method of the same
// class and prototype, are both seen.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, sees_moved_and_redirected) {
  auto* consts = assembler::method_from_string(R"(
    (method (public static) "LFoo;.consts:()I"
      (
        (const v0 1)
        (const v1 2)
        (sub-int v2 v0 v1)
        (return v2)
      )
    )
  )");
  consts->rstate.set_no_optimizations();
  auto* call = assembler::method_from_string(R"(
    (method (public static) "LFoo;.call:()V"
      (
        (invoke-static () "LFoo;.a:()V")
        (return-void)
      )
    )
  )");
  call->rstate.set_no_optimizations();
  auto* a = assembler::method_from_string(R"(
    (method (public static) "LFoo;.a:()V" ((return-void)))
  )");
  auto* b = assembler::method_from_string(R"(
    (method (public static) "LFoo;.b:()V" ((return-void)))
  )");
  SwapConstsPass swap;
  RedirectCallPass redirect;
  auto [changed, report] = run({consts, call, a, b}, {&swap, &redirect});
  EXPECT_EQ(changed, (std::vector<int64_t>{1, 1}));
  EXPECT_EQ(report,
            "SwapConstsPass#1\tLFoo;.consts:()I\torder, registers\n"
            "RedirectCallPass#1\tLFoo;.call:()V\tinstructions\n");
}

// Keep rules, not `no_optimizations`, decide what may be renamed: a member
// renamed in place goes unreported.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, ignores_a_renamed_reference) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:()I"
      (
        (sget "LFoo;.f:I")
        (move-result-pseudo v0)
        (return v0)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  RenameFieldPass rename;
  auto [changed, report] = run({marked}, {&rename});
  EXPECT_EQ(changed, (std::vector<int64_t>{0}));
  EXPECT_EQ(report, "");
}

// A read of a build-time id replaced by the id it held (42), the id
// renumbered (142, then 242) and the id lowered to a `const` go unreported.
// The pass that also changes the other `const` from 5 to 6 is reported.
TEST_F(NoOptimizationsCodeUnchangedCheckerTest, ignores_build_time_ids) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:()I"
      (
        (sget "LFoo;.id:I")
        (move-result-pseudo v0)
        (const v1 5)
        (add-int v2 v0 v1)
        (return v2)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  IntrinsifyIdsPass intrinsify;
  RenumberIdsPass renumber("RenumberIdsPass", /* bump_consts */ false);
  RenumberIdsPass renumber_and_bump("RenumberAndBumpPass",
                                    /* bump_consts */ true);
  LowerIdsPass lower;
  auto [changed, report] =
      run({marked}, {&intrinsify, &renumber, &renumber_and_bump, &lower});
  EXPECT_EQ(changed, (std::vector<int64_t>{0, 0, 1, 0}));
  EXPECT_EQ(report, "RenumberAndBumpPass#1\tLFoo;.marked:()I\tinstructions\n");
}

// Gives two occurrences of injection id 42 different values. The checker
// should report the pass once in either case.
std::pair<std::vector<int64_t>, std::string>
NoOptimizationsCodeUnchangedCheckerTest::run_two_id_reads(bool lower_first) {
  auto* marked = assembler::method_from_string(R"(
    (method (public static) "LFoo;.marked:()I"
      (
        (sget "LFoo;.id:I")
        (move-result-pseudo v0)
        (sget "LFoo;.id:I")
        (move-result-pseudo v1)
        (add-int v2 v0 v1)
        (return v2)
      )
    )
  )");
  marked->rstate.set_no_optimizations();
  IntrinsifyIdsPass intrinsify;
  RenumberEachIdPass renumber("RenumberEachIdPass", lower_first);
  return run({marked}, {&intrinsify, &renumber});
}

TEST_F(NoOptimizationsCodeUnchangedCheckerTest, reports_split_renumbering) {
  auto [changed, report] = run_two_id_reads(/* lower_first */ false);
  EXPECT_EQ(changed, (std::vector<int64_t>{0, 1}));
  EXPECT_EQ(report, "RenumberEachIdPass#1\tLFoo;.marked:()I\tinstructions\n");
}

TEST_F(NoOptimizationsCodeUnchangedCheckerTest,
       reports_lowered_and_renumbered) {
  auto [changed, report] = run_two_id_reads(/* lower_first */ true);
  EXPECT_EQ(changed, (std::vector<int64_t>{0, 1}));
  EXPECT_EQ(report, "RenumberEachIdPass#1\tLFoo;.marked:()I\tinstructions\n");
}
