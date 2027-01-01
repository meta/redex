/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "BreakThrowCatchLoops.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "ThrowCatchLoops.h"
#include "ThrowCatchLoopsFixture.h"
#include "TypeUtil.h"

using namespace throw_catch_loops_test;

namespace {

using Strings = std::vector<std::string>;

DexMethod* make_method(const std::string& code) {
  auto* method = assembler::method_from_string(
      "(method (public static) \"LFoo;.m:()V\" " + code + ")");
  method->get_code()->build_cfg();
  return method;
}

size_t count_loop_headers(DexMethod* method) {
  return throw_catch_loops::find_loop_headers(method->get_code()->cfg()).size();
}

// Runs the pass on `method` and expects it to find `headers` loop headers, add
// `added` catch blocks, move `moved` throw edges and leave no loop header.
void expect_broken(DexMethod* method,
                   size_t headers,
                   size_t added,
                   size_t moved) {
  auto stats = BreakThrowCatchLoopsPass::process_method(method);
  EXPECT_EQ(stats.loop_headers_found, headers);
  EXPECT_EQ(stats.catch_blocks_added, added);
  EXPECT_EQ(stats.throw_edges_moved, moved);
  EXPECT_EQ(count_loop_headers(method), 0);
}

std::string source_block(int id, const std::string& val) {
  return "(.src_block \"LFoo;.m:()V\" " + std::to_string(id) + " (" + val +
         " 100.0))\n";
}

std::string position(int line) {
  auto n = std::to_string(line);
  return "(.pos:dbg_" + n + R"( "LFoo;.m:()V" "Foo.java" )" + n + ")\n";
}

// `sb` and the source blocks chained behind it, each as its id and first value.
std::string show_chain(const SourceBlock* sb) {
  auto val = sb->get_val(0);
  return (sb->id == SourceBlock::kSyntheticId
              ? "synthetic "
              : "sb " + std::to_string(sb->id) + " ") +
         (val ? std::to_string(*val).substr(0, 4) : "unknown") +
         (sb->next == nullptr ? "" : " -> " + show_chain(sb->next.get()));
}

// The positions, source blocks and opcodes of each block of `method` whose
// first instruction is `opcode`, in block-id order.
Strings blocks_starting_with(DexMethod* method, IROpcode opcode) {
  Strings result;
  for (auto* block : method->get_code()->cfg().blocks()) {
    auto first = block->get_first_insn();
    if (first == block->end() || first->insn->opcode() != opcode) {
      continue;
    }
    std::string shown;
    auto add = [&](const std::string& entry) {
      shown += (shown.empty() ? "" : "; ") + entry;
    };
    for (const auto& mie : *block) {
      if (mie.type == MFLOW_POSITION) {
        add("pos " + std::to_string(mie.pos->line));
      } else if (mie.type == MFLOW_OPCODE) {
        add(show(mie.insn->opcode()));
      } else if (mie.type == MFLOW_SOURCE_BLOCK) {
        add(show_chain(mie.src_block.get()));
      }
    }
    result.push_back(shown);
  }
  return result;
}

// Chains a source block with id 7 and the value `val` behind the first source
// block of `method`'s handler.
void chain_source_block(DexMethod* method, float val) {
  for (auto* block : method->get_code()->cfg().blocks()) {
    if (block->starts_with_move_exception()) {
      auto* sb = source_blocks::get_first_source_block(block);
      sb->next = std::make_unique<SourceBlock>(*sb);
      sb->next->id = 7;
      sb->next->set_at(0, SourceBlock::Val(val, 25));
    }
  }
}

} // namespace

class BreakThrowCatchLoopsTest : public RedexTest {};

TEST_F(BreakThrowCatchLoopsTest, givesRetryLoopItsOwnMoveException) {
  auto* method = make_method(merged_retry(kLogException));
  expect_broken(method, 1, 1, 1);
  auto expected = assembler::ircode_from_string(R"(
    (
      (.try_start t)
      (invoke-static () "LFoo;.fast:()V")
      (return-void)
      (.try_end t)
      (.catch (t) "Ljava/lang/RuntimeException;")
      (move-exception v0)
      (:log)
      (invoke-static (v0) "LFoo;.log:(Ljava/lang/Throwable;)V")
      (.try_start u)
      (invoke-static () "LFoo;.slow:()V")
      (return-void)
      (.try_end u)
      (.catch (u) "Ljava/lang/RuntimeException;")
      (move-exception v0)
      (goto :log)
    )
  )");
  auto* code = method->get_code();
  code->clear_cfg();
  EXPECT_CODE_EQ(code, expected.get());
}

TEST_F(BreakThrowCatchLoopsTest, leavesCodeWithoutLoopAlone) {
  for (const auto& code :
       {synchronized_block(call("a")), std::string("((return-void))")}) {
    auto* method = make_method(code);
    auto before = show(method->get_code()->cfg());
    expect_broken(method, 0, 0, 0);
    EXPECT_EQ(show(method->get_code()->cfg()), before);
  }
}

TEST_F(BreakThrowCatchLoopsTest, breaksLoopsOfOtherShapes) {
  expect_broken(make_method(forwarded_retry("(move-exception v2)")), 1, 1, 1);
  expect_broken(make_method(handler_covering_its_own_call()), 1, 1, 1);
  expect_broken(make_method(handler_entered_by_goto()), 1, 1, 1);
  // Only the second of the two handlers at one address gets a new catch block.
  expect_broken(make_method(handlers_in_a_row("(if-nez v2 :shared)")), 1, 1, 1);
  // Two calls in the retry loop share one new catch block.
  expect_broken(make_method(merged_retry(
                    kLogException, "",
                    "(.try_start t)" + call("slower") + "(.try_end t)")),
                1, 1, 2);
}

// Handlers that ignore the exception. A copy of their first instruction would
// branch or throw into the loop.
TEST_F(BreakThrowCatchLoopsTest, breaksLoopsOfHandlersWithoutMoveException) {
  auto call_and_retry = [](const std::string& callee) {
    return call(callee) + "(goto :loop)";
  };
  for (const auto& handler :
       {"(if-eqz v1 :b)" + call_and_retry("a") + "(:b)" + call_and_retry("b"),
        "(if-eqz v1 :loop)" + call_and_retry("a"),
        "(switch v1 (:a :b)) (goto :loop) (:a 0)" + call_and_retry("a") +
            "(:b 1)" + call_and_retry("b"),
        call_and_retry("backOff")}) {
    expect_broken(make_method(merged_retry(handler, "(load-param v1)")), 1, 1,
                  1);
  }
}

// The new catch blocks head loops themselves in some block order, so the pass
// needs more than one round.
TEST_F(BreakThrowCatchLoopsTest, finishesWhenARoundExposesAnotherHeader) {
  expect_broken(make_method(R"(
    (
      (.try_start k)
      (invoke-static () "LFoo;.pick:()Z")
      (move-result v0)
      (if-nez v0 :spin)
      (.catch (k h) "Ljava/lang/IllegalStateException;")
      (invoke-static () "LFoo;.y:()V")
      (return-void)
      (.catch (h) "Ljava/lang/IllegalArgumentException;")
      (invoke-static () "LFoo;.t:()V")
      (:spin)
      (invoke-static () "LFoo;.spin:()V")
      (goto :spin)
      (.try_end k)
    )
  )"),
                2, 6, 12);
}

TEST_F(BreakThrowCatchLoopsTest, breaksTwoLoopsInOneMethod) {
  expect_broken(
      make_method("((.try_start t)" + call("fast") + "(.try_end t)" +
                  attempt("u", "other") + handler_of("t") +
                  "(move-exception v0) (:loop1)" + attempt("t", "slow") +
                  handler_of("u") + "(:loop2)" + attempt("u", "slow2") + ")"),
      2, 2, 2);
}

// `slow()` has the handlers [IllegalStateException -> rethrow,
// IllegalArgumentException -> retry, UnsupportedOperationException -> retry].
// Its two edges to the retry handler move to one new catch block and keep their
// types and places.
TEST_F(BreakThrowCatchLoopsTest, keepsCatchTypesAndOrder) {
  auto* method = make_method("(" + attempt("a", "fast") + "(:loop)" +
                             attempt("a", "slow") + R"(
      (.catch (a u) "Ljava/lang/IllegalStateException;")
      (move-exception v1)
      (throw v1)
      (.catch (u v) "Ljava/lang/IllegalArgumentException;")
      (.catch (v) "Ljava/lang/UnsupportedOperationException;")
      (move-exception v0)
      (invoke-static (v0) "LFoo;.log:(Ljava/lang/Throwable;)V")
      (goto :loop)
    )
  )");
  // The throw edges of `fast()` and then of `slow()`, as (type, target).
  auto throws = [&]() {
    std::vector<std::pair<std::string, cfg::Block*>> result;
    for (auto* block : method->get_code()->cfg().blocks()) {
      for (auto* e : block->get_outgoing_throws_in_order()) {
        result.emplace_back(e->throw_info()->catch_type->str(), e->target());
      }
    }
    return result;
  };
  auto expected = throws();
  ASSERT_EQ(expected.size(), 6);
  expect_broken(method, 1, 1, 2);
  auto after = throws();
  auto* new_catch_block = after.at(4).second;
  EXPECT_NE(new_catch_block, expected[4].second);
  expected[4].second = expected[5].second = new_catch_block;
  EXPECT_EQ(after, expected);
}

TEST_F(BreakThrowCatchLoopsTest, runPassSkipsNoOptimizationsMethods) {
  ClassCreator creator(DexType::make_type("LFoo;"));
  creator.set_super(type::java_lang_Object());
  auto add_method = [&](const std::string& name) {
    auto* method = DexMethod::make_method(name)->make_concrete(
        ACC_PUBLIC | ACC_STATIC,
        assembler::ircode_from_string(merged_retry(kLogException)), false);
    creator.add_method(method);
    return method;
  };
  add_method("LFoo;.m0:()V");
  auto* skipped = add_method("LFoo;.m1:()V");
  skipped->rstate.set_no_optimizations();
  DexStoresVector stores{DexStore("classes")};
  stores.front().add_classes({creator.create()});
  BreakThrowCatchLoopsPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  manager.run_passes(stores, config);
  const auto& metrics = manager.get_pass_info().front().metrics;
  EXPECT_EQ(metrics.at("loop_headers_found"), 1);
  EXPECT_EQ(metrics.at("catch_blocks_added"), 1);
  EXPECT_EQ(metrics.at("throw_edges_moved"), 1);
  skipped->get_code()->build_cfg();
  EXPECT_EQ(count_loop_headers(skipped), 1);
}

// The source block after the `move-exception` moves in front of the split, and
// the code after the split keeps a synthetic copy and gets the position.
TEST_F(BreakThrowCatchLoopsTest, keepsSourceBlocksAndPositions) {
  auto* method =
      make_method(merged_retry(position(20) + "(move-exception v0)" +
                                   source_block(1, "0.5") + call("log"),
                               source_block(0, "1.0")));
  chain_source_block(method, 0.25);
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
            (Strings{"pos 20; MOVE_EXCEPTION; sb 1 0.50 -> sb 7 0.25",
                     "pos 20; MOVE_EXCEPTION; sb 1 0.50 -> sb 7 0.25"}));
  EXPECT_EQ(blocks_starting_with(method, OPCODE_INVOKE_STATIC).back(),
            "pos 20; synthetic 0.50; INVOKE_STATIC");
}

// A register move cannot throw, so the source block after it still counts the
// handler's entries.
TEST_F(BreakThrowCatchLoopsTest, findsSourceBlockPastMove) {
  auto* method =
      make_method(merged_retry("(move-exception v0) (move-object v3 v0)" +
                                   source_block(1, "0.5") + call("log"),
                               source_block(0, "1.0")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(
      blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
      (Strings{"MOVE_EXCEPTION; sb 1 0.50", "MOVE_EXCEPTION; sb 1 0.50"}));
  EXPECT_EQ(blocks_starting_with(method, OPCODE_MOVE_OBJECT),
            Strings{"MOVE_OBJECT; synthetic 0.50; INVOKE_STATIC"});
}

// InsertSourceBlocksPass puts source blocks in front of the `move-exception`,
// where they stay. The code after the split gets a synthetic copy of the last
// one, and keeps the position of its own.
TEST_F(BreakThrowCatchLoopsTest, keepsSourceBlocksBeforeMoveException) {
  auto* method = make_method(
      merged_retry(position(20) + source_block(1, "0.5") +
                       "(move-exception v0)" + position(21) + call("log"),
                   source_block(0, "1.0"), source_block(4, "0.5")));
  chain_source_block(method, 0.25);
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
            (Strings{"pos 20; sb 1 0.50 -> sb 7 0.25; MOVE_EXCEPTION",
                     "pos 20; sb 1 0.50 -> sb 7 0.25; MOVE_EXCEPTION"}));
  EXPECT_EQ(blocks_starting_with(method, OPCODE_INVOKE_STATIC).back(),
            "pos 21; synthetic 0.25; INVOKE_STATIC; sb 4 0.50");

  // Here, the code after the split starts with a source block of its own, so it
  // gets no copy.
  method =
      make_method(merged_retry(source_block(1, "0.5") + "(move-exception v0)" +
                               source_block(5, "0.5") + call("log")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_INVOKE_STATIC).back(),
            "sb 5 0.50; INVOKE_STATIC");
}

// No source block counts the handler's entries: its only one comes after an
// instruction that can throw.
TEST_F(BreakThrowCatchLoopsTest, unknownValuesWhenNoSourceBlockCountsEntries) {
  auto* method = make_method(merged_retry(
      kLogException + source_block(1, "0.5"), source_block(0, "1.0")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
            (Strings{"MOVE_EXCEPTION; synthetic unknown",
                     "MOVE_EXCEPTION; synthetic unknown"}));

  method = make_method(merged_retry(call("backOff") + source_block(1, "0.5"),
                                    source_block(0, "1.0")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_NOP),
            Strings{"synthetic unknown; NOP"});
}

TEST_F(BreakThrowCatchLoopsTest, copiesHandlerOfOnlyMoveException) {
  auto* method = make_method(merged_retry("(move-exception v0)"));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
            (Strings{"MOVE_EXCEPTION", "MOVE_EXCEPTION"}));
}

TEST_F(BreakThrowCatchLoopsTest, addsNopForHandlerWithoutMoveException) {
  auto* method = make_method(forwarded_retry(source_block(1, "0.5")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_NOP),
            Strings{"synthetic 0.50; NOP"});
  EXPECT_EQ(blocks_starting_with(method, OPCODE_ADD_INT_LIT).front(),
            "sb 1 0.50; ADD_INT_LIT");
}

// The first attempt is cold and the loop is hot, so the handler turns cold and
// its copy stays hot.
TEST_F(BreakThrowCatchLoopsTest, boundsCountsByPredecessors) {
  auto* method = make_method(
      merged_retry("(move-exception v0)" + source_block(3, "5.0") + call("log"),
                   "(load-param v1)" + source_block(0, "1.0") +
                       "(if-nez v1 :cold)" + source_block(2, "1.0") +
                       "(goto :loop) (:cold)" + source_block(1, "0.0"),
                   source_block(4, "5.0")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(
      blocks_starting_with(method, OPCODE_MOVE_EXCEPTION),
      (Strings{"MOVE_EXCEPTION; sb 3 0.00", "MOVE_EXCEPTION; sb 3 5.00"}));
}

// `fast()` and `slow()` are cold. The `nop` block, which `slow()` throws to, is
// capped before the handler, which it leads to, so both turn cold.
TEST_F(BreakThrowCatchLoopsTest, boundsNopBlockBeforeHandler) {
  auto* method = make_method(
      merged_retry(source_block(1, "5.0") + call("backOff") + "(goto :loop)",
                   source_block(0, "0.0"), source_block(2, "0.0")));
  expect_broken(method, 1, 1, 1);
  EXPECT_EQ(blocks_starting_with(method, OPCODE_NOP),
            Strings{"synthetic 0.00; NOP"});
  EXPECT_EQ(blocks_starting_with(method, OPCODE_INVOKE_STATIC).at(1),
            "sb 1 0.00; INVOKE_STATIC");
}

// `slower()` throws to a handler that goes on to the one that `slow()` throws
// to. The calls that throw to them are all cold, so both handlers turn cold,
// the second one only after the first although it has the lower id. Both have
// the same address if the first emits nothing, and head a loop each if it has
// code of its own.
TEST_F(BreakThrowCatchLoopsTest, boundsHandlersInARow) {
  for (const auto& [first_handler, headers] :
       {std::pair<std::string, size_t>{"(if-nez v2 :shared)", 1},
        std::pair<std::string, size_t>{call("recover"), 2}}) {
    auto* method = make_method(
        "((load-param v2)" + source_block(0, "0.0") + "(if-nez v2 :second)" +
        source_block(1, "0.0") + attempt("a", "fast") + "(:second)" +
        source_block(2, "0.0") + attempt("b", "fast2") + "(:loop)" +
        source_block(3, "0.0") + "(.try_start a)" + call("slower") +
        "(.try_end a)" + source_block(4, "0.0") + attempt("b", "slow") +
        handler_of("b") + "(:shared)" + source_block(5, "5.0") + call("log") +
        "(goto :loop)" + handler_of("a") + source_block(6, "5.0") +
        first_handler + "(goto :shared))");
    expect_broken(method, headers, 2, 2);
    for (auto* block : method->get_code()->cfg().blocks()) {
      for (const auto* sb : source_blocks::gather_source_blocks(block)) {
        EXPECT_EQ(sb->get_val(0), 0) << show_chain(sb);
      }
    }
  }
}
