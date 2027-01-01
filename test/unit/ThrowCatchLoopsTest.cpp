/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <boost/algorithm/string/join.hpp>
#include <gtest/gtest.h>

#include <set>
#include <string>
#include <vector>

#include "ControlFlow.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexTest.h"
#include "Show.h"
#include "ThrowCatchLoops.h"
#include "ThrowCatchLoopsFixture.h"

using namespace throw_catch_loops_test;

namespace {

using Strings = std::vector<std::string>;

// Each header as the first instruction of the handler that its closing throws
// go to and, after `<-`, the calls that throw, by name.
Strings show_headers(const cfg::ControlFlowGraph& cfg) {
  Strings result;
  for (const auto& closing_throws : throw_catch_loops::find_loop_headers(cfg)) {
    std::set<std::string> handlers;
    std::multiset<std::string> callees;
    for (const auto* e : closing_throws) {
      handlers.insert(show(e->target()->get_first_insn()->insn));
      auto* callee = e->src()->get_last_insn()->insn->get_method();
      callees.insert(callee->get_name()->str_copy());
    }
    result.push_back(boost::algorithm::join(handlers, " | ") + " <- " +
                     boost::algorithm::join(callees, " "));
  }
  return result;
}

Strings loop_headers(const std::string& source) {
  auto code = assembler::ircode_from_string(source);
  code->build_cfg();
  return show_headers(code->cfg());
}

} // namespace

class ThrowCatchLoopsTest : public RedexTest {};

TEST_F(ThrowCatchLoopsTest, mergedRetryHandlersHeadALoop) {
  EXPECT_EQ(loop_headers(merged_retry(kLogException)),
            Strings{"MOVE_EXCEPTION v0 <- slow"});
}

// One path makes the first attempt, the other enters the retry loop past the
// handler. ART refuses this method in one block order and accepts it in the
// other; the rule flags it in both.
TEST_F(ThrowCatchLoopsTest, handlerHeadsLoopThatIsAlsoEnteredElsewhere) {
  EXPECT_EQ(loop_headers(merged_retry(
                kLogException, "(load-param v1) (if-eqz v1 :first)" +
                                   call("prep") + "(goto :loop) (:first)")),
            Strings{"MOVE_EXCEPTION v0 <- slow"});
}

// while (true) {
//   try { a(); b(); return; } catch (RuntimeException e) {}
// }
// and the same with `if (p) a(); else b();`.
TEST_F(ThrowCatchLoopsTest, handlerReturningToLoopHeadHeadsNoLoop) {
  EXPECT_EQ(loop_headers("(" + call("prep") + "(:loop) (.try_start t)" +
                         call("a") + call("b") + "(.try_end t) (return-void)" +
                         handler_of("t") + "(move-exception v0) (goto :loop))"),
            Strings{});
  EXPECT_EQ(loop_headers("((load-param v1) (:loop) (if-eqz v1 :else)" +
                         attempt("t", "a") + "(:else)" + attempt("t", "b") +
                         handler_of("t") + "(move-exception v0) (goto :loop))"),
            Strings{});
}

// d8 points a handler that ignores the exception at the loop head itself. The
// handler then dominates both of its throwers.
TEST_F(ThrowCatchLoopsTest, handlerAtLoopHeadHeadsNoLoop) {
  EXPECT_EQ(loop_headers("(" + handler_of("t") + "(.try_start t)" + call("a") +
                         call("b") + "(.try_end t) (return-void))"),
            Strings{});
}

// `a()` dominates `c()`, but the handler reaches `c()` past it.
TEST_F(ThrowCatchLoopsTest, handlerHeadsLoopOfDominatedThrower) {
  EXPECT_EQ(
      loop_headers("((.try_start t)" + call("a") + "(.try_end t)" + call("s") +
                   "(:retry)" + attempt("t", "c") + handler_of("t") +
                   "(move-exception v0) (goto :retry))"),
      Strings{"MOVE_EXCEPTION v0 <- c"});
}

TEST_F(ThrowCatchLoopsTest, synchronizedCatchAllHeadsNoLoop) {
  for (const auto& body : {call("a"), call("a") + call("b"), std::string()}) {
    EXPECT_EQ(loop_headers(synchronized_block(body)), Strings{}) << body;
  }
}

TEST_F(ThrowCatchLoopsTest, handlerCoveringItsOwnCallHeadsALoop) {
  EXPECT_EQ(loop_headers(handler_covering_its_own_call()),
            Strings{"MOVE_EXCEPTION v0 <- release"});
}

TEST_F(ThrowCatchLoopsTest, handlerEnteredByGotoHeadsALoop) {
  EXPECT_EQ(loop_headers(handler_entered_by_goto()),
            Strings{"INVOKE_STATIC LFoo;.recover:()V <- retry"});
}

// The handler of `pick()` calls `y()`, then may enter a loop; both throw into
// that handler.
TEST_F(ThrowCatchLoopsTest, handlerThatThrowsIntoItselfHeadsALoop) {
  EXPECT_EQ(loop_headers(R"(
    (
      (.try_start k)
      (invoke-static () "LFoo;.pick:()Z")
      (move-result v0)
      (if-nez v0 :spin)
      (.catch (k) "Ljava/lang/RuntimeException;")
      (invoke-static () "LFoo;.y:()Z")
      (move-result v0)
      (if-eqz v0 :done)
      (goto :spin)
      (:done)
      (return-void)
      (:spin)
      (invoke-static () "LFoo;.spin:()V")
      (goto :spin)
      (.try_end k)
    )
  )"),
            Strings{"INVOKE_STATIC LFoo;.y:()Z <- spin y"});
}

// `open()` is also reached past the handler, so only `onSoftLimit()` closes a
// loop.
TEST_F(ThrowCatchLoopsTest, forwardedRetryLoopIsHeadedByItsHandler) {
  EXPECT_EQ(loop_headers(forwarded_retry("(move-exception v2)")),
            Strings{"MOVE_EXCEPTION v2 <- onSoftLimit"});
}

// The same loop in a synchronized block, whose catch-all handler heads none.
TEST_F(ThrowCatchLoopsTest, forwardedRetryLoopInSynchronizedBlock) {
  EXPECT_EQ(
      loop_headers(synchronized_block(
          call("a") + "(.try_end c)" +
          forwarded_loop("(move-exception v2)", "t c") + "(.try_start c)")),
      Strings{"MOVE_EXCEPTION v2 <- onSoftLimit"});
}

TEST_F(ThrowCatchLoopsTest, verdictSurvivesLinearizationRoundTrips) {
  for (const auto& source :
       {merged_retry(kLogException), forwarded_retry("(move-exception v2)")}) {
    auto code = assembler::ircode_from_string(source);
    code->build_cfg();
    auto first = show_headers(code->cfg());
    EXPECT_EQ(first.size(), 1);
    for (int round_trip = 0; round_trip < 2; ++round_trip) {
      code->clear_cfg();
      code->build_cfg();
      EXPECT_EQ(show_headers(code->cfg()), first);
    }
  }
}

// `IRCode::try_sync` drops an `if` that goes to the next instruction either
// way, so ART sees one catch block at `:shared`, entered from both try items.
TEST_F(ThrowCatchLoopsTest, handlersThatEmitNothingShareAnAddress) {
  const Strings expected{"INVOKE_STATIC LFoo;.log:()V <- slow"};
  for (const auto* first_handler :
       {"", "(if-nez v2 :shared)", "(if-nez v1 :shared) (if-nez v2 :shared)"}) {
    EXPECT_EQ(loop_headers(handlers_in_a_row(first_handler)), expected);
  }
  // An empty handler, which building a CFG would fold into its successor.
  auto code =
      assembler::ircode_from_string(handlers_in_a_row("(if-nez v2 :shared)"));
  code->build_cfg();
  auto& cfg = code->cfg();
  for (auto* b : cfg.blocks()) {
    if (b->get_first_insn()->insn->opcode() == OPCODE_IF_NEZ) {
      cfg.remove_insn(b->to_cfg_instruction_iterator(b->get_first_insn()));
    }
  }
  EXPECT_EQ(show_headers(cfg), expected);
}

// `:first`, `:shared` and `:again` form a cycle of blocks that hold only an
// `if`. `:again` leads only to `:first`, and `:first` only to `:shared`, so all
// handlers, also one that leads to `:first` and `:again`, may share one
// address, in either block order.
TEST_F(ThrowCatchLoopsTest, handlersInACycleShareAnAddress) {
  const auto again =
      handler_of("b") + "(:again) (if-nez v1 :first) (goto :first)";
  for (const auto* start : {"", "(if-nez v1 :first) (goto :again)"}) {
    const auto first =
        handler_of("a") + start +
        "(:first) (if-nez v1 :shared) (:shared) (if-eqz v2 :again)" +
        attempt("b", "slow");
    for (const auto& handlers : {first + again, again + first}) {
      EXPECT_EQ(loop_headers("((load-param v1) (load-param v2)" +
                             attempt("a", "fast") + handlers + ")"),
                Strings{"IF_NEZ v1 <- slow"})
          << handlers;
    }
  }
}

// An `if` to two places is kept, so its catch block has an address of its own,
// like one with another instruction or one that only goes to itself.
TEST_F(ThrowCatchLoopsTest, handlerWithCodeOfItsOwnSharesNoAddress) {
  for (const auto& first_handler :
       {std::string("(if-nez v2 :other)"),
        call("recover") + "(if-nez v2 :shared)",
        std::string("(:self) (if-nez v2 :self) (goto :self)")}) {
    EXPECT_EQ(loop_headers(handlers_in_a_row(first_handler)), Strings{});
  }
}

// `a()` and `b()` can each close a loop that the other enters, so the first is
// left out.
TEST_F(ThrowCatchLoopsTest, oneOfTheClosingThrowersIsLeftOut) {
  EXPECT_EQ(
      loop_headers("((load-param v1) (load-param v2) (if-nez v1 :b) (:a)" +
                   attempt("t", "a") + "(:b)" + attempt("t", "b") +
                   handler_of("t") +
                   "(move-exception v0) (if-nez v2 :b) (goto :a))"),
      Strings{"MOVE_EXCEPTION v0 <- b"});
}
