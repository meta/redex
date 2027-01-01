/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

// Code, as s-expressions, for the tests of throw-catch loops
// (`libredex/ThrowCatchLoops.h`).

#include <string>

namespace throw_catch_loops_test {

// The start of a handler that reads the exception: `log(e);`.
constexpr const char* kLogException = R"(
  (move-exception v0)
  (invoke-static (v0) "LFoo;.log:(Ljava/lang/Throwable;)V")
)";

// `<callee>();`
inline std::string call(const std::string& callee) {
  return "(invoke-static () \"LFoo;." + callee + ":()V\")\n";
}

// `try { <callee>(); return; }`, protected by the handlers named `try_item`.
inline std::string attempt(const std::string& try_item,
                           const std::string& callee) {
  return "(.try_start " + try_item + ")\n" + call(callee) + "(.try_end " +
         try_item + ")\n(return-void)\n";
}

// `catch (RuntimeException e)` for the first of `try_items`; any second one
// names the handler to try next.
inline std::string handler_of(const std::string& try_items) {
  return "(.catch (" + try_items + ") \"Ljava/lang/RuntimeException;\")\n";
}

// What DedupBlocks makes of this code by merging its two identical handlers:
//
//   <before>
//   try { fast(); return; } catch (RuntimeException e) { <handler> }
//   while (true) {
//     <at_loop>
//     try { slow(); return; } catch (RuntimeException e) { <handler> }
//   }
inline std::string merged_retry(const std::string& handler,
                                const std::string& before = "",
                                const std::string& at_loop = "") {
  return "(" + before + attempt("t", "fast") + handler_of("t") + handler +
         "(:loop)\n" + at_loop + attempt("t", "slow") + ")";
}

// The retry loop of `libredex/ThrowCatchLoops.h` after constant propagation,
// with the handler `<handler> tries++;` for `try_items`.
inline std::string forwarded_loop(const std::string& handler,
                                  const std::string& try_items = "t") {
  return R"(
    (const v0 0)
    (goto :open)
    (:loop)
    (const v1 10)
    (if-gt v0 v1 :exit)
    (const v1 5)
    (if-le v0 v1 :open)
    (.try_start t)
    (invoke-static () "LFoo;.onSoftLimit:()V")
    (:open)
    (invoke-static () "LFoo;.open:()V")
    (.try_end t)
    (goto :exit)
  )" + handler_of(try_items) +
         handler + "(add-int/lit v0 v0 1) (goto :loop) (:exit)";
}

inline std::string forwarded_retry(const std::string& handler) {
  return "(" + forwarded_loop(handler) + "(return-void))";
}

// `synchronized (lock) { <body> }`, with the try item `c`. Its catch-all
// handler protects its own `monitor-exit`, which ART treats as not throwing.
inline std::string synchronized_block(const std::string& body) {
  return "((load-param-object v3) (monitor-enter v3) (.try_start c)" + body +
         R"(
      (monitor-exit v3)
      (.try_end c)
      (return-void)
      (.catch (c))
      (move-exception v4)
      (.try_start c)
      (monitor-exit v3)
      (.try_end c)
      (throw v4)
    )
  )";
}

// `fast()` throws to a handler that starts with `first_handler` and goes on to
// the handler that `slow()`, in the retry loop, throws to. With only `if`s
// that go to `:shared` either way, both handlers have the same address.
inline std::string handlers_in_a_row(const std::string& first_handler) {
  return "((load-param v1) (load-param v2)" + attempt("a", "fast") + "(:loop)" +
         attempt("b", "slow") + "(:other) (return-void)" + handler_of("a") +
         first_handler + handler_of("b") + "(:shared)" + call("log") +
         "(goto :loop))";
}

// A handler that normal flow from `skip()` enters too, and whose own call to
// `retry()` throws back into it.
inline std::string handler_entered_by_goto() {
  return "((load-param v1) (if-eqz v1 :attempt)" + call("skip") +
         "(goto :handler) (:attempt)" + attempt("t", "a") + "(:handler)" +
         handler_of("t") + call("recover") + attempt("t", "retry") + ")";
}

// A catch-all handler whose own call to `release()` throws back into it.
inline std::string handler_covering_its_own_call() {
  return "(" + attempt("c", "a") +
         "(.catch (c)) (move-exception v0) (.try_start c)" + call("release") +
         "(.try_end c) (throw v0))";
}

} // namespace throw_catch_loops_test
