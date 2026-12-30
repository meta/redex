/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "Show.h"
#include "verify/VerifyUtil.h"

using namespace testing;

namespace {
void dump_method(DexMethod* method) {
  method->balloon();
  method->get_code()->build_cfg();
  auto& cfg = method->get_code()->cfg();
  std::cout << show(method) << " " << show(cfg) << "\n";
}
} // namespace

TEST_F(PostVerify, VerifyTransform) {
  auto* usage_cls =
      find_class_named(classes, "Lcom/facebook/redex/WrappedPrimitives;");

  // Simple unboxing.
  {
    auto* simple = find_method_named(*usage_cls, "simple");
    auto simple_str = stringify_for_comparision(simple);
    auto expected = assembler::ircode_from_string(R"((
      (load-param-object v2)
      (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 1)
      (invoke-virtual (v2 v0) "Lcom/facebook/redex/Receiver;.getLong:(J)J")
      (move-result-wide v0)
      (return-wide v0)
    ))");
    EXPECT_EQ(simple_str, assembler::to_string(expected.get()));
  }

  // Insertion of a cast to the underlying unwrapped API.
  {
    auto* simple_cast = find_method_named(*usage_cls, "simpleCast");
    auto simple_cast_str = stringify_for_comparision(simple_cast);
    auto expected = assembler::ircode_from_string(R"((
      (load-param-object v2)
      (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 1)
      (check-cast v2 "Lcom/facebook/redex/Unsafe;")
      (move-result-pseudo-object v2)
      (invoke-interface (v2 v0) "Lcom/facebook/redex/Unsafe;.getLong:(J)J")
      (move-result-wide v0)
      (return-wide v0)
    ))");
    EXPECT_EQ(simple_cast_str, assembler::to_string(expected.get()));
  }

  // Each branch loads its wrapper straight into the argument's register: the
  // literal is loaded right after the wrapper, not before its sget-object.
  {
    auto* multiple_defs = find_method_named(*usage_cls, "multipleDefs");
    auto multiple_defs_str = stringify_for_comparision(multiple_defs);
    auto expected = assembler::ircode_from_string(R"((
      (load-param-object v5)
      (invoke-static () "Ljava/lang/System;.currentTimeMillis:()J")
      (move-result-wide v3)
      (const-wide v1 100)
      (cmp-long v0 v3 v1)
      (if-lez v0 :L1)
      (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 1) ; inserted by the optimization pass
      (:L0)
      (invoke-virtual (v5 v0) "Lcom/facebook/redex/Receiver;.getLong:(J)J")
      (move-result-wide v0)
      (return-wide v0)
      (:L1)
      (sget-object "Lcom/facebook/redex/AllValues;.L2:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 2) ; inserted by the optimization pass
      (goto :L0)
    ))");
    std::cerr << multiple_defs_str << "\n";
    EXPECT_EQ(multiple_defs_str, assembler::to_string(expected.get()));
  }

  // Which API a method calls; the runtime results are checked on device.
  auto expect_call = [&](const char* name, const char* api) {
    auto code = stringify_for_comparision(find_method_named(*usage_cls, name));
    EXPECT_NE(code.find(api), std::string::npos) << name << ":\n" << code;
  };
  const char* wrapped_get_long =
      "Lcom/facebook/redex/Receiver;.getLong:(Lcom/facebook/redex/MyLong;)J";
  // A register copy may carry the wrapper to the call, so the call stays
  // wrapped.
  expect_call("selectLoaded", wrapped_get_long);
  expect_call("swapLoaded", wrapped_get_long);
  expect_call("sumSelected",
              "Lcom/facebook/redex/Receiver;.sum:(Lcom/facebook/redex/"
              "MyLong;Lcom/facebook/redex/MyLong;)J");
  expect_call("caughtLoaded", wrapped_get_long);
  // A parameter, or a wrapper whose value is unknown, may reach the call.
  expect_call("selectParam", wrapped_get_long);
  expect_call("selectUnknown", wrapped_get_long);

  // Each wrapper reaches three unboxed arguments of two calls: each argument
  // gets its own literal, loaded right after the wrapper.
  {
    auto* shared_loads = find_method_named(*usage_cls, "sharedLoads");
    auto expected = assembler::ircode_from_string(R"((
      (load-param-object v6)
      (load-param v7)
      (if-eqz v7 :L1)
      (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v4 1) ; inserted by the optimization pass
      (const-wide v2 1) ; inserted by the optimization pass
      (const-wide v0 1) ; inserted by the optimization pass
      (:L0)
      (invoke-virtual (v6 v4 v2) "Lcom/facebook/redex/Receiver;.sum:(JJ)J")
      (move-result-wide v2)
      (invoke-virtual (v6 v0) "Lcom/facebook/redex/Receiver;.getLong:(J)J")
      (move-result-wide v0)
      (add-long v2 v2 v0)
      (return-wide v2)
      (:L1)
      (sget-object "Lcom/facebook/redex/AllValues;.L2:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v4 2) ; inserted by the optimization pass
      (const-wide v2 2) ; inserted by the optimization pass
      (const-wide v0 2) ; inserted by the optimization pass
      (goto :L0)
    ))");
    EXPECT_EQ(stringify_for_comparision(shared_loads),
              assembler::to_string(expected.get()));
  }

  // Both wrappers are loaded straight into the call's register, the second
  // in a try block: its literal follows the load, so a load that throws leaves
  // the first literal in place.
  {
    auto* throwing_load = find_method_named(*usage_cls, "throwingLoad");
    auto expected = assembler::ircode_from_string(R"((
      (load-param-object v2)
      (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 1) ; inserted by the optimization pass
      (.try_start c0)
      (sget-object "Lcom/facebook/redex/Failing;.L10:Lcom/facebook/redex/MyLong;")
      (move-result-pseudo-object v0)
      (const-wide v0 10) ; inserted by the optimization pass
      (.try_end c0)
      (.catch (c0) "Ljava/lang/LinkageError;")
      (invoke-virtual (v2 v0) "Lcom/facebook/redex/Receiver;.getLong:(J)J")
      (move-result-wide v0)
      (return-wide v0)
    ))");
    EXPECT_EQ(stringify_for_comparision(throwing_load),
              assembler::to_string(expected.get()));
  }

  // Only the arguments the twin takes unboxed change: never an argument the
  // twin keeps, or the receiver, even when it holds a known wrapper.
  auto* operands_cls = find_class_named(
      classes, "Lcom/facebook/redex/WrappedPrimitives$Operands;");
  auto expect_code = [&](const char* name, const char* expected) {
    auto* method = find_method_named(*operands_cls, name);
    EXPECT_EQ(
        stringify_for_comparision(method),
        assembler::to_string(assembler::ircode_from_string(expected).get()))
        << name;
  };
  expect_code("wrapperInObjectSlot", R"((
    (load-param-object v3)
    (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v2)
    (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v0)
    (const-wide v0 1)
    (invoke-virtual (v3 v2 v0) "Lcom/facebook/redex/Receiver;.describe:(Ljava/lang/Object;J)J")
    (move-result-wide v0)
    (return-wide v0)
  ))");
  // The value of L5 is unknown, so the call cannot be rewritten.
  expect_code("oneUnknownOperand", R"((
    (load-param-object v2)
    (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v1)
    (sget-object "Lcom/facebook/redex/AllValues;.L5:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v0)
    (invoke-virtual (v2 v1 v0) "Lcom/facebook/redex/Receiver;.sum:(Lcom/facebook/redex/MyLong;Lcom/facebook/redex/MyLong;)J")
    (move-result-wide v0)
    (return-wide v0)
  ))");
  expect_code("bothKnownOperands", R"((
    (load-param-object v4)
    (sget-object "Lcom/facebook/redex/AllValues;.L1:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v0)
    (sget-object "Lcom/facebook/redex/AllValues;.L2:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v0)
    (const-wide v2 1)
    (const-wide v0 2)
    (invoke-virtual (v4 v2 v0) "Lcom/facebook/redex/Receiver;.sum:(JJ)J")
    (move-result-wide v0)
    (return-wide v0)
  ))");
  expect_code("wrapperReceiver", R"((
    (sget-object "Lcom/facebook/redex/AllValues;.L3:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v2)
    (sget-object "Lcom/facebook/redex/AllValues;.L4:Lcom/facebook/redex/MyLong;")
    (move-result-pseudo-object v0)
    (const-wide v0 4)
    (invoke-virtual (v2 v0) "Lcom/facebook/redex/MyLong;.plus:(J)J")
    (move-result-wide v0)
    (return-wide v0)
  ))");

  // Just for convenience, dump some methods as a much more readable CFG form.
  dump_method(find_method_named(*usage_cls, "run"));
  dump_method(find_method_named(*usage_cls, "runMonitor"));
}
