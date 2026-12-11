/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "InsertDebugInfoPass.h"

#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "DexClass.h"
#include "DexPosition.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PassManager.h"
#include "RedexTest.h"

namespace {

constexpr const char* kMethod = "LFoo;.bar:(Ljava/lang/Object;)V";

// What kotlinc emits at the start of a method with a non-null parameter,
// before the method's first line entry.
constexpr const char* kParameterCheck = R"(
  (load-param-object v0)
  (const-string "p")
  (move-result-pseudo-object v1)
  (invoke-static (v0 v1) "Lkotlin/jvm/internal/Intrinsics;.checkNotNullParameter:(Ljava/lang/Object;Ljava/lang/String;)V")
)";

} // namespace

class InsertDebugInfoPassTest : public RedexTest {
 protected:
  // Runs the pass over `LFoo;.bar`, declared in `source_file`, whose body is
  // the parameter check followed by `rest`, and returns the position that
  // governs the parameter check, or nullptr when none does.
  static const DexPosition* run_and_get_entry_position(
      const std::string& rest, std::string_view source_file = "Caller.kt") {
    auto* cls = make_class(rest, source_file);
    run_pass(cls);
    return get_entry_position(cls);
  }

  static DexClass* make_class(const std::string& rest,
                              std::string_view source_file = "Caller.kt") {
    auto* cls = assembler::class_from_string(
        std::string(R"((class (public) "LFoo;" (method (public static) ")") +
        kMethod + "\" (" + kParameterCheck + rest + ")))");
    cls->set_source_file(DexString::make_string(source_file));
    return cls;
  }

  static void run_pass(DexClass* cls) {
    DexStoresVector stores;
    DexStore store("root");
    store.add_classes({cls});
    stores.push_back(std::move(store));
    Json::Value config;
    ConfigFiles conf(config);
    conf.parse_global_config();
    RedexOptions options;
    InsertDebugInfoPass pass;
    PassManager manager({&pass}, conf, options);
    manager.run_passes(stores, conf);
  }

  static const DexPosition* get_entry_position(DexClass* cls) {
    auto* code = cls->get_dmethods().front()->get_code();
    code->build_cfg();
    auto& cfg = code->cfg();
    auto* entry = cfg.entry_block();
    return cfg.get_dbg_pos(entry->to_cfg_instruction_iterator(
        entry->get_first_non_param_loading_insn()));
  }

  static void expect_own_line(const DexPosition* pos,
                              std::string_view file,
                              uint32_t line,
                              std::string_view method = kMethod) {
    ASSERT_NE(pos, nullptr);
    ASSERT_NE(pos->method, nullptr);
    EXPECT_EQ(pos->method->str(), method);
    EXPECT_EQ(pos->file->str(), file);
    EXPECT_EQ(pos->line, line);
    EXPECT_EQ(pos->parent, nullptr);
  }
};

// The pass covers the parameter check with the method's smallest line, so a
// failing check's frame names a source line.
TEST_F(InsertDebugInfoPassTest, coversKotlinParameterCheck) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 33)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 34)
    (return-void)
  )"),
                  "Caller.kt",
                  33);
}

// The same method after kotlinc inlined a Kotlin inline function into it.
// Since SourceDebugExtension frames are decoded at load
// (`DexDebugItem::bind_positions`), the inlined line is a position in
// Inline.kt, named after the method, whose parent is the call site in
// Caller.kt.
TEST_F(InsertDebugInfoPassTest, coversKotlinParameterCheckWithInlinedFrame) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 33)
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "Inline.kt" 27 dbg_0)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_2 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 34)
    (return-void)
  )"),
                  "Caller.kt",
                  33);
}

// An inline function declared earlier in the method's own file: its lines are
// in the same file but lower than the method's first line.
TEST_F(InsertDebugInfoPassTest, coversKotlinParameterCheckWithSameFileInline) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 33)
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 5 dbg_0)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_2 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 34)
    (return-void)
  )"),
                  "Caller.kt",
                  33);
}

// A method of an anonymous object that kotlinc regenerated from an inline
// function: the lambda copied into it maps to Builders.kt with no call site,
// so its position has no parent either.
TEST_F(InsertDebugInfoPassTest,
       coversKotlinParameterCheckWithRegeneratedLambda) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 84)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "Builders.kt" 87)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_2 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 107)
    (return-void)
  )"),
                  "Caller.kt",
                  84);
}

// kotlinc marks inline call sites with a line in `fake.kt`, which the decoded
// SourceDebugExtension keeps as a position without a parent. It is not a line
// of the method, even though it is the smallest.
TEST_F(InsertDebugInfoPassTest, coversKotlinParameterCheckWithFakeKtMarker) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 436)
    (const v1 0)
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "fake.kt" 1)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_2 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 437)
    (return-void)
  )"),
                  "Caller.kt",
                  436);
}

// A regenerated object declared in another file whose body is all lambda code
// from Caller.kt: no line of the declaring file, so the entry gets the smallest
// outermost line, never the inlined function's.
TEST_F(InsertDebugInfoPassTest, coversKotlinParameterCheckWithoutOwnFileLine) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 33)
    (.pos:dbg_1 "LFoo;.bar:(Ljava/lang/Object;)V" "Inline.kt" 27 dbg_0)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_2 "LFoo;.bar:(Ljava/lang/Object;)V" "Caller.kt" 34)
    (return-void)
  )",
                                             "Owner.kt"),
                  "Caller.kt",
                  33);
}

// An input ProGuard map rewrites positions to the original methods, with a file
// guessed from each method's class, so outermost positions can name another
// method in a file that is not the class's SourceFile. The entry still gets the
// method's own line, not the other method's lower one.
TEST_F(InsertDebugInfoPassTest, coversParameterCheckWithRemappedPositions) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "LFoo;.bar:(Ljava/lang/Object;)V" "Foo.java" 33)
    (invoke-static () "LFoo;.baz:()V")
    (.pos:dbg_1 "LFoo;.helper:()V" "Foo.java" 7)
    (invoke-static () "LFoo;.baz:()V")
    (return-void)
  )",
                                             "SourceFile"),
                  "Foo.java",
                  33);
}

// An input ProGuard map renames the positions of an obfuscated method to its
// original name, and the frames ProGuard inlined into it become positions
// whose parent is the call site. No position carries the method's current
// name; the entry still gets its outermost line, not the inlined helper's.
TEST_F(InsertDebugInfoPassTest, coversParameterCheckWithRenamedPositions) {
  expect_own_line(run_and_get_entry_position(R"(
    (.pos:dbg_0 "Lcom/Orig;.original:(Ljava/lang/Object;)V" "Orig.java" 33)
    (.pos:dbg_1 "Lcom/Helper;.helper:()V" "Helper.java" 5 dbg_0)
    (invoke-static () "LFoo;.baz:()V")
    (return-void)
  )",
                                             "SourceFile"),
                  "Orig.java",
                  33,
                  "Lcom/Orig;.original:(Ljava/lang/Object;)V");
}

// A method without any line number gets the placeholder position, and a debug
// item to carry it into the output.
TEST_F(InsertDebugInfoPassTest, coversMethodWithoutDebugInfo) {
  auto* cls = make_class("(return-void)");
  run_pass(cls);
  expect_own_line(get_entry_position(cls), "UnknownSource", 0);
  EXPECT_NE(cls->get_dmethods().front()->get_code()->get_debug_item(), nullptr);
}

// A debug item can name parameters and locals without any position, e.g. in a
// dex that `StripDebugInfoPass` wrote with `drop_line_numbers` while keeping
// local variables. The method gets the placeholder position and keeps its
// debug item and its local-variable entries.
TEST_F(InsertDebugInfoPassTest, coversMethodWithLocalsButNoPositions) {
  auto* cls = make_class(R"(
    (.dbg DBG_START_LOCAL 0 "p" "Ljava/lang/Object;")
    (return-void)
  )");
  auto* code = cls->get_dmethods().front()->get_code();
  code->set_debug_item(std::make_unique<DexDebugItem>());
  const auto* debug_item = code->get_debug_item();
  run_pass(cls);

  EXPECT_EQ(code->get_debug_item(), debug_item);
  expect_own_line(get_entry_position(cls), "UnknownSource", 0);
  size_t num_locals = 0;
  for (const auto* block : code->cfg().blocks()) {
    for (const auto& mie : *block) {
      if (mie.type == MFLOW_DEBUG && mie.dbgop->opcode() == DBG_START_LOCAL) {
        ++num_locals;
      }
    }
  }
  EXPECT_EQ(num_locals, 1);
}
