/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexTest.h"
#include "ResolveAbsentClassLookups.h"
#include "ScopeHelper.h"
#include "Show.h"
#include "TypeUtil.h"

namespace {

const std::vector<std::string> kPrefixes = {"Lkotlinx/coroutines/test/"};

// Exercises L31: the lookups resolved here are of classes missing from the
// input under `kPrefixes`.
class ResolveAbsentClassLookupsTest : public RedexTest {
 protected:
  // Runs the transformation on `code_str` and checks the result against
  // `expected_str`, both normalized by building and clearing a CFG.
  void check(const std::string& code_str,
             const std::string& expected_str,
             size_t expected_to_handler,
             size_t expected_to_throw,
             const std::vector<std::string>& prefixes = kPrefixes) {
    auto code = assembler::ircode_from_string(code_str);
    code->build_cfg();
    auto stats =
        ResolveAbsentClassLookupsPass::process_for_code(code->cfg(), prefixes);
    code->clear_cfg();

    auto expected = assembler::ircode_from_string(expected_str);
    expected->build_cfg();
    expected->clear_cfg();

    EXPECT_CODE_EQ(code.get(), expected.get());
    EXPECT_EQ(stats.lookups_resolved_to_handler, expected_to_handler);
    EXPECT_EQ(stats.lookups_resolved_to_throw, expected_to_throw);
  }

  void check_unchanged(const std::string& code_str,
                       const std::vector<std::string>& prefixes = kPrefixes) {
    check(code_str, code_str, 0, 0, prefixes);
  }
};

// The shape of kotlinx.coroutines' FastServiceLoader probe after kotlinc and
// D8: the handler stores null and joins the normal path, with no
// move-exception.
const std::string kProbeWithHandlerWithoutMoveException = R"(
  (
    (load-param-object v4)
    (const-string "kotlinx.coroutines.test.internal.TestMainDispatcherFactory")
    (move-result-pseudo-object v1)
    (const v2 1)
    (.try_start a)
    (invoke-static (v1 v2 v4) "Ljava/lang/Class;.forName:(Ljava/lang/String;ZLjava/lang/ClassLoader;)Ljava/lang/Class;")
    (move-result-object v0)
    (invoke-virtual (v0) "Ljava/lang/Class;.getName:()Ljava/lang/String;")
    (move-result-object v0)
    (.try_end a)
    (:join)
    (return-object v0)

    (:catch)
    (.catch (a) "Ljava/lang/ClassNotFoundException;")
    (const v0 0)
    (goto :join)
  )
)";

const std::string kProbeResolvedToHandler = R"(
  (
    (load-param-object v4)
    (const-string "kotlinx.coroutines.test.internal.TestMainDispatcherFactory")
    (move-result-pseudo-object v1)
    (const v2 1)
    (const v0 0)
    (return-object v0)
  )
)";

} // namespace

TEST_F(ResolveAbsentClassLookupsTest, jumpsToHandlerWithoutMoveException) {
  check(kProbeWithHandlerWithoutMoveException, kProbeResolvedToHandler, 1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest,
       jumpsToHandlerAndDropsUnusedMoveException) {
  check(R"(
    (
      (load-param-object v4)
      (const-string "kotlinx.coroutines.test.internal.TestMainDispatcherFactory")
      (move-result-pseudo-object v1)
      (const v2 1)
      (.try_start a)
      (invoke-static (v1 v2 v4) "Ljava/lang/Class;.forName:(Ljava/lang/String;ZLjava/lang/ClassLoader;)Ljava/lang/Class;")
      (move-result-object v0)
      (invoke-virtual (v0) "Ljava/lang/Class;.getName:()Ljava/lang/String;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (move-exception v5)
      (const v0 0)
      (goto :join)
    )
  )",
        kProbeResolvedToHandler, 1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest,
       jumpsToHandlerThatAnEarlierThrowingInstructionKeeps) {
  // As in FastServiceLoader, the class loader argument is computed inside the
  // try region, so the handler stays reachable through the throw edge of
  // `getClassLoader()` as well as through the jump.
  check(R"(
    (
      (load-param-object v4)
      (const-string "kotlinx.coroutines.test.internal.TestMainDispatcherFactory")
      (move-result-pseudo-object v1)
      (const v2 1)
      (.try_start a)
      (invoke-virtual (v4) "Ljava/lang/Class;.getClassLoader:()Ljava/lang/ClassLoader;")
      (move-result-object v3)
      (invoke-static (v1 v2 v3) "Ljava/lang/Class;.forName:(Ljava/lang/String;ZLjava/lang/ClassLoader;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (load-param-object v4)
      (const-string "kotlinx.coroutines.test.internal.TestMainDispatcherFactory")
      (move-result-pseudo-object v1)
      (const v2 1)
      (.try_start a)
      (invoke-virtual (v4) "Ljava/lang/Class;.getClassLoader:()Ljava/lang/ClassLoader;")
      (move-result-object v3)
      (.try_end a)
      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, jumpsToHandlerFromTwoLookupsInOneTry) {
  // The jump that replaces the first lookup leaves the second one in a block
  // that nothing reaches; the pass still rewrites and counts it before it
  // removes that block.
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.A")
      (move-result-pseudo-object v1)
      (const-string "kotlinx.coroutines.test.B")
      (move-result-pseudo-object v2)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (invoke-static (v2) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.A")
      (move-result-pseudo-object v1)
      (const-string "kotlinx.coroutines.test.B")
      (move-result-pseudo-object v2)
      (const v0 0)
      (return-object v0)
    )
  )",
        2, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, jumpsToFirstHandlerThatCatchesIt) {
  // A RuntimeException handler does not catch a ClassNotFoundException; the
  // Exception handler after it does.
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:runtime)
      (.catch (a b) "Ljava/lang/RuntimeException;")
      (const-string "runtime")
      (move-result-pseudo-object v0)
      (goto :join)

      (:exception)
      (.catch (b) "Ljava/lang/Exception;")
      (const-string "exception")
      (move-result-pseudo-object v0)
      (goto :join)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (const-string "exception")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, jumpsToCatchAllHandler) {
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:all)
      (.catch (a))
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (const v0 0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, throwsWhenHandlerReadsException) {
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (move-exception v2)
      (return-object v2)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (.try_start a)
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v3)
      (new-instance "Ljava/lang/ClassNotFoundException;")
      (move-result-pseudo-object v4)
      (invoke-direct (v4 v3) "Ljava/lang/ClassNotFoundException;.<init>:(Ljava/lang/String;)V")
      (throw v4)
      (.try_end a)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (move-exception v2)
      (return-object v2)
    )
  )",
        0, 1);
}

TEST_F(ResolveAbsentClassLookupsTest, throwsWhenNothingCatchesIt) {
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (return-object v0)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v2)
      (new-instance "Ljava/lang/ClassNotFoundException;")
      (move-result-pseudo-object v3)
      (invoke-direct (v3 v2) "Ljava/lang/ClassNotFoundException;.<init>:(Ljava/lang/String;)V")
      (throw v3)
    )
  )",
        0, 1);
}

TEST_F(ResolveAbsentClassLookupsTest, followsMovesOfTheName) {
  check(R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (move-object v2 v1)
      (.try_start a)
      (invoke-static (v2) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (move-object v2 v1)
      (const v0 0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupOfClassInScope) {
  create_class(
      DexType::make_type(
          "Lkotlinx/coroutines/test/internal/TestMainDispatcherFactory;"),
      type::java_lang_Object(), {}, ACC_PUBLIC);
  check_unchanged(kProbeWithHandlerWithoutMoveException);
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupOutsidePrefixes) {
  check_unchanged(kProbeWithHandlerWithoutMoveException,
                  {"Lkotlinx/coroutines/debug/"});
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupWithoutPrefixes) {
  check_unchanged(kProbeWithHandlerWithoutMoveException, {});
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupOfNonConstantName) {
  check_unchanged(R"(
    (
      (load-param-object v1)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )");
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupOfEitherOfTwoNames) {
  check_unchanged(R"(
    (
      (load-param v2)
      (if-eqz v2 :other)
      (const-string "kotlinx.coroutines.test.Probe")
      (move-result-pseudo-object v1)
      (:lookup)
      (.try_start a)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:other)
      (const-string "kotlinx.coroutines.test.Other")
      (move-result-pseudo-object v1)
      (goto :lookup)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )");
}

TEST_F(ResolveAbsentClassLookupsTest, keepsLookupOfArrayName) {
  check_unchanged(R"(
    (
      (const-string "[Lkotlinx.coroutines.test.Probe;")
      (move-result-pseudo-object v1)
      (invoke-static (v1) "Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class;")
      (move-result-object v0)
      (return-object v0)
    )
  )");
}

TEST_F(ResolveAbsentClassLookupsTest, constClassJumpsToNoClassDefFoundHandler) {
  check(R"(
    (
      (.try_start a)
      (const-class "Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/NoClassDefFoundError;")
      (move-exception v1)
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (const v0 0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest, constClassJumpsToErrorHandler) {
  check(R"(
    (
      (.try_start a)
      (const-class "Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:not_found)
      (.catch (a b) "Ljava/lang/ClassNotFoundException;")
      (const-string "not found")
      (move-result-pseudo-object v0)
      (goto :join)

      (:error)
      (.catch (b) "Ljava/lang/Error;")
      (const-string "error")
      (move-result-pseudo-object v0)
      (goto :join)
    )
  )",
        R"(
    (
      (const-string "error")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )",
        1, 0);
}

TEST_F(ResolveAbsentClassLookupsTest,
       constClassThrowsPastClassNotFoundHandler) {
  // A ClassNotFoundException handler does not catch the NoClassDefFoundError.
  check(R"(
    (
      (.try_start a)
      (const-class "Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v0)
      (.try_end a)
      (:join)
      (return-object v0)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (goto :join)
    )
  )",
        R"(
    (
      (.try_start a)
      (const-string "Failed resolution of: Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v1)
      (new-instance "Ljava/lang/NoClassDefFoundError;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2 v1) "Ljava/lang/NoClassDefFoundError;.<init>:(Ljava/lang/String;)V")
      (throw v2)
      (.try_end a)

      (:catch)
      (.catch (a) "Ljava/lang/ClassNotFoundException;")
      (const v0 0)
      (return-object v0)
    )
  )",
        0, 1);
}

TEST_F(ResolveAbsentClassLookupsTest, keepsConstClassOfClassInScope) {
  create_class(DexType::make_type("Lkotlinx/coroutines/test/Probe;"),
               type::java_lang_Object(), {}, ACC_PUBLIC);
  check_unchanged(R"(
    (
      (const-class "Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
}

TEST_F(ResolveAbsentClassLookupsTest, keepsConstClassOutsidePrefixes) {
  check_unchanged(R"(
    (
      (const-class "Lkotlinx/coroutines/debug/Probe;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
}

TEST_F(ResolveAbsentClassLookupsTest, keepsConstClassOfArray) {
  check_unchanged(R"(
    (
      (const-class "[Lkotlinx/coroutines/test/Probe;")
      (move-result-pseudo-object v0)
      (return-object v0)
    )
  )");
}
