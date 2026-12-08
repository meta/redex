/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <gtest/gtest.h>
#include <string_view>
#include <vector>

#include "DexClass.h"
#include "DexVersion.h"
#include "VerifyUtil.h"

// MethodHandleExecTest proves something only if the dex code it runs contains
// the instructions and interface methods it tests. d8 desugars or stubs them
// out below their API level, which would leave a passing test that exercises
// nothing.

namespace {

constexpr std::string_view kPackage = "Lcom/facebook/redex/test/instr/";

// The method `method` of the class `cls` of the test package, or nullptr.
DexMethod* find_test_method(const DexClasses& classes,
                            std::string_view cls,
                            std::string_view method) {
  const auto* dex_class =
      find_class_named(classes, std::string(kPackage) + std::string(cls) + ";");
  return dex_class == nullptr ? nullptr : find_method_named(*dex_class, method);
}

// How many instructions with `op` the dex code of `method` contains.
size_t count(const DexMethod* method, DexOpcode op) {
  const auto& insns = method->get_dex_code()->get_instructions();
  return std::count_if(insns.begin(), insns.end(),
                       [&](const auto* insn) { return insn->opcode() == op; });
}

// Expects `classes` to be dex 039, each method of the test to contain the
// instruction it exercises, and the interface Greeter to have code, which its
// implementor and its default method call.
void expect_all_features(int dex_version, const DexClasses& classes) {
  EXPECT_EQ(dex_version, dex_version::kConstMethodHandles);
  struct Use {
    std::string_view cls;
    std::string_view method;
    DexOpcode op;
    size_t count;
  };
  for (const auto& [cls, method, op, n] : std::vector<Use>{
           {"MethodHandleExecTest", "methodHandles", DOPCODE_INVOKE_POLYMORPHIC,
            1},
           {"MethodHandleExecTest", "methodHandles",
            DOPCODE_INVOKE_POLYMORPHIC_RANGE, 1},
           {"MethodHandleExecTest", "varHandles", DOPCODE_INVOKE_POLYMORPHIC,
            1},
           {"MethodHandleExecIndy", "callAdd", DOPCODE_INVOKE_CUSTOM, 1},
           {"MethodHandleExecIndy", "callAdd2", DOPCODE_INVOKE_CUSTOM, 1},
           {"MethodHandleExecIndy", "callConcat", DOPCODE_INVOKE_CUSTOM, 1},
           {"MethodHandleExecIndy", "constHandle", DOPCODE_CONST_METHOD_HANDLE,
            1},
           {"MethodHandleExecIndy", "constVirtualHandle",
            DOPCODE_CONST_METHOD_HANDLE, 1},
           {"MethodHandleExecIndy", "constType", DOPCODE_CONST_METHOD_TYPE, 1},
           {"MethodHandleExecIndy", "constantsAreDistinct",
            DOPCODE_CONST_METHOD_HANDLE, 2},
           {"MethodHandleExecIndy", "constantsAreDistinct",
            DOPCODE_CONST_METHOD_TYPE, 2},
       }) {
    const auto* dex_method = find_test_method(classes, cls, method);
    ASSERT_NE(dex_method, nullptr) << cls << "." << method;
    ASSERT_NE(dex_method->get_dex_code(), nullptr) << cls << "." << method;
    EXPECT_GE(count(dex_method, op), n)
        << cls << "." << method << " lacks " << show(op);
  }
  // Below API 24, d8 moves the code of interface methods to another class and
  // calls it there.
  auto* greeter_type = DexType::get_type(std::string(kPackage) +
                                         "MethodHandleExecTarget$Greeter;");
  ASSERT_NE(greeter_type, nullptr);
  for (const auto* method : {"greet", "suffix"}) {
    const auto* dex_method =
        find_test_method(classes, "MethodHandleExecTarget$Greeter", method);
    ASSERT_NE(dex_method, nullptr) << method;
    ASSERT_NE(dex_method->get_dex_code(), nullptr) << "Greeter." << method;
  }
  const auto* loud_greet =
      find_test_method(classes, "MethodHandleExecTarget$LoudGreeter", "greet");
  ASSERT_NE(loud_greet, nullptr);
  ASSERT_NE(loud_greet->get_dex_code(), nullptr) << "LoudGreeter.greet";
  EXPECT_NE(
      find_invoke(loud_greet, DOPCODE_INVOKE_SUPER, "greet", greeter_type),
      nullptr)
      << "LoudGreeter.greet does not call Greeter.greet with invoke-super";
  EXPECT_NE(find_invoke(find_test_method(
                            classes, "MethodHandleExecTarget$Greeter", "greet"),
                        DOPCODE_INVOKE_STATIC, "suffix", greeter_type),
            nullptr)
      << "Greeter.greet does not call Greeter.suffix with invoke-static";
}

using Dex039PreVerify = PreVerifyUpTo<dex_version::kConstMethodHandles>;
using Dex039PostVerify = PostVerifyUpTo<dex_version::kConstMethodHandles>;

} // namespace

TEST_F(Dex039PreVerify, InputHasDex039Instructions) {
  expect_all_features(dex_version, classes);
}

// Redex's output still contains each of them, so the test ran Redex output that
// uses them.
TEST_F(Dex039PostVerify, OutputKeepsDex039Instructions) {
  expect_all_features(dex_version, classes);
}
