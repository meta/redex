/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Round-trips the programs of the generated dex 038/039 method handle matrix
// (MethodHandleMatrixTestHelper.h) through Redex. For each program this test
// checks that the input really is the dex version and really holds the
// instructions of its case, that Redex reads the same operands as dexlib2,
// and that they survive type checking, register allocation, lowering, writing
// and reading back.

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include <boost/filesystem/directory.hpp>
#include <boost/filesystem/path.hpp>

#include "DexClass.h"
#include "DexFileTestHelper.h"
#include "DexLoader.h"
#include "DexOpcode.h"
#include "IRCode.h"
#include "MethodHandleMatrixTestHelper.h"
#include "RedexTestUtils.h"
#include "RegAllocLoweringTestHelper.h"
#include "Show.h"
#include "Walkers.h"

namespace {

class MethodHandleMatrixTest : public MethodHandleMatrixFixture {};

// How often each dex 038/039 opcode occurs in `classes`, by opcode name.
std::map<std::string, size_t> count_dynamic_dex_opcodes(
    const DexClasses& classes) {
  constexpr std::array kDynamicOpcodes = {
      DOPCODE_INVOKE_CUSTOM,       DOPCODE_INVOKE_CUSTOM_RANGE,
      DOPCODE_INVOKE_POLYMORPHIC,  DOPCODE_INVOKE_POLYMORPHIC_RANGE,
      DOPCODE_CONST_METHOD_HANDLE, DOPCODE_CONST_METHOD_TYPE,
  };
  std::map<std::string, size_t> counts;
  for (const auto& [op, count] : redex::count_dex_opcodes(classes)) {
    if (std::find(kDynamicOpcodes.begin(), kDynamicOpcodes.end(), op) !=
        kDynamicOpcodes.end()) {
      counts[show(op)] = count;
    }
  }
  return counts;
}

TEST(MethodHandleMatrix, GeneratorWritesExactlyTheTestedCases) {
  std::set<std::string> expected;
  for (const auto& c : all_cases()) {
    expected.insert(c.name() + ".dex");
    expected.insert(c.name() + ".expected");
  }
  std::set<std::string> written;
  for (const auto& entry :
       boost::filesystem::directory_iterator(get_env("matrix"))) {
    written.insert(entry.path().filename().string());
  }
  EXPECT_EQ(written, expected);
  EXPECT_EQ(expected.size(), 2u * 108u);
}

// The input is a dex file of the case's version, its instructions are those
// of the case in the case's encoding, Redex reads the operands dexlib2 wrote,
// and IRTypeChecker accepts every method before and after register
// allocation. After lowering, writing and reading back, the operands are
// still the same, and still type check.
TEST_P(MethodHandleMatrixTest, RoundTripsThroughIR) {
  const auto& c = GetParam();
  const auto input = matrix_path(c, ".dex");
  const auto expected = read_lines(matrix_path(c, ".expected"));

  // dexlib2's view must hold the case: every call site and constant of main,
  // and a call site whose method handle has the case's kind.
  const std::string main = "Lfixture/Main;.main:([Ljava/lang/String;)V ";
  std::map<std::string, size_t> instructions{{"invoke-custom", 2}};
  if (c.version >= 39) {
    instructions["invoke-polymorphic"] = 1;
    instructions["const-method-handle"] = 1;
    instructions["const-method-type"] = 1;
  }
  std::map<std::string, size_t> expected_instructions;
  for (const auto& line : expected) {
    ASSERT_THAT(line, testing::StartsWith(main));
    auto op = line.substr(main.size());
    ++expected_instructions[op.substr(0, op.find(' '))];
  }
  ASSERT_EQ(expected_instructions, instructions)
      << "the input lacks instructions of its case";
  const auto kind_call = std::find_if(
      expected.begin(), expected.end(), [&](const std::string& line) {
        return line.find(" name=kindCall ") != std::string::npos;
      });
  ASSERT_NE(kind_call, expected.end());
  EXPECT_THAT(*kind_call,
              testing::StartsWith(main + "invoke-custom bootstrap="));
  EXPECT_THAT(*kind_call,
              testing::HasSubstr("args=[method-handle:" +
                                 std::string(kKindNames[c.kind]) + ":"));
  // Both call sites pass their bootstrap method the target's method handle and
  // the seed, then the arguments of the case's layout.
  constexpr std::array<std::string_view, 3> kLayoutArguments = {
      "method-handle int",
      "method-handle int long double string",
      "method-handle int type method-type string",
  };
  for (const auto& line : expected) {
    const auto begin = line.find(" args=[");
    if (begin == std::string::npos) {
      continue;
    }
    std::istringstream arguments(
        line.substr(begin + 7, line.size() - (begin + 7) - 1));
    std::string kinds;
    for (std::string argument; std::getline(arguments, argument, ',');) {
      argument.erase(0, argument.find_first_not_of(' '));
      kinds +=
          (kinds.empty() ? "" : " ") + argument.substr(0, argument.find(':'));
    }
    EXPECT_EQ(kinds, kLayoutArguments[c.layout]) << line;
  }

  int input_version = 0;
  auto classes = load_classes_from_dex(
      DexLocation::make_location("dex", input), /* stats */ nullptr,
      &input_version, /* balloon */ false, /* throw_on_balloon_error */ true,
      /* support_dex_version */ 39);
  ASSERT_EQ(input_version, c.version);
  std::map<std::string, size_t> opcodes{
      {show(c.range ? DOPCODE_INVOKE_CUSTOM_RANGE : DOPCODE_INVOKE_CUSTOM), 2}};
  if (c.version >= 39) {
    opcodes[show(c.range ? DOPCODE_INVOKE_POLYMORPHIC_RANGE
                         : DOPCODE_INVOKE_POLYMORPHIC)] = 1;
    opcodes[show(DOPCODE_CONST_METHOD_HANDLE)] = 1;
    opcodes[show(DOPCODE_CONST_METHOD_TYPE)] = 1;
  }
  ASSERT_EQ(count_dynamic_dex_opcodes(classes), opcodes)
      << "the input lacks instructions of its case in its encoding";

  balloon_for_test(classes);
  EXPECT_EQ(describe_dynamic_invokes(classes), expected) << "as read";

  {
    SCOPED_TRACE("as read, then after register allocation");
    expect_type_correct_through_register_allocation(classes);
  }
  EXPECT_EQ(describe_dynamic_invokes(classes), expected)
      << "after register allocation";

  auto tmpdir = redex::make_tmp_dir("method_handle_matrix_%%%%%%%%");
  const auto output =
      write_dex_file(std::move(classes), tmpdir.path, c.version);

  reset_context();
  const auto reloaded = load_dex_file(output, c.version);
  EXPECT_EQ(describe_dynamic_invokes(reloaded), expected) << "read back";
  SCOPED_TRACE("read back");
  walk::code(reloaded,
             [](DexMethod* method, IRCode&) { expect_type_correct(method); });
}

INSTANTIATE_TEST_SUITE_P(Matrix,
                         MethodHandleMatrixTest,
                         testing::ValuesIn(all_cases()),
                         matrix_case_test_name);

} // namespace
