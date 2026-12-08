/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Round-trips the generated dex 038/039 method handle matrix through Redex.
// MethodHandleMatrixGenerator writes, with dexlib2 and independently of Redex,
// one program per dex version, method handle kind, call encoding (fixed or
// range) and bootstrap argument layout, and beside it the program's
// dynamic-invoke operands as dexlib2 reads them back. For each program this
// test checks that the input really is the dex version and really holds the
// instructions of its case, that Redex reads the same operands as dexlib2,
// and that they survive type checking, register allocation, lowering, writing
// and reading back.

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include <boost/filesystem/directory.hpp>
#include <boost/filesystem/path.hpp>

#include "Debug.h"
#include "DexAnnotation.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "DexFileTestHelper.h"
#include "DexLoader.h"
#include "DexMethodHandle.h"
#include "DexOpcode.h"
#include "DexSignaturePolymorphicRef.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RegAllocLoweringTestHelper.h"
#include "Show.h"
#include "Walkers.h"

namespace {

// Indexed by MethodHandleType; the generator uses the same names.
constexpr std::array<std::string_view, 9> kKindNames = {
    "static_put",         "static_get",    "instance_put",
    "instance_get",       "invoke_static", "invoke_instance",
    "invoke_constructor", "invoke_direct", "invoke_interface",
};
constexpr std::array<std::string_view, 3> kLayoutNames = {"plain", "wide",
                                                          "constants"};

struct MatrixCase {
  int version;
  size_t kind;
  bool range;
  size_t layout;

  std::string name() const {
    return "dex0" + std::to_string(version) + "_" +
           std::string(kKindNames[kind]) + "_" + (range ? "range" : "fixed") +
           "_" + std::string(kLayoutNames[layout]);
  }
};

// Names the case in gtest's failure messages.
void PrintTo(const MatrixCase& c, std::ostream* os) { *os << c.name(); }

std::vector<MatrixCase> all_cases() {
  std::vector<MatrixCase> cases;
  for (int version : {38, 39}) {
    for (size_t kind = 0; kind < kKindNames.size(); ++kind) {
      for (bool range : {false, true}) {
        for (size_t layout = 0; layout < kLayoutNames.size(); ++layout) {
          cases.push_back({version, kind, range, layout});
        }
      }
    }
  }
  return cases;
}

std::string matrix_path(const MatrixCase& c, std::string_view extension) {
  return get_env("matrix") + "/" + c.name() + std::string(extension);
}

std::vector<std::string> read_lines(const std::string& path) {
  std::ifstream in(path);
  EXPECT_TRUE(in.good()) << "cannot read " << path;
  std::vector<std::string> lines;
  for (std::string line; std::getline(in, line);) {
    lines.push_back(line);
  }
  return lines;
}

// The rest of this namespace prints what Redex reads in the format of the
// generator's `describe`, which writes protos, methods and fields as `show`
// does.

std::string describe_handle(const DexMethodHandle* handle) {
  auto kind = static_cast<size_t>(handle->type());
  always_assert_log(kind < kKindNames.size(), "method handle type %zu", kind);
  return std::string(kKindNames[kind]) + ":" +
         (DexMethodHandle::isInvokeType(handle->type())
              ? show(handle->methodref())
              : show(handle->fieldref()));
}

std::string describe_value(const DexEncodedValue& value) {
  switch (value.evtype()) {
  case DEVT_INT:
  case DEVT_LONG:
    return std::string(value.evtype() == DEVT_INT ? "int:" : "long:") +
           std::to_string(static_cast<int64_t>(value.value()));
  case DEVT_DOUBLE: {
    std::ostringstream text;
    text << "double:0x" << std::hex << value.value();
    return text.str();
  }
  case DEVT_STRING:
    return "string:" +
           std::string(dynamic_cast<const DexEncodedValueString&>(value)
                           .string()
                           ->str());
  case DEVT_TYPE:
    return "type:" +
           show(dynamic_cast<const DexEncodedValueType&>(value).type());
  case DEVT_METHOD_TYPE:
    return "method-type:" +
           show(dynamic_cast<const DexEncodedValueMethodType&>(value).proto());
  case DEVT_METHOD_HANDLE:
    return "method-handle:" +
           describe_handle(
               dynamic_cast<const DexEncodedValueMethodHandle&>(value)
                   .methodhandle());
  case DEVT_BYTE:
  case DEVT_SHORT:
  case DEVT_CHAR:
  case DEVT_FLOAT:
  case DEVT_FIELD:
  case DEVT_METHOD:
  case DEVT_ENUM:
  case DEVT_ARRAY:
  case DEVT_ANNOTATION:
  case DEVT_NULL:
  case DEVT_BOOLEAN:
    return "unexpected encoded value " + value.show();
  }
  not_reached();
}

std::optional<std::string> describe_instruction(const IRInstruction* insn) {
  switch (opcode::ref(insn->opcode())) {
  case opcode::Ref::None:
  case opcode::Ref::Literal:
  case opcode::Ref::String:
  case opcode::Ref::Type:
  case opcode::Ref::Field:
  case opcode::Ref::Method:
  case opcode::Ref::Data:
    return std::nullopt;
  case opcode::Ref::CallSite: {
    const auto* site = insn->get_callsite();
    std::string args;
    for (const auto& arg : site->args()) {
      args += (args.empty() ? "" : ", ") + describe_value(*arg);
    }
    return "invoke-custom bootstrap=" + describe_handle(site->method_handle()) +
           " name=" + std::string(site->method_name()->str()) +
           " type=" + show(site->method_type()) + " args=[" + args + "]";
  }
  case opcode::Ref::SignaturePolymorphic: {
    const auto* ref = insn->get_signature_polymorphic();
    return "invoke-polymorphic " + show(ref->method()) + " " +
           show(ref->callsite_proto());
  }
  case opcode::Ref::MethodHandle:
    return "const-method-handle " + describe_handle(insn->get_methodhandle());
  case opcode::Ref::Proto:
    return "const-method-type " + show(insn->get_proto());
  }
  not_reached();
}

// The dynamic-invoke operands of every method of `classes`, one line per
// instruction, sorted.
std::vector<std::string> describe_dynamic_invokes(const DexClasses& classes) {
  std::vector<std::string> lines;
  walk::opcodes(classes, [&](DexMethod* method, IRInstruction* insn) {
    if (auto text = describe_instruction(insn)) {
      lines.push_back(show(method) + " " + *text);
    }
  });
  std::sort(lines.begin(), lines.end());
  return lines;
}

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

class MethodHandleMatrixTest : public RedexTest,
                               public testing::WithParamInterface<MatrixCase> {
 protected:
  void reset_context() {
    delete g_redex;
    g_redex = new RedexContext();
  }
};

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
                         [](const testing::TestParamInfo<MatrixCase>& info) {
                           return info.param.name();
                         });

} // namespace
