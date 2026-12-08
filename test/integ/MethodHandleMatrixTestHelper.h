/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// The generated dex 038/039 method handle matrix, and what the tests on it
// share. MethodHandleMatrixGenerator writes the programs with dexlib2,
// independently of Redex: one per dex version, method handle kind, call
// encoding (fixed or range) and bootstrap argument layout. Beside each program
// it writes a `.expected` file listing the operands of its invoke-custom,
// invoke-polymorphic, const-method-handle and const-method-type instructions
// as dexlib2 reads them back. Both go into the directory that the environment
// variable `matrix` names.

#pragma once

#include <algorithm>
#include <array>
#include <fstream>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include <gtest/gtest.h>

#include "Debug.h"
#include "DexAnnotation.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "DexMethodHandle.h"
#include "DexSignaturePolymorphicRef.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "Show.h"
#include "Walkers.h"

// Indexed by MethodHandleType; the generator uses the same names.
inline constexpr std::array<std::string_view, 9> kKindNames = {
    "static_put",         "static_get",    "instance_put",
    "instance_get",       "invoke_static", "invoke_instance",
    "invoke_constructor", "invoke_direct", "invoke_interface",
};
inline constexpr std::array<std::string_view, 3> kLayoutNames = {
    "plain", "wide", "constants"};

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
inline void PrintTo(const MatrixCase& c, std::ostream* os) { *os << c.name(); }

inline std::vector<MatrixCase> all_cases() {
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

inline std::string matrix_path(const MatrixCase& c,
                               std::string_view extension) {
  return get_env("matrix") + "/" + c.name() + std::string(extension);
}

inline std::vector<std::string> read_lines(const std::string& path) {
  std::ifstream in(path);
  EXPECT_TRUE(in.good()) << "cannot read " << path;
  std::vector<std::string> lines;
  for (std::string line; std::getline(in, line);) {
    lines.push_back(line);
  }
  return lines;
}

// The describe_* functions below print what Redex reads in the format of the
// generator's `describe`, which writes protos, methods and fields as `show`
// does.

inline std::string describe_handle(const DexMethodHandle* handle) {
  auto kind = static_cast<size_t>(handle->type());
  always_assert_log(kind < kKindNames.size(), "method handle type %zu", kind);
  return std::string(kKindNames[kind]) + ":" +
         (DexMethodHandle::isInvokeType(handle->type())
              ? show(handle->methodref())
              : show(handle->fieldref()));
}

inline std::string describe_value(const DexEncodedValue& value) {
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

inline std::optional<std::string> describe_instruction(
    const IRInstruction* insn) {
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
inline std::vector<std::string> describe_dynamic_invokes(
    const DexClasses& classes) {
  std::vector<std::string> lines;
  walk::opcodes(classes, [&](DexMethod* method, IRInstruction* insn) {
    if (auto text = describe_instruction(insn)) {
      lines.push_back(show(method) + " " + *text);
    }
  });
  std::sort(lines.begin(), lines.end());
  return lines;
}

// Names each test after its case.
inline std::string matrix_case_test_name(
    const testing::TestParamInfo<MatrixCase>& info) {
  return info.param.name();
}

// Base fixture of the tests that run once per case.
class MethodHandleMatrixFixture
    : public RedexTest,
      public testing::WithParamInterface<MatrixCase> {
 protected:
  void reset_context() {
    delete g_redex;
    g_redex = new RedexContext();
  }
};
