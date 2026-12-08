/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

#include "DexCallSite.h"
#include "DexClass.h"
#include "DexFileTestHelper.h"
#include "DexMethodHandle.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodUtil.h"
#include "RedexContext.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RegAllocLoweringTestHelper.h"
#include "Sha1.h"
#include "Show.h"
#include "Walkers.h"

namespace {

// The SHA-1 of the `classes.dex` of `core-libart.jar` in the public Android 14
// SDK emulator image x86_64-34_r04 (build UE1A.230829.036.A1).
constexpr const char* kCoreLibartSha1 =
    "f02b78f775e97d5b87722831a29672df6cd89c19";

std::string sha1_of_file(const std::string& path) {
  std::ifstream in(path, std::ios::binary);
  Sha1Context context;
  sha1_init(&context);
  std::array<char, 1 << 16> chunk{};
  while (in.read(chunk.data(), chunk.size()) || in.gcount() > 0) {
    sha1_update(&context, reinterpret_cast<const unsigned char*>(chunk.data()),
                static_cast<unsigned int>(in.gcount()));
  }
  std::array<unsigned char, 20> digest{};
  sha1_final(digest.data(), &context);
  std::ostringstream hex;
  for (const auto byte : digest) {
    hex << std::hex << std::setw(2) << std::setfill('0')
        << static_cast<unsigned>(byte);
  }
  return hex.str();
}

// The pool entry that `insn` names -- a string, type, field, method, call site,
// method handle or prototype, or for `invoke-polymorphic` the method and the
// call-site prototype -- or nothing.
std::optional<std::string> show_pool_reference(const IRInstruction* insn) {
  switch (opcode::ref(insn->opcode())) {
  case opcode::Ref::None:
  case opcode::Ref::Literal:
  case opcode::Ref::Data:
    return std::nullopt;
  case opcode::Ref::String:
    return show(insn->get_string());
  case opcode::Ref::Type:
    return show(insn->get_type());
  case opcode::Ref::Field:
    return show(insn->get_field());
  case opcode::Ref::Method:
    return show(insn->get_method());
  case opcode::Ref::CallSite: {
    // show() renders a type and a string that spells its descriptor alike, so
    // the encoded value type of each bootstrap argument follows.
    auto text = show(insn->get_callsite());
    for (const auto& arg : insn->get_callsite()->args()) {
      text += " " + std::to_string(arg->evtype());
    }
    return text;
  }
  case opcode::Ref::MethodHandle:
    return show(insn->get_methodhandle());
  case opcode::Ref::Proto:
    return show(insn->get_proto());
  case opcode::Ref::SignaturePolymorphic:
    return show(insn->get_signature_polymorphic()->method()) + ", " +
           show(insn->get_callsite_proto());
  }
  not_reached();
}

// Every method of `classes` and, for each method with code, the pool entries
// its instructions name, one `OPCODE entry` line per instruction, sorted. Call
// sites show their bootstrap method handle, name, method type and decoded
// bootstrap arguments with their types. Register allocation, lowering and block
// layout change registers, moves and instruction order, but not these.
using PoolReferencesByMethod =
    std::map<std::string, std::optional<std::vector<std::string>>>;
PoolReferencesByMethod show_pool_references_by_method(
    const DexClasses& classes) {
  PoolReferencesByMethod result;
  for (const auto* cls : classes) {
    for (const auto* method : cls->get_all_methods()) {
      auto& references = result[show(method)];
      const auto* code = method->get_code();
      if (code == nullptr) {
        continue;
      }
      references.emplace();
      for (const auto& mie : InstructionIterable(code)) {
        if (auto reference = show_pool_reference(mie.insn)) {
          references->push_back(show(mie.insn->opcode()) + " " + *reference);
        }
      }
      std::sort(references->begin(), references->end());
    }
  }
  return result;
}

size_t count_opcode(const DexClasses& classes, IROpcode op) {
  size_t count = 0;
  walk::code(classes, [&](DexMethod*, IRCode& code) {
    count += method::count_opcode_of_types(code, {op});
  });
  return count;
}

// Reports each method that one of `expected` and `actual` lacks, or whose code
// presence or pool references differ, rather than the whole maps.
void expect_same_pool_references(const PoolReferencesByMethod& expected,
                                 const PoolReferencesByMethod& actual) {
  for (const auto& [method, references] : expected) {
    auto it = actual.find(method);
    if (it == actual.end()) {
      ADD_FAILURE() << method << " is missing";
      continue;
    }
    EXPECT_EQ(it->second, references) << method;
  }
  for (const auto& [method, _] : actual) {
    EXPECT_TRUE(expected.contains(method)) << method << " is new";
  }
}

} // namespace

// `core-libart.dex` of Android 14 is dex 039 built by the platform toolchain.
// Two of its methods read a field through `VarHandle.get`, an
// `invoke-polymorphic`, and the `equals`, `hashCode` and `toString` of the
// record `libcore.internal.Java17LanguageFeatures.Point` are `invoke-custom`
// call sites that `ObjectMethods.bootstrap` links, with the record class, its
// component names and method handles that get its fields as bootstrap
// arguments. IRTypeChecker accepts every method before and after register
// allocation, and once the allocated code is lowered, written and read back,
// every method names the same pool entries as before.
class CoreLibartAndroid14Test : public RedexTest {};

TEST_F(CoreLibartAndroid14Test, TypeCheckAllocateWriteAndReadBack) {
  const char* dexfile = std::getenv("dex");
  ASSERT_NE(nullptr, dexfile);
  ASSERT_EQ(sha1_of_file(dexfile), kCoreLibartSha1);

  auto classes = load_dex_file(dexfile, 39);
  ASSERT_FALSE(::testing::Test::HasFailure());
  EXPECT_EQ(count_opcode(classes, OPCODE_INVOKE_POLYMORPHIC), 2u);
  EXPECT_EQ(count_opcode(classes, OPCODE_INVOKE_CUSTOM), 3u);
  const auto before = show_pool_references_by_method(classes);

  expect_type_correct_through_register_allocation(classes);
  auto tmpdir = redex::make_tmp_dir("core_libart_test_%%%%%%%%");
  auto output = write_dex_file(std::move(classes), tmpdir.path, 39);

  delete g_redex;
  g_redex = new RedexContext();
  expect_same_pool_references(
      before, show_pool_references_by_method(load_dex_file(output, 39)));
}
