/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <functional>
#include <gtest/gtest.h>
#include <string_view>

#include "DexClass.h"
#include "DexInstruction.h"
#include "DexLoader.h"
#include "DexVersion.h"
#include "IRCode.h"
#define IS_REDEX_TEST_LIBRARY
#include "RedexTest.h"
#include "RedexTestUtils.h"
#undef IS_REDEX_TEST_LIBRARY

using ResourceFiles = std::unordered_map<std::string, std::string>;
ResourceFiles decode_resource_paths(const char* location);

// A copy of `path` in `dir`, which is created on first use and removed with the
// test.
std::string writable_copy(const std::string& path, redex::TempDir& dir);

// The classes of the dex file before Redex (PreVerify) or after it
// (PostVerify). Loading fails if the file's dex version is above
// `kMaxDexVersion`; PreVerify and PostVerify accept only dex 035.
template <int kMaxDexVersion>
struct PreVerifyUpTo : public RedexTest {
  // Declared before `classes`, whose initializer sets it.
  int dex_version{0};
  DexClasses classes;
  ResourceFiles resources;
  PreVerifyUpTo()
      : classes(load_classes_from_dex(
            DexLocation::make_location("", std::getenv("dex_pre")),
            /*stats=*/nullptr,
            &dex_version,
            /* balloon */ false,
            /* throw_on_balloon_error */ true,
            /* support_dex_version */ kMaxDexVersion)),
        resources(
            decode_resource_paths(std::getenv("extracted_resources_pre"))) {}

  // `resources.at(name)`, copied where it may be written: the extracted
  // resources are build outputs, which buck keeps read-only, and
  // `ResourcesArscFile` maps its file read-write.
  std::string writable_resource(const std::string& name) {
    return writable_copy(resources.at(name), m_writable_resources);
  }
  redex::TempDir m_writable_resources;
};

using PreVerify = PreVerifyUpTo<dex_version::kBaseline>;

template <int kMaxDexVersion>
struct PostVerifyUpTo : public RedexTest {
  // Declared before `classes`, whose initializer sets it.
  int dex_version{0};
  DexClasses classes;
  ResourceFiles resources;
  PostVerifyUpTo()
      : classes(load_classes_from_dex(
            DexLocation::make_location("", std::getenv("dex_post")),
            /*stats=*/nullptr,
            &dex_version,
            /* balloon */ false,
            /* throw_on_balloon_error */ true,
            /* support_dex_version */ kMaxDexVersion)),
        resources(
            decode_resource_paths(std::getenv("extracted_resources_post"))) {}

  // `resources.at(name)`, copied where it may be written: the extracted
  // resources are build outputs, which buck keeps read-only, and
  // `ResourcesArscFile` maps its file read-write.
  std::string writable_resource(const std::string& name) {
    return writable_copy(resources.at(name), m_writable_resources);
  }
  redex::TempDir m_writable_resources;
};

using PostVerify = PostVerifyUpTo<dex_version::kBaseline>;

// \returns -1 if no class with \name is found. Otherwise, \returns the the
// class's idx in \classes list.
int find_class_idx(const DexClasses& classes, std::string_view name);

DexClass* find_class_named(const DexClasses& classes, std::string_view name);
DexClass* find_class_named(const DexClasses& classes,
                           const std::function<bool(const char*)>& matcher);
DexField* find_ifield_named(const DexClass& cls, std::string_view name);
DexField* find_sfield_named(const DexClass& cls, std::string_view name);
DexField* find_field_named(const DexClass& cls, std::string_view name);
DexMethod* find_vmethod_named(const DexClass& cls, std::string_view name);
DexMethod* find_vmethod(const DexClass& cls,
                        std::string_view name,
                        const DexProto* proto);
DexMethod* find_dmethod_named(const DexClass& cls, std::string_view name);
DexMethod* find_method_named(const DexClass& cls, std::string_view name);
/* Find the first invoke instruction that calls a particular method name */
DexOpcodeMethod* find_invoke(const DexMethod* m,
                             DexOpcode opcode,
                             std::string_view mname,
                             DexType* receiver = nullptr);
DexOpcodeMethod* find_invoke(std::vector<DexInstruction*>::iterator begin,
                             std::vector<DexInstruction*>::iterator end,
                             DexOpcode opcode,
                             std::string_view target_mname,
                             DexType* receiver = nullptr);
DexInstruction* find_instruction(DexMethod* m, DexOpcode opcode);

/* Find the number of invoke instructions that calls a particular method name */
size_t find_num_invoke(const DexMethod* m,
                       DexOpcode opcode,
                       std::string_view target_mname,
                       DexType* receiver = nullptr);

void verify_class_merged(const DexClass* cls, size_t num_dmethods = 0);

// A quick helper to dump CFGs before/after verify
//
// How to use:
//  REDEX_INSTRUMENT_TEST_BASE_FILENAME="test.txt"
//  buck test //foo/test/instr:basic_block_tracing_verify
//
// You will see "before_test.txt" and "after_test.txt".
void dump_cfgs(bool is_prev_verify,
               const DexClass* cls,
               const std::function<bool(const DexMethod*)>& filter);

// Remove positions to make asserts easier to write with IRAssembler.
std::string stringify_for_comparision(DexMethod* method);
