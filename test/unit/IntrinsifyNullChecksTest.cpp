/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <optional>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "IntrinsifyNullChecksPass.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "Show.h"
#include "SourceBlocks.h"
#include "TypeUtil.h"

namespace {

constexpr const char* kNullCheck =
    "Lredex/$NullCheck;.null_check:(Ljava/lang/Object;)V";

// A method `LTest;.name` that calls `getClass()` on its parameter for the null
// check only, with source blocks as InsertSourceBlocksPass puts them; the one
// covering the call has `val` executions and `appear100`. Without `val`, no
// source blocks.
DexMethod* make_caller(const std::string& name,
                       std::optional<float> val,
                       float appear100 = 0) {
  const std::string src = "LTest;." + name + ":(Ljava/lang/Object;)V";
  auto sb = [&](int id) {
    return val ? "(.src_block \"" + src + "\" " + std::to_string(id) + " (" +
                     std::to_string(*val) + " " + std::to_string(appear100) +
                     "))"
               : std::string();
  };
  auto* method = DexMethod::make_method(src)->make_concrete(
      ACC_PUBLIC | ACC_STATIC, false);
  method->set_code(assembler::ircode_from_string(
      "((load-param-object v0)" + sb(0) +
      "(invoke-virtual (v0) \"Ljava/lang/Object;.getClass:()Ljava/lang/"
      "Class;\")" +
      sb(1) + "(return-void))"));
  method->set_deobfuscated_name(show(method));
  return method;
}

class IntrinsifyNullChecksTest : public RedexTest {
 public:
  // Runs the pass over a class holding `methods`, and returns the null-check
  // method it created.
  DexMethod* run_pass(const std::vector<DexMethod*>& methods) {
    create_object_class();
    DexMethod::make_method("Ljava/lang/Object;.getClass:()Ljava/lang/Class;");

    ClassCreator creator(DexType::make_type("LTest;"));
    creator.set_super(type::java_lang_Object());
    for (auto* method : methods) {
      creator.add_method(method);
    }

    IntrinsifyNullChecksPass pass;
    PassManager manager({&pass});
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    DexStore store("classes");
    store.add_classes({creator.create()});
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);

    auto* ref = DexMethod::get_method(kNullCheck);
    return ref != nullptr && ref->is_def() ? ref->as_def() : nullptr;
  }
};

} // namespace

// The null-check method runs once per redirected call, so its entry block gets
// the sum of the calls' counts and the largest of their appearances. The calls
// do not tell how often the value is null, so its other blocks get source
// blocks without values.
TEST_F(IntrinsifyNullChecksTest, nullCheckGetsSourceBlocksOfItsCalls) {
  auto* null_check =
      run_pass({make_caller("foo", 4, 30), make_caller("bar", 6, 90)});
  ASSERT_NE(null_check, nullptr);

  cfg::ScopedCFG cfg(null_check->get_code());
  ASSERT_EQ(cfg->num_blocks(), 3u) << show(*cfg);
  for (auto* block : cfg->blocks()) {
    auto* sb = source_blocks::get_first_source_block(block);
    ASSERT_NE(sb, nullptr) << "B" << block->id() << ":\n" << show(*cfg);
    EXPECT_EQ(sb->id, SourceBlock::kSyntheticId);
    ASSERT_EQ(sb->vals_size, 1u);
    if (block == cfg->entry_block()) {
      EXPECT_EQ(sb->get_at(0), SourceBlock::Val(4 + 6, 90)) << show(*cfg);
    } else {
      EXPECT_FALSE(sb->get_val(0).has_value()) << "B" << block->id() << ":\n"
                                               << show(*cfg);
    }
  }
}

// Calls without source blocks, as when InsertSourceBlocksPass did not run,
// give the null-check method none.
TEST_F(IntrinsifyNullChecksTest, nullCheckOfUnprofiledCallsHasNoSourceBlocks) {
  auto* null_check = run_pass({make_caller("foo", std::nullopt)});
  ASSERT_NE(null_check, nullptr);

  cfg::ScopedCFG cfg(null_check->get_code());
  for (auto* block : cfg->blocks()) {
    EXPECT_EQ(source_blocks::get_first_source_block(block), nullptr)
        << "B" << block->id() << ":\n"
        << show(*cfg);
  }
}
