/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "DexClass.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "NoOptimizationsMatcher.h"
#include "ReBindRefs.h"
#include "RedexTest.h"
#include "Show.h"

class ReBindRefsTest : public RedexIntegrationTest {};

namespace {

DexMethod* get_def(std::string_view name) {
  auto* ref = DexMethod::get_method(name);
  always_assert_log(ref != nullptr && ref->is_def(), "%s not found",
                    std::string(name).c_str());
  return ref->as_def();
}

// Returns the method reference of the single invoke-virtual in `method`.
DexMethodRef* invoked_method(DexMethod* method) {
  DexMethodRef* invoked = nullptr;
  for (auto& mie : InstructionIterable(method->get_code())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      always_assert_log(invoked == nullptr, "%s has two invoke-virtuals",
                        SHOW(method));
      invoked = mie.insn->get_method();
    }
  }
  always_assert_log(invoked != nullptr, "%s has no invoke-virtual",
                    SHOW(method));
  return invoked;
}

} // namespace

// Both `use` methods start with a call naming `Sub.m`. After the pass, the call
// in `Optimized.use` names `Base.m`. `Blocked.use` is marked
// `no_optimizations`, so its call still names `Sub.m`.
TEST_F(ReBindRefsTest, no_optimizations_method_keeps_its_code) {
  auto* base_m = get_def("Lcom/facebook/redextest/Base;.m:()V");
  auto* sub_m = get_def("Lcom/facebook/redextest/Sub;.m:()V");
  auto* blocked = get_def(
      "Lcom/facebook/redextest/Blocked;.use:(Lcom/facebook/redextest/Sub;)V");
  auto* optimized = get_def(
      "Lcom/facebook/redextest/Optimized;.use:(Lcom/facebook/redextest/"
      "Sub;)V");
  ASSERT_EQ(show(invoked_method(blocked)), show(sub_m));
  ASSERT_EQ(show(invoked_method(optimized)), show(sub_m));

  UnorderedSet<DexType*> no_optimizations_annos;
  UnorderedSet<std::string> no_optimizations_blocklist{
      "Lcom/facebook/redextest/Blocked;"};
  keep_rules::process_no_optimizations_rules(no_optimizations_annos,
                                             no_optimizations_blocklist,
                                             build_class_scope(stores));
  ASSERT_TRUE(blocked->rstate.no_optimizations());
  ASSERT_FALSE(optimized->rstate.no_optimizations());

  std::vector<Pass*> passes = {new ReBindRefsPass()};
  run_passes(passes);

  EXPECT_EQ(show(invoked_method(blocked)), show(sub_m));
  EXPECT_EQ(show(invoked_method(optimized)), show(base_m));
}
