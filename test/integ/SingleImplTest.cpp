/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "DexClass.h"
#include "IRAssembler.h"
#include "NoOptimizationsMatcher.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "SingleImpl.h"

class SingleImplTest : public RedexIntegrationTest {
 public:
  void SetUp() override {
    DexType* m_helper = DexType::get_type("Lcom/facebook/redextest/Helper;");

    auto* create_intf = assembler::method_from_string(R"(
      (method (public static) "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;"
       (
        (new-instance "Lcom/facebook/redextest/Impl;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "Lcom/facebook/redextest/Impl;.<init>:()V")
        (return-object v0)
       )
      )
    )");

    auto* ret_intf = assembler::method_from_string(R"(
      (method (public static) "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/facebook/redextest/Intf;"
       (
        (invoke-static () "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;")
        (move-result-object v0)
        (return-object v0)
       )
      )
    )");

    type_class(m_helper)->add_method(create_intf);
    type_class(m_helper)->add_method(ret_intf);
  }
};

/**
 * If we replace an interface declared as the return type of a method with a
 * class, we want to make sure the return-object does not introduce a type
 * error. If the return-object relies on the more relaxed to-interface type
 * checking, we make sure a desired check-cast is inserted as needed.
 */
TEST_F(SingleImplTest, RemoveReturnTypeInterfaceTest) {
  auto scope = build_class_scope(stores);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (invoke-static () "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;")
     (move-result-object v0)
     (check-cast v0 "Lcom/facebook/redextest/Impl;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )");

  auto* ret_impl = DexMethod::get_method(
      "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/"
      "facebook/redextest/Impl;");
  EXPECT_CODE_EQ(ret_impl->as_def()->get_code(), expected_code.get());
}

namespace {

// Whether `caller` is defined and calls the interface method `callee`.
bool invokes_interface(const char* caller, const char* callee) {
  auto* method = DexMethod::get_method(caller);
  if (method == nullptr || !method->is_def()) {
    return false;
  }
  cfg::ScopedCFG cfg(method->as_def()->get_code());
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_INTERFACE &&
        mie.insn->get_method() == DexMethod::get_method(callee)) {
      return true;
    }
  }
  return false;
}

} // namespace

// The no_optimizations blocklist names `Runner`, so SingleImpl must leave its
// methods as they are and keep the interfaces they name: `Task` in a
// signature, `Job` only in code and `Shape` only in an annotation.
TEST_F(SingleImplTest, KeepsInterfacesThatNoOptimizationsMethodsName) {
  keep_rules::process_no_optimizations_rules(
      /* no_optimizations_annos */ {},
      /* no_optimizations_blocklist */ {"Lcom/facebook/redextest/Runner;"},
      build_class_scope(stores));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  EXPECT_TRUE(invokes_interface(
      "Lcom/facebook/redextest/Runner;.runTask:(Lcom/facebook/redextest/"
      "Task;)V",
      "Lcom/facebook/redextest/Task;.run:()V"));
  EXPECT_TRUE(invokes_interface("Lcom/facebook/redextest/Runner;.runJob:()V",
                                "Lcom/facebook/redextest/Job;.run:()V"));
  for (const auto* impl :
       {"Lcom/facebook/redextest/TaskImpl;", "Lcom/facebook/redextest/JobImpl;",
        "Lcom/facebook/redextest/ShapeImpl;"}) {
    EXPECT_FALSE(type_class(DexType::get_type(impl))->get_interfaces()->empty())
        << impl;
  }
}
