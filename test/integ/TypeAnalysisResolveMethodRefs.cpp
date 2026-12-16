/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "GlobalTypeAnalysisPass.h"
#include "IRInstruction.h"
#include "KotlinStatelessLambdaSingletonRemovalPass.h"
#include "MethodUtil.h"
#include "ProguardMap.h"
#include "Show.h"
#include "TypeAnalysisTestBase.h"

namespace {

class TypeAnalysisResolveMethodRefsTest : public TypeAnalysisTestBase {
 public:
  TypeAnalysisResolveMethodRefsTest() {
    // The Kotlin standard library is not part of the test dex; provide the
    // interface the lambdas implement, as a library on the classpath would.
    ClassCreator creator(
        DexType::make_type("Lkotlin/jvm/functions/Function0;"));
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_super(type::java_lang_Object());
    creator.set_external();
    auto* invoke = dynamic_cast<DexMethod*>(DexMethod::make_method(
        "Lkotlin/jvm/functions/Function0;.invoke:()Ljava/lang/Object;"));
    invoke->set_external();
    invoke->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);
    creator.add_method(invoke);
    creator.create();
  }
};

TEST_F(TypeAnalysisResolveMethodRefsTest, SkipsNoOptimizationsMethods) {
  // Redex fills in deobfuscated names, by which it recognizes Kotlin lambdas,
  // from the (here empty) ProGuard map when it loads the input.
  apply_deobfuscated_names(stores[0].get_dexen(), ProguardMap());
  set_root_method("LTypeAnalysisResolveMethodRefs;.main:()I");
  auto* optimizable = DexMethod::get_method(
                          "LTypeAnalysisResolveMethodRefs;.callOptimizable:("
                          "Lkotlin/jvm/functions/Function0;)I")
                          ->as_def();
  auto* no_opt = DexMethod::get_method(
                     "LTypeAnalysisResolveMethodRefs;.callNoOptimizations:("
                     "Lkotlin/jvm/functions/Function0;)I")
                     ->as_def();
  ASSERT_NE(nullptr, optimizable);
  ASSERT_NE(nullptr, no_opt);
  no_opt->rstate.set_no_optimizations();

  // Removing the lambda singletons first gives the type analysis the lambdas'
  // exact types.
  std::vector<Pass*> passes{
      new KotlinStatelessLambdaSingletonRemovalPass(),
      new GlobalTypeAnalysisPass(),
  };
  run_passes(passes);

  // The lambda call in the optimizable method is devirtualized.
  EXPECT_EQ(0,
            method::count_opcode_of_types(*optimizable->get_code(),
                                          {OPCODE_INVOKE_INTERFACE}))
      << show(optimizable->get_code());

  // The same call in the no_optimizations method stays untouched.
  EXPECT_EQ(1,
            method::count_opcode_of_types(*no_opt->get_code(),
                                          {OPCODE_INVOKE_INTERFACE}))
      << show(no_opt->get_code());
  EXPECT_EQ(
      1,
      method::count_opcode_of_types(*no_opt->get_code(), {OPCODE_CHECK_CAST}))
      << show(no_opt->get_code());
}

} // namespace
