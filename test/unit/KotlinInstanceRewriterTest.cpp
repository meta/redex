/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>

#include <boost/algorithm/string/replace.hpp>
#include <gtest/gtest.h>

#include "Creators.h"
#include "IRAssembler.h"
#include "KotlinInstanceRewriter.h"
#include "RedexTest.h"
#include "Show.h"
#include "Walkers.h"

namespace {

class KotlinInstanceRewriterTest : public RedexTest {
 protected:
  // Adds the class of a non-capturing lambda `{ "result" }` with the
  // constructor, invoke() and INSTANCE singleton that kotlinc generates, and
  // the reader `m_reader`. CLS in these templates stands for the lambda class.
  void add_lambda() {
    const std::string name = "LFooKt$main$6;";
    const auto expand = [&](const std::string& text) {
      return boost::replace_all_copy(text, "CLS", name);
    };
    ClassCreator cc(DexType::make_type(name));
    cc.set_super(type::kotlin_jvm_internal_Lambda());
    cc.set_access(ACC_PUBLIC | ACC_FINAL);
    cc.add_interface(DexType::make_type("Lkotlin/jvm/functions/Function0;"));
    m_instance = DexField::make_field(name + ".INSTANCE:" + name)
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
    cc.add_field(m_instance);
    cc.add_method(assembler::method_from_string(expand(m_init)));
    cc.add_method(assembler::method_from_string(expand(m_invoke)));
    m_clinit = assembler::method_from_string(expand(m_clinit_template));
    cc.add_method(m_clinit);
    m_scope.push_back(cc.create());

    ClassCreator user(DexType::make_type("LUser;"));
    user.set_super(type::java_lang_Object());
    user.set_access(ACC_PUBLIC);
    m_get = assembler::method_from_string(expand(m_reader));
    user.add_method(m_get);
    m_scope.push_back(user.create());
  }

  std::string m_init = R"(
    (method (constructor) "CLS.<init>:()V"
      (
        (load-param-object v0)
        (const v1 0)
        (invoke-direct (v0 v1) "Lkotlin/jvm/internal/Lambda;.<init>:(I)V")
        (return-void)
      )
    )
  )";
  std::string m_clinit_template = R"(
    (method (public static constructor) "CLS.<clinit>:()V"
      (
        (new-instance "CLS")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "CLS.<init>:()V")
        (sput-object v0 "CLS.INSTANCE:CLS")
        (return-void)
      )
    )
  )";
  std::string m_invoke = R"(
    (method (public final) "CLS.invoke:()Ljava/lang/Object;"
      (
        (load-param-object v0)
        (const-string "result")
        (move-result-pseudo-object v1)
        (return-object v1)
      )
    )
  )";
  // Invokes the singleton once.
  std::string m_reader = R"(
    (method (public static) "LUser;.get:()Ljava/lang/Object;"
      (
        (sget-object "CLS.INSTANCE:CLS")
        (move-result-pseudo-object v0)
        (check-cast v0 "Lkotlin/jvm/functions/Function0;")
        (move-result-pseudo-object v1)
        (invoke-interface (v1) "Lkotlin/jvm/functions/Function0;.invoke:()Ljava/lang/Object;")
        (move-result-object v2)
        (return-object v2)
      )
    )
  )";

  // Runs the steps of KotlinStatelessLambdaSingletonRemovalPass.
  void run_rewriter() {
    walk::code(m_scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });
    KotlinInstanceRewriter rewriter;
    ConcurrentMap<DexFieldRef*, std::set<std::pair<IRInstruction*, DexMethod*>>>
        instance_map;
    rewriter.collect_instance_usage(m_scope, instance_map);
    rewriter.remove_escaping_instance(m_scope, instance_map);
    rewriter.transform(instance_map);
    walk::code(m_scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
  }

  bool instance_field_kept() const {
    const auto& sfields = type_class(m_instance->get_class())->get_sfields();
    return std::find(sfields.begin(), sfields.end(), m_instance) !=
           sfields.end();
  }

  void expect_get_creates() {
    const std::string code = R"(
      (
        (new-instance "CLS")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "CLS.<init>:()V")
        (check-cast v0 "Lkotlin/jvm/functions/Function0;")
        (move-result-pseudo-object v1)
        (invoke-interface (v1) "Lkotlin/jvm/functions/Function0;.invoke:()Ljava/lang/Object;")
        (move-result-object v2)
        (return-object v2)
      )
    )";
    auto expected = assembler::ircode_from_string(
        boost::replace_all_copy(code, "CLS", "LFooKt$main$6;"));
    EXPECT_CODE_EQ(m_get->get_code(), expected.get());
  }

  Scope m_scope;
  DexField* m_instance{nullptr};
  DexMethod* m_clinit{nullptr};
  DexMethod* m_get{nullptr};
};

} // namespace

TEST_F(KotlinInstanceRewriterTest, lambda_is_rewritten) {
  add_lambda();

  run_rewriter();

  EXPECT_FALSE(instance_field_kept());
  expect_get_creates();
}

TEST_F(KotlinInstanceRewriterTest, no_optimizations_reader_keeps) {
  add_lambda();
  m_get->rstate.set_no_optimizations();

  run_rewriter();

  EXPECT_TRUE(instance_field_kept());
}

TEST_F(KotlinInstanceRewriterTest, no_optimizations_clinit_keeps) {
  add_lambda();
  m_clinit->rstate.set_no_optimizations();

  run_rewriter();

  EXPECT_TRUE(instance_field_kept());
}
