/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "WrappedPrimitivesPass.h"

namespace {

// `LMyLong;` wraps a `long`. Constant propagation, in passes that run before
// this pass's run_pass, may replace calls to `LFoo;.a`, which takes a
// `LMyLong;`, with calls to `LFoo;.b`, which takes the `long`. So that no
// pass deletes `b` or its class `LFoo;` before those calls exist, the pass
// roots both from its eval_pass to the start of its run_pass.
class WrappedPrimitivesPassTest : public RedexTest {
 protected:
  WrappedPrimitivesPassTest() {
    ClassCreator wrapper(DexType::make_type("LMyLong;"));
    wrapper.set_super(type::java_lang_Object());
    wrapper.add_field(DexField::make_field("LMyLong;.value:J")
                          ->make_concrete(ACC_PUBLIC | ACC_FINAL));
    wrapper.add_method(assembler::method_from_string(R"(
      (method (public constructor) "LMyLong;.<init>:(J)V"
        (
          (load-param-object v0)
          (load-param-wide v1)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (iput-wide v1 v0 "LMyLong;.value:J")
          (return-void)
        )
      )
    )"));
    m_scope.push_back(wrapper.create());

    ClassCreator foo(DexType::make_type("LFoo;"));
    foo.set_super(type::java_lang_Object());
    foo.add_method(assembler::method_from_string(R"(
      (method (public static) "LFoo;.a:(LMyLong;)V"
        (
          (load-param-object v0)
          (return-void)
        )
      )
    )"));
    m_b = assembler::method_from_string(R"(
      (method (public static) "LFoo;.b:(J)V"
        (
          (load-param-wide v0)
          (return-void)
        )
      )
    )");
    foo.add_method(m_b);
    m_foo = foo.create();
    m_scope.push_back(m_foo);
  }

  void run_wrapped_primitives() {
    Json::Value invoke;
    invoke["LFoo;.a:(LMyLong;)V"] = "LFoo;.b:(J)V";
    Json::Value spec;
    spec["wrapper"] = "LMyLong;";
    spec["allowed_invokes"].append(invoke);
    Json::Value json_config;
    json_config["WrappedPrimitivesPass"]["wrappers"].append(spec);
    ConfigFiles config(json_config);
    config.parse_global_config();
    WrappedPrimitivesPass pass;
    PassManager manager({&pass}, config);
    DexStore store("classes");
    store.add_classes(m_scope);
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);
  }

  // Runs the pass and checks that `b` and `LFoo;` end with the keep state they
  // started with.
  void expect_keep_state_restored() {
    ASSERT_TRUE(can_delete(m_b));
    ASSERT_TRUE(can_delete(m_foo));
    const auto b_before = keep_facts(m_b);
    const auto foo_before = keep_facts(m_foo);

    run_wrapped_primitives();

    EXPECT_EQ(keep_facts(m_b), b_before);
    EXPECT_EQ(keep_facts(m_foo), foo_before);
  }

  Scope m_scope;
  DexMethod* m_b;
  DexClass* m_foo;
};

} // namespace

TEST_F(WrappedPrimitivesPassTest, unkept_target_keeps_its_keep_state) {
  expect_keep_state_restored();
}

TEST_F(WrappedPrimitivesPassTest, keepnames_target_keeps_its_keep_state) {
  apply_keep_rules(m_scope, "-keepnames class Foo { void b(long); }");
  ASSERT_FALSE(can_rename(m_b));
  ASSERT_FALSE(can_rename(m_foo));
  expect_keep_state_restored();
}
