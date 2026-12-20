/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodUtil.h"

#include "Creators.h"
#include "IRAssembler.h"
#include "RedexTest.h"
#include "TypeUtil.h"

class MethodUtilTest : public RedexTest {};

TEST_F(MethodUtilTest, test_count_opcodes) {
  auto code = assembler::ircode_from_string(R"(
    (
      (const v1 1)
      (const v2 2)
      (const v3 3)
      (const v4 4)
      (const v5 5)
      (const v6 6)
    )
  )");

  EXPECT_EQ(6, method::count_opcode_of_types(code.get(), {OPCODE_CONST}));
  code->build_cfg();
  EXPECT_EQ(6, method::count_opcode_of_types(code->cfg(), {OPCODE_CONST}));
  EXPECT_EQ(
      6,
      method::count_opcode_of_types(code->cfg().entry_block(), {OPCODE_CONST}));
  code->clear_cfg();
}

TEST_F(MethodUtilTest, can_change_signature) {
  auto make = [](const char* signature, DexAccessFlags access) {
    return DexMethod::make_method(signature)->make_concrete(access, false);
  };
  auto* plain = make("LA;.plain:()V", ACC_PUBLIC | ACC_STATIC);
  EXPECT_TRUE(method::can_change_signature(plain));

  auto* kept = make("LA;.kept:()V", ACC_PUBLIC | ACC_STATIC);
  kept->rstate.set_root();
  EXPECT_FALSE(method::can_change_signature(kept));

  auto* native = make("LA;.jni:()V", ACC_PUBLIC | ACC_STATIC | ACC_NATIVE);
  EXPECT_FALSE(method::can_change_signature(native));

  auto* no_optimizations = make("LA;.noOpt:()V", ACC_PUBLIC | ACC_STATIC);
  no_optimizations->rstate.set_no_optimizations();
  EXPECT_FALSE(method::can_change_signature(no_optimizations));
}

// class B { static void g(int x) {} static void h(int x) {} }
// class Sub extends B {}
// class Caller { static void use() { Sub.g(1); } }  // no_optimizations
// class Plain { static void use() { B.h(1); } }
//
// no_optimizations code calls `B.g(int)` through `Sub`, so it keeps its
// signature. `B.h(int)` has only a call that a pass can rewrite.
TEST_F(MethodUtilTest, gather_signature_pins) {
  auto make_class = [](const char* name, DexType* super,
                       const std::vector<const char*>& methods) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(super);
    for (const auto* method : methods) {
      creator.add_method(assembler::method_from_string(method));
    }
    return creator.create();
  };
  auto method_def = [](const char* method) {
    return DexMethod::get_method(method)->as_def();
  };
  auto* b = make_class("LB;", type::java_lang_Object(),
                       {
                           R"(
    (method (public static) "LB;.g:(I)V" ((load-param v0) (return-void)))
  )",
                           R"(
    (method (public static) "LB;.h:(I)V" ((load-param v0) (return-void)))
  )",
                       });
  auto* sub = make_class("LSub;", b->get_type(), {});
  auto* caller = make_class("LCaller;", type::java_lang_Object(), {R"(
    (method (public static) "LCaller;.use:()V"
     (
      (const v0 1)
      (invoke-static (v0) "LSub;.g:(I)V")
      (return-void)
     )
    )
  )"});
  auto* plain = make_class("LPlain;", type::java_lang_Object(), {R"(
    (method (public static) "LPlain;.use:()V"
     (
      (const v0 1)
      (invoke-static (v0) "LB;.h:(I)V")
      (return-void)
     )
    )
  )"});
  method_def("LCaller;.use:()V")->rstate.set_no_optimizations();

  auto pins = method::gather_signature_pins({b, sub, caller, plain});

  EXPECT_FALSE(pins.can_change_signature(method_def("LB;.g:(I)V")));
  EXPECT_TRUE(pins.can_change_signature(method_def("LB;.h:(I)V")));
  EXPECT_TRUE(pins.can_change_signature(method_def("LPlain;.use:()V")));
  EXPECT_FALSE(pins.can_change_signature(method_def("LCaller;.use:()V")));
}
