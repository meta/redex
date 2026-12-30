/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "MethodUtil.h"

#include "Creators.h"
#include "IRAssembler.h"
#include "InitClassesWithSideEffects.h"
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
  // `Caller.use` keeps its signature for its own no_optimizations bit, which
  // `contains` does not ask: no call pins it.
  EXPECT_TRUE(pins.contains(method_def("LB;.g:(I)V")));
  EXPECT_FALSE(pins.contains(method_def("LB;.h:(I)V")));
  EXPECT_FALSE(pins.contains(method_def("LCaller;.use:()V")));
}

// class Caller { static void use() { Lib.external(); } }  // no_optimizations
//
// The pins hold no external method, though no_optimizations code calls one:
// no pass changes an external method's signature.
TEST_F(MethodUtilTest, gather_signature_pins_holds_no_external_method) {
  ClassCreator lib(DexType::make_type("LLib;"));
  lib.set_super(type::java_lang_Object());
  lib.set_external();
  auto* external =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LLib;.external:()V"));
  external->set_access(ACC_PUBLIC | ACC_STATIC);
  external->set_external();
  lib.add_method(external);
  lib.create();
  ClassCreator caller_creator(DexType::make_type("LCaller;"));
  caller_creator.set_super(type::java_lang_Object());
  caller_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LCaller;.use:()V"
     (
      (invoke-static () "LLib;.external:()V")
      (return-void)
     )
    )
  )"));
  auto* caller = caller_creator.create();
  DexMethod::get_method("LCaller;.use:()V")
      ->as_def()
      ->rstate.set_no_optimizations();

  auto pins = method::gather_signature_pins({caller});

  EXPECT_FALSE(pins.contains(external));
}

// The code of a method marked `no_optimizations` may differ from the code that
// runs: for example, another library may supply its class at run time. As
// Redex sees them, these static initializers have no side effects:
//
// class Table { static final int[] T = new int[4]; }
// class Factory {
//   static final int[] T = make();
//   static int[] make() { return new int[4]; }
// }
// class Single {
//   static final Single INSTANCE = new Single();
// }
//
// Each case marks one method `no_optimizations`: `Table.<clinit>` itself,
// `Factory.make()`, which `Factory.<clinit>` calls, or `Single.<init>`,
// which `Single.<clinit>` calls. Then the code that runs is unknown, so
// initializing the class may have side effects, and
// `InitClassesWithSideEffects` reports that the class still needs
// initializing.
TEST_F(MethodUtilTest, clinitRunningNoOptimizationsCodeMayHaveSideEffects) {
  auto make_class = [](const char* name, const char* field,
                       const std::vector<std::string>& methods) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_field(DexField::make_field(std::string(name) + field)
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL));
    for (const auto& method : methods) {
      creator.add_method(assembler::method_from_string(method));
    }
    return creator.create();
  };
  auto* table = make_class("LTable;", ".T:[I", {R"(
    (method (public static constructor) "LTable;.<clinit>:()V"
      (
        (const v0 4)
        (new-array v0 "[I")
        (move-result-pseudo-object v0)
        (sput-object v0 "LTable;.T:[I")
        (return-void)
      )
    )
  )"});
  auto* factory = make_class("LFactory;", ".T:[I",
                             {R"(
    (method (public static constructor) "LFactory;.<clinit>:()V"
      (
        (invoke-static () "LFactory;.make:()[I")
        (move-result-object v0)
        (sput-object v0 "LFactory;.T:[I")
        (return-void)
      )
    )
  )",
                              R"(
    (method (public static) "LFactory;.make:()[I"
      (
        (const v0 4)
        (new-array v0 "[I")
        (move-result-pseudo-object v0)
        (return-object v0)
      )
    )
  )"});
  // The test supplies `Object.<init>` as Redex loads it from the Android
  // library: external, with no code. The analysis ignores a call of it only
  // when Redex has its definition. Without this definition, the analysis
  // would report that initializing `Single` may have side effects even
  // before the test marks `Single.<init>`.
  auto* object_init = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/lang/Object;.<init>:()V"));
  object_init->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
  object_init->set_external();
  object_init->set_deobfuscated_name(show(object_init));
  auto* single = make_class("LSingle;", ".INSTANCE:LSingle;",
                            {R"(
    (method (public static constructor) "LSingle;.<clinit>:()V"
      (
        (new-instance "LSingle;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "LSingle;.<init>:()V")
        (sput-object v0 "LSingle;.INSTANCE:LSingle;")
        (return-void)
      )
    )
  )",
                             R"(
    (method (public constructor) "LSingle;.<init>:()V"
      (
        (load-param-object v0)
        (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
        (return-void)
      )
    )
  )"});
  const std::vector<std::pair<const DexClass*, const char*>> cases = {
      {table, "LTable;.<clinit>:()V"},
      {factory, "LFactory;.make:()[I"},
      {single, "LSingle;.<init>:()V"},
  };
  auto analyze = [&](const DexClass* cls) {
    return method::clinit_may_have_side_effects(
        cls, /* allow_benign_method_invocations */ true);
  };
  for (const auto& [cls, _] : cases) {
    EXPECT_EQ(analyze(cls), nullptr) << show(cls);
  }

  for (const auto& [cls, method] : cases) {
    DexMethod::get_method(method)->as_def()->rstate.set_no_optimizations();
    EXPECT_EQ(analyze(cls), cls) << method;
  }
  Scope scope{table, factory, single};
  init_classes::InitClassesWithSideEffects init_classes(
      scope, /* create_init_class_insns */ true);
  for (const auto& [cls, method] : cases) {
    EXPECT_EQ(init_classes.refine(cls->get_type()), cls->get_type()) << method;
  }
}
