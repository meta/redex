/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "Purity.h"
#include "RedexTest.h"

namespace {

// Makes `creator` build an external class that extends `Object`.
void make_external(ClassCreator* creator, DexAccessFlags access) {
  creator->set_super(type::java_lang_Object());
  creator->set_access(access);
  creator->set_external();
}

// Adds the external method `name` to the class `creator` builds; it is
// virtual unless it is static.
DexMethod* add_external_method(ClassCreator* creator,
                               const char* name,
                               DexAccessFlags access) {
  auto* method = dynamic_cast<DexMethod*>(DexMethod::make_method(name));
  method->set_access(access);
  method->set_virtual((access & ACC_STATIC) == 0);
  method->set_external();
  creator->add_method(method);
  return method;
}

} // namespace

// The library classes are external; `Mode` and `Loud` are app enums, and only
// a constant of `Loud`, of the class `Loud$1`, overrides `toString`:
//   enum Mode { FAST }
//   enum Loud { HIGH { public String toString() { return "HIGH"; } } }
class CallsRunningNoAppCodeTest : public RedexTest {
 protected:
  void SetUp() override {
    ClassCreator enum_creator(type::java_lang_Enum());
    make_external(&enum_creator, ACC_PUBLIC | ACC_ABSTRACT);
    m_enum_to_string = add_external_method(
        &enum_creator, "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
        ACC_PUBLIC);
    enum_creator.create();

    ClassCreator builder_creator(
        DexType::make_type("Ljava/lang/StringBuilder;"));
    make_external(&builder_creator, ACC_PUBLIC | ACC_FINAL);
    m_builder_to_string = add_external_method(
        &builder_creator,
        "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;", ACC_PUBLIC);
    builder_creator.create();

    ClassCreator system_creator(DexType::make_type("Ljava/lang/System;"));
    make_external(&system_creator, ACC_PUBLIC | ACC_FINAL);
    m_current_time_millis = add_external_method(
        &system_creator, "Ljava/lang/System;.currentTimeMillis:()J",
        ACC_PUBLIC | ACC_STATIC);
    m_load_library = add_external_method(
        &system_creator, "Ljava/lang/System;.loadLibrary:(Ljava/lang/String;)V",
        ACC_PUBLIC | ACC_STATIC);
    system_creator.create();

    m_scope = {
        assembler::class_from_string(R"(
          (class (public final) "LMode;" extends "Ljava/lang/Enum;")
        )"),
        assembler::class_from_string(R"(
          (class (public abstract) "LLoud;" extends "Ljava/lang/Enum;")
        )"),
        assembler::class_from_string(R"(
          (class (final) "LLoud$1;" extends "LLoud;"
            (method (public) "LLoud$1;.toString:()Ljava/lang/String;"
              ((load-param-object v0)
               (const-string "HIGH")
               (move-result-pseudo-object v0)
               (return-object v0)))
          )
        )"),
    };
  }

  // Whether `CallsRunningNoAppCode` says that a call `op` of `method`, which
  // resolves to `callee` (null if it does not resolve), runs no app code.
  bool runs_no_app_code(IROpcode op,
                        const char* method,
                        const DexMethod* callee) const {
    // Made before the calls are built, which look up the listed methods among
    // existing references.
    auto* method_ref = DexMethod::make_method(method);
    auto graph = method_override_graph::build_graph(m_scope);
    const CallsRunningNoAppCode calls(*graph);
    return calls.contains(op, method_ref, callee);
  }

  DexMethod* m_enum_to_string{nullptr};
  DexMethod* m_builder_to_string{nullptr};
  DexMethod* m_current_time_millis{nullptr};
  DexMethod* m_load_library{nullptr};
  Scope m_scope;
};

TEST_F(CallsRunningNoAppCodeTest, staticCallRunsNoAppCodeOnlyIfListed) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_STATIC,
                               "Ljava/lang/System;.currentTimeMillis:()J",
                               m_current_time_millis));
  EXPECT_FALSE(runs_no_app_code(
      OPCODE_INVOKE_STATIC,
      "Ljava/lang/System;.loadLibrary:(Ljava/lang/String;)V", m_load_library));
}

// An unresolved static or direct call of a listed reference runs the listed
// method. An unresolved super call may run an override in a superclass missing
// from the input.
TEST_F(CallsRunningNoAppCodeTest, unresolvedCallRunsNoAppCodeOnlyIfStatic) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_DIRECT,
                               "Ljava/lang/Object;.<init>:()V", nullptr));
  EXPECT_FALSE(runs_no_app_code(
      OPCODE_INVOKE_SUPER, "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
      nullptr));
}

// Nothing overrides a method of the final class `StringBuilder`.
TEST_F(CallsRunningNoAppCodeTest, virtualCallOfFinalClassRunsNoAppCode) {
  EXPECT_TRUE(runs_no_app_code(
      OPCODE_INVOKE_VIRTUAL,
      "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;",
      m_builder_to_string));
}

// A `Mode` is a `Mode`, which does not override `Enum.toString`; a `Loud` may
// be a `Loud$1`, which does.
TEST_F(CallsRunningNoAppCodeTest,
       virtualCallOnAppClassRunsNoAppCodeUnlessOverridden) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                               "LMode;.toString:()Ljava/lang/String;",
                               m_enum_to_string));
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                                "LLoud;.toString:()Ljava/lang/String;",
                                m_enum_to_string));
}

// An `Enum` may be a library enum constant whose class overrides `toString`
// and calls back into the app; classes missing from the input are not in the
// override graph.
TEST_F(CallsRunningNoAppCodeTest, virtualCallOnLibraryClassMayRunAppCode) {
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                       "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
                       m_enum_to_string));
}
