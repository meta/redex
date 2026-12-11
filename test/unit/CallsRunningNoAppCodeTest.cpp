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

// The classes that are not part of the app are external; `Mode` and `Loud` are
// app enums, and only a constant of `Loud`, of the class `Loud$1`, overrides
// `toString`; `Mode` also has a static method and a native one. `Registry`
// overrides only `clear` of `HashMap`, and `Log` extends `BufferedWriter`,
// which is missing from the input:
//   enum Mode {
//     FAST;
//     static void reset() {}
//     static native void load();
//   }
//   enum Loud { HIGH { public String toString() { return "HIGH"; } } }
//   class Registry extends HashMap<String, String> {
//     public void clear() {}
//   }
//   class Log extends BufferedWriter {
//     public void flush() {}
//   }
class CallsRunningNoAppCodeTest : public RedexTest {
 protected:
  void SetUp() override {
    ClassCreator object_creator(type::java_lang_Object());
    object_creator.set_access(ACC_PUBLIC);
    object_creator.set_external();
    m_object_hash_code = add_external_method(
        &object_creator, "Ljava/lang/Object;.hashCode:()I", ACC_PUBLIC);
    object_creator.create();

    ClassCreator hash_map_creator(DexType::make_type("Ljava/util/HashMap;"));
    make_external(&hash_map_creator, ACC_PUBLIC);
    m_put = add_external_method(&hash_map_creator,
                                "Ljava/util/HashMap;.put:(Ljava/lang/Object;"
                                "Ljava/lang/Object;)Ljava/lang/Object;",
                                ACC_PUBLIC);
    m_clear = add_external_method(&hash_map_creator,
                                  "Ljava/util/HashMap;.clear:()V", ACC_PUBLIC);
    hash_map_creator.create();

    ClassCreator linked_hash_map_creator(
        DexType::make_type("Ljava/util/LinkedHashMap;"));
    make_external(&linked_hash_map_creator, ACC_PUBLIC);
    linked_hash_map_creator.set_super(
        DexType::make_type("Ljava/util/HashMap;"));
    linked_hash_map_creator.create();

    ClassCreator writer_creator(DexType::make_type("Ljava/io/Writer;"));
    make_external(&writer_creator, ACC_PUBLIC | ACC_ABSTRACT);
    m_flush = add_external_method(&writer_creator, "Ljava/io/Writer;.flush:()V",
                                  ACC_PUBLIC | ACC_ABSTRACT);
    writer_creator.create();

    ClassCreator enum_creator(type::java_lang_Enum());
    make_external(&enum_creator, ACC_PUBLIC | ACC_ABSTRACT);
    m_enum_to_string = add_external_method(
        &enum_creator, "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
        ACC_PUBLIC);
    m_enum_ordinal = add_external_method(
        &enum_creator, "Ljava/lang/Enum;.ordinal:()I", ACC_PUBLIC | ACC_FINAL);
    enum_creator.create();

    ClassCreator comparator_creator(
        DexType::make_type("Ljava/util/Comparator;"));
    make_external(&comparator_creator,
                  ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    m_compare = add_external_method(&comparator_creator,
                                    "Ljava/util/Comparator;.compare:(Ljava/"
                                    "lang/Object;Ljava/lang/Object;)I",
                                    ACC_PUBLIC | ACC_ABSTRACT);
    comparator_creator.create();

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

    ClassCreator handle_creator(
        DexType::make_type("Ljava/lang/invoke/MethodHandle;"));
    make_external(&handle_creator, ACC_PUBLIC | ACC_ABSTRACT);
    m_invoke_with_arguments = add_external_method(
        &handle_creator,
        "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:"
        "([Ljava/lang/Object;)Ljava/lang/Object;",
        ACC_PUBLIC | ACC_FINAL);
    handle_creator.create();

    m_scope = {
        assembler::class_from_string(R"(
          (class (public final) "LMode;" extends "Ljava/lang/Enum;"
            (method (static) "LMode;.reset:()V"
              ((return-void)))
          )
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
        assembler::class_from_string(R"(
          (class (public) "LRegistry;" extends "Ljava/util/HashMap;"
            (method (public) "LRegistry;.clear:()V"
              ((return-void)))
          )
        )"),
        assembler::class_from_string(R"(
          (class (public) "LLog;" extends "Ljava/io/BufferedWriter;"
            (method (public) "LLog;.flush:()V"
              ((return-void)))
          )
        )"),
    };
    m_scope[0]->add_method(
        DexMethod::make_method("LMode;.load:()V")
            ->make_concrete(ACC_STATIC | ACC_NATIVE, /* is_virtual */ false));
  }

  // Whether `CallsRunningNoAppCode` says that a call `op` of `method`, which
  // resolves to `callee` (null if it does not resolve), runs no app code.
  bool runs_no_app_code(IROpcode op,
                        const char* method,
                        const DexMethod* callee) const {
    auto* method_ref = DexMethod::make_method(method);
    auto graph = method_override_graph::build_graph(m_scope);
    const CallsRunningNoAppCode calls(*graph);
    return calls.contains(op, method_ref, callee);
  }

  DexMethod* m_enum_to_string{nullptr};
  DexMethod* m_enum_ordinal{nullptr};
  DexMethod* m_compare{nullptr};
  DexMethod* m_builder_to_string{nullptr};
  DexMethod* m_current_time_millis{nullptr};
  DexMethod* m_load_library{nullptr};
  DexMethod* m_invoke_with_arguments{nullptr};
  DexMethod* m_object_hash_code{nullptr};
  DexMethod* m_put{nullptr};
  DexMethod* m_clear{nullptr};
  DexMethod* m_flush{nullptr};
  Scope m_scope;
};

// Exercises L02: a static call of a method of a class that is not part of the
// app is assumed to run no app code, even `System.loadLibrary`, which runs the
// loaded native library's `JNI_OnLoad`. A static call of a method of the app
// runs app code, a native one included.
TEST_F(CallsRunningNoAppCodeTest, staticCallRunsNoAppCodeOnlyOutsideTheApp) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_STATIC,
                               "Ljava/lang/System;.currentTimeMillis:()J",
                               m_current_time_millis));
  EXPECT_TRUE(runs_no_app_code(
      OPCODE_INVOKE_STATIC,
      "Ljava/lang/System;.loadLibrary:(Ljava/lang/String;)V", m_load_library));
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_STATIC, "LMode;.reset:()V",
                       DexMethod::get_method("LMode;.reset:()V")->as_def()));
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_STATIC, "LMode;.load:()V",
                       DexMethod::get_method("LMode;.load:()V")->as_def()));
}

// An unresolved static or direct call does not dispatch, so it runs no method
// of the app, also through a class of the app. An unresolved virtual call may
// run an override in the app, and an unresolved super call a default method
// of an interface of the app.
TEST_F(CallsRunningNoAppCodeTest,
       unresolvedCallRunsNoAppCodeOnlyIfStaticOrDirect) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_DIRECT,
                               "Ljava/lang/Object;.<init>:()V", nullptr));
  EXPECT_TRUE(
      runs_no_app_code(OPCODE_INVOKE_STATIC, "LMode;.missing:()V", nullptr));
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_VIRTUAL, "LLoud;.missing:()V", nullptr));
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_SUPER,
                                "LMissingBase;.describe:()Ljava/lang/String;",
                                nullptr));
}

// Nothing overrides a method of the final class `StringBuilder`.
TEST_F(CallsRunningNoAppCodeTest, virtualCallOfFinalClassRunsNoAppCode) {
  EXPECT_TRUE(runs_no_app_code(
      OPCODE_INVOKE_VIRTUAL,
      "Ljava/lang/StringBuilder;.toString:()Ljava/lang/String;",
      m_builder_to_string));
}

// Nothing overrides the final method `Enum.ordinal`, also through `Loud`,
// whose constant `Loud$1` overrides another method of `Enum`.
TEST_F(CallsRunningNoAppCodeTest, virtualCallOfFinalMethodRunsNoAppCode) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL, "LLoud;.ordinal:()I",
                               m_enum_ordinal));
}

// A super call runs the method it resolves to, here `Enum.toString`, of a
// class that is not part of the app, which `Loud$1` overriding it does not
// change.
TEST_F(CallsRunningNoAppCodeTest, superCallOfMethodOutsideTheAppRunsNoAppCode) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_SUPER,
                               "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
                               m_enum_to_string));
}

// No class of the app implements `Comparator`, but a class created at run
// time, such as a `Proxy`, may implement it.
TEST_F(CallsRunningNoAppCodeTest, interfaceCallMayRunAppCode) {
  EXPECT_FALSE(runs_no_app_code(
      OPCODE_INVOKE_INTERFACE,
      "Ljava/util/Comparator;.compare:(Ljava/lang/Object;Ljava/lang/Object;)I",
      m_compare));
}

// A `Comparator` may be a `Proxy`, which routes `hashCode` to its handler,
// although no class of the app implements `Comparator`.
TEST_F(CallsRunningNoAppCodeTest, objectMethodOnInterfaceMayRunAppCode) {
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_INTERFACE,
                                "Ljava/util/Comparator;.hashCode:()I",
                                m_object_hash_code));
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

// An `Enum` may be a `Loud$1`, which overrides `Enum.toString`.
TEST_F(CallsRunningNoAppCodeTest,
       virtualCallOnClassOutsideTheAppMayRunAppCode) {
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                       "Ljava/lang/Enum;.toString:()Ljava/lang/String;",
                       m_enum_to_string));
}

// No class of the app overrides `HashMap.put`, and `Registry`, which
// overrides `clear`, is no `LinkedHashMap`.
TEST_F(CallsRunningNoAppCodeTest,
       virtualCallOnClassOutsideTheAppRunsNoAppCodeWithoutAppOverride) {
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                               "Ljava/util/HashMap;.put:(Ljava/lang/Object;"
                               "Ljava/lang/Object;)Ljava/lang/Object;",
                               m_put));
  EXPECT_TRUE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                               "Ljava/util/LinkedHashMap;.clear:()V", m_clear));
}

// A `HashMap` may be a `Registry`, which overrides `clear`.
TEST_F(CallsRunningNoAppCodeTest,
       virtualCallOnClassOutsideTheAppMayRunAppOverride) {
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                                "Ljava/util/HashMap;.clear:()V", m_clear));
}

// A `Writer` may be a `Log`, whose superclass `BufferedWriter` is missing
// from the input, so the override graph cannot link `Log.flush` to
// `Writer.flush`; L10 lets a class missing from the input extend `Writer`.
TEST_F(CallsRunningNoAppCodeTest,
       virtualCallMayRunMethodOfClassWithMissingSupertype) {
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                                "Ljava/io/Writer;.flush:()V", m_flush));
}

// A call that invokes a method handle runs the handle's target (liberty
// "Method handles"), even where nothing can override the callee: here
// `invokeWithArguments` is final, also when the call names a subclass of
// `MethodHandle`, and `invokeExact` is signature-polymorphic.
TEST_F(CallsRunningNoAppCodeTest, methodHandleInvocationMayRunAppCode) {
  EXPECT_FALSE(
      runs_no_app_code(OPCODE_INVOKE_VIRTUAL,
                       "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:"
                       "([Ljava/lang/Object;)Ljava/lang/Object;",
                       m_invoke_with_arguments));
  EXPECT_FALSE(runs_no_app_code(
      OPCODE_INVOKE_VIRTUAL,
      "Ljava/lang/invoke/DirectMethodHandle;.invokeWithArguments:"
      "([Ljava/lang/Object;)Ljava/lang/Object;",
      m_invoke_with_arguments));
  EXPECT_FALSE(runs_no_app_code(OPCODE_INVOKE_POLYMORPHIC,
                                "Ljava/lang/invoke/MethodHandle;.invokeExact:"
                                "([Ljava/lang/Object;)Ljava/lang/Object;",
                                nullptr));
}
