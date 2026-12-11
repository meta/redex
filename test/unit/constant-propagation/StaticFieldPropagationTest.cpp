/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ConstantPropagationAnalysis.h"

#include <array>
#include <string_view>
#include <utility>

#include <gtest/gtest.h>

#include "ConstantPropagationTestUtil.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "MethodOverrideGraph.h"
#include "Purity.h"

struct StaticFieldTest : public ConstantPropagationTest {
 public:
  StaticFieldTest() {
    // Test 1 -- final field
    ClassCreator creator1(DexType::make_type("Lcom/facebook/R$bool;"));
    creator1.set_super(type::java_lang_Object());

    auto* boolean_should_log_I =
        DexField::make_field("Lcom/facebook/R$bool;.should_log:I")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
    boolean_should_log_I->get_static_value()->value(123);
    creator1.add_field(boolean_should_log_I);

    creator1.create();

    // Test 2 -- not final field
    ClassCreator creator2(DexType::make_type("Lcom/facebook/R$integer;"));
    creator2.set_super(type::java_lang_Object());

    auto* integer_loop_count =
        DexField::make_field("Lcom/facebook/R$integer;.loop_count:I")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC);
    creator2.add_field(integer_loop_count);

    creator2.create();

    assembler::class_from_string(R"(
    (class (public final) "LAnother;"
      (field (public static) "LAnother;.a:J")
      (field (public static final) "LAnother;.b:J" "80000000")
    )
  )");
  }
};

using StaticFieldAnalyzer =
    InstructionAnalyzerCombiner<cp::StaticFinalFieldAnalyzer,
                                cp::HeapEscapeAnalyzer,
                                cp::PrimitiveAnalyzer>;

TEST_F(StaticFieldTest, ClinitCallsInvalidateStaticValues) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.counter:I")
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0) (return-void)))
      (method (private) "LFoo;.update:()V"
        ((load-param-object v0) (return-void)))
      (method (public) "LFoo;.updateVirtual:()V"
        ((load-param-object v0) (return-void)))
      (method (public static) "LFoo;.updateStatic:()V"
        ((return-void)))
    )
  )");
  assembler::class_from_string(R"(
    (class (public) "LHelper;"
      (method (public static) "LHelper;.update:()V"
        ((const v0 1) (sput v0 "LFoo;.counter:I") (return-void)))
    )
  )");
  auto* field = cls->get_sfields().front();
  constexpr auto calls = std::to_array<std::pair<IROpcode, std::string_view>>({
      {OPCODE_INVOKE_DIRECT, "LFoo;.<init>:()V"},
      {OPCODE_INVOKE_DIRECT, "LFoo;.update:()V"},
      {OPCODE_INVOKE_VIRTUAL, "LFoo;.updateVirtual:()V"},
      {OPCODE_INVOKE_STATIC, "LFoo;.updateStatic:()V"},
      {OPCODE_INVOKE_STATIC, "LFoo;.unresolved:()V"},
      {OPCODE_INVOKE_STATIC, "LHelper;.update:()V"},
  });
  for (const auto& [opcode, name] : calls) {
    SCOPED_TRACE(name);
    IRInstruction insn(opcode);
    insn.set_method(DexMethod::make_method(name));
    ConstantEnvironment env;
    env.set(field, SignedConstantDomain(0));
    env.set(reg_t{0}, SignedConstantDomain(7));

    EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(
        cp::ClinitFieldAnalyzerState(cls->get_type()), &insn, &env));

    EXPECT_TRUE(env.get(field).is_top());
    EXPECT_EQ(env.get(reg_t{0}).get<SignedConstantDomain>().get_constant(), 7);
  }
  for (auto opcode : {OPCODE_INVOKE_CUSTOM, OPCODE_INVOKE_POLYMORPHIC}) {
    SCOPED_TRACE(opcode);
    IRInstruction insn(opcode);
    ConstantEnvironment env;
    env.set(field, SignedConstantDomain(0));
    env.set(reg_t{0}, SignedConstantDomain(7));
    InstructionAnalyzerCombiner<cp::ClinitFieldAnalyzer> analyzer(
        cp::ClinitFieldAnalyzerState(cls->get_type()));

    analyzer(&insn, &env);

    EXPECT_TRUE(env.get(field).is_top());
    EXPECT_EQ(env.get(reg_t{0}).get<SignedConstantDomain>().get_constant(), 7);
  }
}

// A constructor's method handle call or call site may reach another method of
// the class under construction, which may write its fields.
TEST_F(StaticFieldTest, InitDynamicCallsInvalidateInstanceValues) {
  auto* cls_type = DexType::make_type("LFoo;");
  auto* field =
      DexField::make_field("LFoo;.value:I")->make_concrete(ACC_PUBLIC);
  for (auto opcode : {OPCODE_INVOKE_CUSTOM, OPCODE_INVOKE_POLYMORPHIC}) {
    SCOPED_TRACE(opcode);
    IRInstruction insn(opcode);
    ConstantEnvironment env;
    env.set(field, SignedConstantDomain(0));
    env.set(reg_t{0}, SignedConstantDomain(7));
    InstructionAnalyzerCombiner<cp::InitFieldAnalyzer> analyzer(cls_type);

    analyzer(&insn, &env);

    EXPECT_TRUE(env.get(field).is_top());
    EXPECT_EQ(env.get(reg_t{0}).get<SignedConstantDomain>().get_constant(), 7);
  }
}

TEST_F(StaticFieldTest, ClinitCallsPreserveOnlyInitializerConfinedFields) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static final) "LFoo;.fixed:I")
      (field (public static final) "LFoo;.changed:I")
      (field (public static volatile) "LFoo;.volatileValue:I")
      (field (public static) "LFoo;.kept:I")
      (field (public static) "LFoo;.unwritten:I")
      (method (public static constructor) "LFoo;.<clinit>:()V"
        ((const v0 7)
         (sput v0 "LFoo;.fixed:I")
         (sput v0 "LFoo;.changed:I")
         (sput v0 "LFoo;.volatileValue:I")
         (sput v0 "LFoo;.kept:I")
         (return-void)))
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0)
         (const v1 8)
         (sput v1 "LFoo;.changed:I")
         (return-void)))
    )
  )");
  auto* fixed = DexField::get_field("LFoo;.fixed:I")->as_def();
  auto* changed = DexField::get_field("LFoo;.changed:I")->as_def();
  auto* volatile_value = DexField::get_field("LFoo;.volatileValue:I")->as_def();
  auto* kept = DexField::get_field("LFoo;.kept:I")->as_def();
  auto* unwritten = DexField::get_field("LFoo;.unwritten:I")->as_def();
  kept->rstate.set_root();
  const auto written_outside_clinit =
      cp::get_static_fields_written_outside_clinit({cls});
  EXPECT_EQ(written_outside_clinit, UnorderedSet<const DexField*>{changed});
  const auto fields = cp::get_clinit_only_written_fields(
      {cls}, method::gather_method_handle_pins({cls}));
  EXPECT_NE(fields.count(fixed), 0);
  EXPECT_EQ(fields.count(changed), 0);
  EXPECT_EQ(fields.count(volatile_value), 0);
  EXPECT_EQ(fields.count(kept), 0);
  EXPECT_NE(fields.count(unwritten), 0);

  ConstantEnvironment env;
  for (auto* field : cls->get_sfields()) {
    env.set(field, SignedConstantDomain(7));
  }
  env.set(reg_t{0}, SignedConstantDomain(42));
  IRInstruction invoke(OPCODE_INVOKE_DIRECT);
  invoke.set_method(DexMethod::get_method("LFoo;.<init>:()V"));
  cp::ClinitFieldAnalyzerState state(cls->get_type(), &fields);

  EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(state, &invoke, &env));

  EXPECT_EQ(env.get<SignedConstantDomain>(fixed).get_constant(), 7);
  EXPECT_TRUE(env.get(changed).is_top());
  EXPECT_TRUE(env.get(volatile_value).is_top());
  EXPECT_TRUE(env.get(kept).is_top());
  EXPECT_EQ(env.get<SignedConstantDomain>(unwritten).get_constant(), 7);
  EXPECT_EQ(env.get<SignedConstantDomain>(reg_t{0}).get_constant(), 42);
}

// Like a kept field, a static field that a method handle names is not
// clinit-only, even when only the <clinit> writes it.
// Exercises L11: code in a class that is not part of the app may put a
// non-final field that a method handle names, here only a get handle.
TEST_F(StaticFieldTest, FieldsThatMethodHandlesNameAreNotClinitOnly) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.named:I")
      (field (public static) "LFoo;.plain:I")
      (method (public static constructor) "LFoo;.<clinit>:()V"
        ((const v0 7)
         (sput v0 "LFoo;.named:I")
         (sput v0 "LFoo;.plain:I")
         (return-void)))
      (method (public static) "LFoo;.handle:()V"
        ((const-method-handle static-get "LFoo;.named:I")
         (move-result-pseudo-object v0)
         (return-void)))
    )
  )");
  auto* named = DexField::get_field("LFoo;.named:I")->as_def();
  auto* plain = DexField::get_field("LFoo;.plain:I")->as_def();

  const auto fields = cp::get_clinit_only_written_fields(
      {cls}, method::gather_method_handle_pins({cls}));
  EXPECT_EQ(fields.count(named), 0);
  EXPECT_NE(fields.count(plain), 0);
}

// The target of a dynamic invoke, and of a call that runs a method handle, is
// decided at run time, and no code other than the <clinit> writes `fixed` and
// `unwritten`, so they keep their values; the other fields become unknown.
TEST_F(StaticFieldTest,
       ClinitDynamicInvokesKeepFieldsOnlyTheInitializerWrites) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static final) "LFoo;.fixed:I")
      (field (public static) "LFoo;.changed:I")
      (field (public static volatile) "LFoo;.volatileValue:I")
      (field (public static) "LFoo;.kept:I")
      (field (public static) "LFoo;.unwritten:I")
      (method (public static constructor) "LFoo;.<clinit>:()V"
        ((const v0 7)
         (sput v0 "LFoo;.fixed:I")
         (sput v0 "LFoo;.changed:I")
         (sput v0 "LFoo;.volatileValue:I")
         (sput v0 "LFoo;.kept:I")
         (return-void)))
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0)
         (const v1 8)
         (sput v1 "LFoo;.changed:I")
         (return-void)))
    )
  )");
  auto* fixed = DexField::get_field("LFoo;.fixed:I")->as_def();
  auto* changed = DexField::get_field("LFoo;.changed:I")->as_def();
  auto* volatile_value = DexField::get_field("LFoo;.volatileValue:I")->as_def();
  auto* kept = DexField::get_field("LFoo;.kept:I")->as_def();
  auto* unwritten = DexField::get_field("LFoo;.unwritten:I")->as_def();
  kept->rstate.set_root();
  const auto fields = cp::get_clinit_only_written_fields(
      {cls}, method::gather_method_handle_pins({cls}));
  cp::ClinitFieldAnalyzerState state(cls->get_type(), &fields);
  IRInstruction invoke_custom(OPCODE_INVOKE_CUSTOM);
  IRInstruction invoke_polymorphic(OPCODE_INVOKE_POLYMORPHIC);
  IRInstruction invoke_handle(OPCODE_INVOKE_VIRTUAL);
  invoke_handle.set_method(DexMethod::make_method(
      "Ljava/lang/invoke/MethodHandle;.invokeWithArguments:([Ljava/lang/"
      "Object;)Ljava/lang/Object;"));
  const std::array<std::pair<std::string_view, const IRInstruction*>, 3> insns{
      {{"invoke-custom", &invoke_custom},
       {"invoke-polymorphic", &invoke_polymorphic},
       {"MethodHandle.invokeWithArguments", &invoke_handle}}};
  for (const auto& [name, insn] : insns) {
    SCOPED_TRACE(name);
    ConstantEnvironment env;
    for (auto* field : cls->get_sfields()) {
      env.set(field, SignedConstantDomain(7));
    }

    if (insn == &invoke_handle) {
      EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(state, insn, &env));
    } else {
      EXPECT_FALSE(
          cp::ClinitFieldAnalyzer::analyze_dynamic_invoke(state, insn, &env));
    }

    EXPECT_EQ(env.get<SignedConstantDomain>(fixed).get_constant(), 7);
    EXPECT_EQ(env.get<SignedConstantDomain>(unwritten).get_constant(), 7);
    EXPECT_TRUE(env.get(changed).is_top());
    EXPECT_TRUE(env.get(volatile_value).is_top());
    EXPECT_TRUE(env.get(kept).is_top());
  }
}

// With the fields that the code each invoke runs may write, a call makes only
// those unknown. A call whose writes are top, or that has no entry, makes
// unknown every field that code other than the <clinit> writes.
TEST_F(StaticFieldTest, ClinitCallsInvalidateOnlyWrittenFields) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static final) "LFoo;.fixed:I")
      (field (public static) "LFoo;.changed:I")
      (field (public static volatile) "LFoo;.volatileValue:I")
      (field (public static) "LFoo;.kept:I")
      (field (public static) "LFoo;.unwritten:I")
      (method (public static constructor) "LFoo;.<clinit>:()V"
        ((const v0 7)
         (sput v0 "LFoo;.fixed:I")
         (sput v0 "LFoo;.changed:I")
         (sput v0 "LFoo;.volatileValue:I")
         (sput v0 "LFoo;.kept:I")
         (return-void)))
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0)
         (const v1 8)
         (sput v1 "LFoo;.changed:I")
         (return-void)))
    )
  )");
  auto* fixed = DexField::get_field("LFoo;.fixed:I")->as_def();
  auto* changed = DexField::get_field("LFoo;.changed:I")->as_def();
  auto* volatile_value = DexField::get_field("LFoo;.volatileValue:I")->as_def();
  auto* kept = DexField::get_field("LFoo;.kept:I")->as_def();
  auto* unwritten = DexField::get_field("LFoo;.unwritten:I")->as_def();
  kept->rstate.set_root();
  const auto fields = cp::get_clinit_only_written_fields(
      {cls}, method::gather_method_handle_pins({cls}));
  IRInstruction invoke(OPCODE_INVOKE_DIRECT);
  invoke.set_method(DexMethod::get_method("LFoo;.<init>:()V"));
  auto run = [&](const cp::StaticFieldAccessAnalysis::ClinitWrites& writes) {
    ConstantEnvironment env;
    for (auto* field : cls->get_sfields()) {
      env.set(field, SignedConstantDomain(7));
    }
    cp::ClinitFieldAnalyzerState state(cls->get_type(), &fields,
                                       /* calls */ nullptr, &writes);
    EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(state, &invoke, &env));
    return env;
  };

  {
    SCOPED_TRACE("writes only `changed`");
    cp::StaticFieldAccessAnalysis::ClinitWrites writes;
    cp::StaticFieldAccessAnalysis::Result written;
    written.add(changed);
    writes.emplace(&invoke, written);
    auto env = run(writes);
    EXPECT_TRUE(env.get(changed).is_top());
    for (auto* field : {fixed, volatile_value, kept, unwritten}) {
      EXPECT_EQ(env.get<SignedConstantDomain>(field).get_constant(), 7)
          << show(field);
    }
  }
  for (bool recorded : {true, false}) {
    SCOPED_TRACE(recorded ? "writes top" : "no writes recorded");
    cp::StaticFieldAccessAnalysis::ClinitWrites writes;
    if (recorded) {
      writes.emplace(&invoke, cp::StaticFieldAccessAnalysis::Result::top());
    }
    auto env = run(writes);
    EXPECT_EQ(env.get<SignedConstantDomain>(fixed).get_constant(), 7);
    EXPECT_EQ(env.get<SignedConstantDomain>(unwritten).get_constant(), 7);
    for (auto* field : {changed, volatile_value, kept}) {
      EXPECT_TRUE(env.get(field).is_top()) << show(field);
    }
  }
}

// For a call without an entry in `clinit_writes`, such as one created after
// the analysis ran: a call that runs no app code, such as `Object.<init>`,
// `System.currentTimeMillis`, or `Enum.toString` on an app enum that does not
// override it, cannot write the fields, so they keep their values. A call that
// may dispatch to a method of the app makes the fields that code other than
// the <clinit> writes unknown: a call of the interface method `Runnable.run`,
// whose implementations are never all known, a call of `Enum.toString` on an
// app enum whose constant `Mode$1` overrides it, or one on any `Enum`, which
// may be a class of the app with a supertype missing from the input.
TEST_F(StaticFieldTest,
       ClinitCallsThatMayRunAppCodeInvalidateFieldsWrittenElsewhere) {
  ClassCreator enum_creator(type::java_lang_Enum());
  enum_creator.set_super(type::java_lang_Object());
  enum_creator.set_access(ACC_PUBLIC | ACC_ABSTRACT);
  enum_creator.set_external();
  auto* enum_to_string = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/lang/Enum;.toString:()Ljava/lang/String;"));
  enum_to_string->set_access(ACC_PUBLIC);
  enum_to_string->set_virtual(true);
  enum_to_string->set_external();
  enum_creator.add_method(enum_to_string);
  enum_creator.create();
  ClassCreator runnable_creator(DexType::make_type("Ljava/lang/Runnable;"));
  runnable_creator.set_super(type::java_lang_Object());
  runnable_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  runnable_creator.set_external();
  auto* run_method = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Ljava/lang/Runnable;.run:()V"));
  run_method->set_access(ACC_PUBLIC | ACC_ABSTRACT);
  run_method->set_virtual(true);
  run_method->set_external();
  runnable_creator.add_method(run_method);
  runnable_creator.create();
  auto* mode = assembler::class_from_string(R"(
    (class (public abstract) "LMode;" extends "Ljava/lang/Enum;")
  )");
  auto* fast = assembler::class_from_string(R"(
    (class (final) "LMode$1;" extends "LMode;"
      (method (public) "LMode$1;.toString:()Ljava/lang/String;"
        ((load-param-object v0)
         (const-string "fast")
         (move-result-pseudo-object v0)
         (return-object v0)))
    )
  )");
  auto* plain = assembler::class_from_string(R"(
    (class (public final) "LPlain;" extends "Ljava/lang/Enum;"
    )
  )");
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static final) "LFoo;.fixed:I")
      (field (public static) "LFoo;.changed:I")
      (method (public static constructor) "LFoo;.<clinit>:()V"
        ((const v0 7)
         (sput v0 "LFoo;.fixed:I")
         (sput v0 "LFoo;.changed:I")
         (return-void)))
      (method (public constructor) "LFoo;.<init>:()V"
        ((load-param-object v0)
         (const v1 8)
         (sput v1 "LFoo;.changed:I")
         (return-void)))
    )
  )");
  auto* fixed = DexField::get_field("LFoo;.fixed:I")->as_def();
  auto* changed = DexField::get_field("LFoo;.changed:I")->as_def();
  const auto fields = cp::get_clinit_only_written_fields(
      {cls}, method::gather_method_handle_pins({cls}));

  const Scope scope{mode, fast, plain, cls};
  auto method_override_graph = method_override_graph::build_graph(scope);
  const CallsRunningNoAppCode calls(*method_override_graph);
  auto run = [&](IROpcode op, const char* method) {
    IRInstruction insn(op);
    insn.set_method(DexMethod::make_method(method));
    ConstantEnvironment env;
    env.set(fixed, SignedConstantDomain(7));
    env.set(changed, SignedConstantDomain(7));
    EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(
        cp::ClinitFieldAnalyzerState(cls->get_type(), &fields, &calls), &insn,
        &env));
    EXPECT_EQ(env.get<SignedConstantDomain>(fixed).get_constant(), 7);
    return env.get(changed);
  };

  EXPECT_EQ(run(OPCODE_INVOKE_DIRECT, "Ljava/lang/Object;.<init>:()V"),
            ConstantValue(SignedConstantDomain(7)));
  EXPECT_EQ(
      run(OPCODE_INVOKE_STATIC, "Ljava/lang/System;.currentTimeMillis:()J"),
      ConstantValue(SignedConstantDomain(7)));
  EXPECT_TRUE(
      run(OPCODE_INVOKE_INTERFACE, "Ljava/lang/Runnable;.run:()V").is_top());
  EXPECT_EQ(run(OPCODE_INVOKE_VIRTUAL, "LPlain;.toString:()Ljava/lang/String;"),
            ConstantValue(SignedConstantDomain(7)));
  EXPECT_TRUE(run(OPCODE_INVOKE_VIRTUAL, "LMode;.toString:()Ljava/lang/String;")
                  .is_top());
  EXPECT_TRUE(run(OPCODE_INVOKE_VIRTUAL,
                  "Ljava/lang/Enum;.toString:()Ljava/lang/String;")
                  .is_top());
}

// With no `CallsRunningNoAppCode`, every call may write the field, including
// a call of an external method (`LExternal;`) and an unresolved call through a
// class missing from the input (`LUnknown;`).
TEST_F(StaticFieldTest,
       ClinitCallsToExternalOrUnresolvedMethodsInvalidateStaticValues) {
  ClassCreator creator(DexType::make_type("LExternal;"));
  creator.set_super(type::java_lang_Object());
  creator.set_external();
  auto* method =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LExternal;.update:()V"));
  ASSERT_NE(method, nullptr);
  method->set_access(ACC_PUBLIC | ACC_STATIC);
  method->set_external();
  creator.add_method(method);
  creator.create();
  auto* field =
      type_class(DexType::get_type("LAnother;"))->get_sfields().front();
  for (const auto* name : {"LExternal;.update:()V", "LUnknown;.update:()V"}) {
    SCOPED_TRACE(name);
    IRInstruction insn(OPCODE_INVOKE_STATIC);
    insn.set_method(DexMethod::make_method(name));
    ConstantEnvironment env;
    env.set(field, SignedConstantDomain(7));

    EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(
        cp::ClinitFieldAnalyzerState(field->get_class()), &insn, &env));

    EXPECT_TRUE(env.get(field).is_top());
  }
  // Outside a class initializer, no static field is tracked.
  IRInstruction insn(OPCODE_INVOKE_CUSTOM);
  ConstantEnvironment env;
  env.set(field, SignedConstantDomain(7));

  EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(
      cp::ClinitFieldAnalyzerState(), &insn, &env));

  EXPECT_EQ(env.get<SignedConstantDomain>(field).get_constant(), 7);
}

// `I.update()` is declared only in the superinterface of `I` that is missing
// from the input, so it is unresolved, but the call dispatches to
// `Impl.update()`, which writes the field.
TEST_F(StaticFieldTest, ClinitUnresolvedCallsThroughProgramTypesInvalidate) {
  assembler::class_from_string(R"(
    (interface (public) "LI;" extends "LUndefined;")
  )");
  assembler::class_from_string(R"(
    (class (public) "LImpl;" implements "LI;"
      (method (public) "LImpl;.update:()V"
        ((const v0 1) (sput v0 "LAnother;.a:J") (return-void)))
    )
  )");
  auto* field =
      type_class(DexType::get_type("LAnother;"))->get_sfields().front();
  IRInstruction insn(OPCODE_INVOKE_INTERFACE);
  insn.set_method(DexMethod::make_method("LI;.update:()V"));
  ConstantEnvironment env;
  env.set(field, SignedConstantDomain(7));

  EXPECT_FALSE(cp::ClinitFieldAnalyzer::analyze_invoke(
      cp::ClinitFieldAnalyzerState(field->get_class()), &insn, &env));

  EXPECT_TRUE(env.get(field).is_top());
}

/*
 * This test should be optimized, and remove the if-statement, since we know
 * should log is much greater than 0, and as such the if-statement is not
 * necessary, and should_log is final!
 */
TEST_F(StaticFieldTest, FinalLessThan) {
  auto code = assembler::ircode_from_string(R"(
    (
     (sget "Lcom/facebook/R$bool;.should_log:I")
     (move-result-pseudo v0)
     (if-ltz v0 :if-true-label)
     (const v0 1)
     (return v0)
     (:if-true-label)
     (new-instance "Ljava/lang/RuntimeException;")
     (move-result-pseudo-object v0)
     (const-string "FinalLessThan")
     (move-result-pseudo-object v1)
     (invoke-direct (v0 v1) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
     (throw v0)
    )
)");

  do_const_prop(code.get(), StaticFieldAnalyzer());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const v0 123)
     (const v0 1)
     (return v0)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

/*
 * This test should not be optimized, since loop_count is not final, and
 * therefore we cannot be sure that it is greater than 0.
 */
TEST_F(StaticFieldTest, NotFinalLessThan) {
  const auto* code_expression = R"(
  (
    (sget "Lcom/facebook/R$integer;.loop_count:I")
    (move-result-pseudo v0)
    (if-ltz v0 :if-true-label)
    (const v0 1)
    (return v0)
    (:if-true-label)
    (new-instance "Ljava/lang/RuntimeException;")
    (move-result-pseudo-object v0)
    (const-string "NotFinalLessThan")
    (move-result-pseudo-object v1)
    (invoke-direct (v0 v1) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
    (throw v0)
  )
)";
  auto code = assembler::ircode_from_string(code_expression);
  auto expected_code = assembler::ircode_from_string(code_expression);

  do_const_prop(code.get(), StaticFieldAnalyzer());
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}

TEST_F(StaticFieldTest, WideFinals) {
  auto code = assembler::ircode_from_string(R"(
    (
     (sget-wide "LAnother;.b:J")
     (move-result-pseudo-wide v0)
     (if-ltz v0 :if-true-label)
     (const v0 1)
     (return v0)
     (:if-true-label)
     (new-instance "Ljava/lang/RuntimeException;")
     (move-result-pseudo-object v0)
     (const-string "Oh no")
     (move-result-pseudo-object v1)
     (invoke-direct (v0 v1) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
     (throw v0)
    )
)");

  do_const_prop(code.get(), StaticFieldAnalyzer());

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (const-wide v0 2147483648)
     (const v0 1)
     (return v0)
    )
)");
  EXPECT_CODE_EQ(code.get(), expected_code.get());
}
