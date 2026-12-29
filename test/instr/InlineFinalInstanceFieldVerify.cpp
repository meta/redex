/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "ControlFlow.h"
#include "DexClass.h"
#include "DexInstruction.h"
#include "IRCode.h"
#include "Show.h"
#include "VerifyUtil.h"

int count_igets(cfg::ControlFlowGraph& cfg) {
  size_t num_igets = 0;
  for (const auto& mie : InstructionIterable(cfg)) {
    if (opcode::is_an_iget(mie.insn->opcode())) {
      num_igets++;
    }
  }
  return num_igets;
}

void expect_class_have_num_init(DexClasses& classes,
                                const char* name,
                                int num_of_init) {
  auto* cls = find_class_named(classes, name);
  ASSERT_NE(nullptr, cls);
  auto ctors = cls->get_ctors();
  EXPECT_EQ(ctors.size(), num_of_init);
}

std::unordered_set<std::string> get_fields_name_accessed(DexMethod* method) {
  std::unordered_set<std::string> return_names;
  for (auto& insn : method->get_dex_code()->get_instructions()) {
    if (insn->has_field()) {
      return_names.emplace((dynamic_cast<DexOpcodeField*>(insn))
                               ->get_field()
                               ->get_name()
                               ->c_str());
    }
  }
  return return_names;
}

int get_class_num_ifields(DexClasses& classes, const char* name) {
  auto* cls = find_class_named(classes, name);
  if (cls == nullptr) {
    return -1;
  }
  auto ifields = cls->get_ifields();
  return ifields.size();
}

bool field_name_eq(DexField* field, const char* name) {
  return strcmp(name, field->get_name()->c_str()) == 0;
}

// The names of the fields that the virtual method `method_name` of
// `class_name` accesses.
std::unordered_set<std::string> fields_accessed_by(DexClasses& classes,
                                                   const char* class_name,
                                                   const char* method_name) {
  auto* cls = find_class_named(classes, class_name);
  EXPECT_NE(nullptr, cls);
  if (cls == nullptr) {
    return {};
  }
  auto* method = find_vmethod_named(*cls, method_name);
  EXPECT_NE(nullptr, method);
  if (method == nullptr) {
    return {};
  }
  // Without code, every check that a field is not accessed would pass.
  EXPECT_NE(nullptr, method->get_dex_code());
  if (method->get_dex_code() == nullptr) {
    return {};
  }
  return get_fields_name_accessed(method);
}

// The opcode and field name of each instruction of `method` that accesses a
// field, in order.
std::vector<std::pair<DexOpcode, std::string>> field_accesses(
    DexMethod* method) {
  std::vector<std::pair<DexOpcode, std::string>> accesses;
  for (auto* insn : method->get_dex_code()->get_instructions()) {
    if (insn->has_field()) {
      auto* field = dynamic_cast<DexOpcodeField*>(insn)->get_field();
      accesses.emplace_back(insn->opcode(), field->get_name()->str());
    }
  }
  return accesses;
}

/*
 * Ensure that we are actually replacing inlineable instance fields by checking
 * that they exist in the pre-redexed binary.
 */

TEST_F(PreVerify, InlineFinalInstanceField) {
  expect_class_have_num_init(classes, "Lredex/EncodableFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/NotFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/UnEncodableFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/HasCharSequenceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/OneInitCanReplaceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/OneInitCantReplaceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/TwoInitCantReplaceFinal;", 2);
  expect_class_have_num_init(classes, "Lredex/MixedTypeInstance;", 1);

  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/EncodableFinal;"), 8);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/NotFinal;"), 8);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/UnEncodableFinal;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/HasCharSequenceFinal;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/OneInitCanReplaceFinal;"),
            1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/OneInitCantReplaceFinal;"),
            1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/TwoInitCantReplaceFinal;"),
            1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/MixedTypeInstance;"), 10);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/MultipleLayerAccessed;"), 4);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/EscapeObject;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/AccessedString;"), 2);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/NotAccessedString;"), 2);

  auto* cls = find_class_named(classes, "Lredex/MultipleLayerAccessed;");
  auto* method = find_vmethod_named(*cls, "change0");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  auto field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names,
              ::testing::UnorderedElementsAre("m_a", "m_b", "m_final_accessed",
                                              "m_non_final_accessed"));

  cls = find_class_named(classes, "Lredex/ReadEscape;");
  method = find_vmethod_named(*cls, "add_two");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names, ::testing::UnorderedElementsAre("m_a"));

  cls = find_class_named(classes, "Lredex/AccessedString;");
  method = find_vmethod_named(*cls, "toString");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names, ::testing::UnorderedElementsAre("x"));

  cls = find_class_named(classes, "Lredex/MixedTypeInstance;");

  method = find_vmethod_named(*cls, "change0");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_0", "m_final_accessed"));

  method = find_vmethod_named(*cls, "change2");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_2", "m_final_accessed"));

  method = find_vmethod_named(*cls, "change4");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_4", "m_non_final_accessed"));

  method = find_vmethod_named(*cls, "change5");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_5", "m_non_final_accessed"));

  method = find_vmethod_named(*cls, "return_final_inlineable");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names,
              ::testing::UnorderedElementsAre("m_final_inlineable"));

  method = find_vmethod_named(*cls, "return_non_final_inlineable");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names,
              ::testing::UnorderedElementsAre("m_non_final_inlineable"));

  [[maybe_unused]] auto* read_ctors_cls1 =
      find_class_named(classes, "Lredex/ReadInCtors1;");
  auto* read_ctors_cls2 = find_class_named(classes, "Lredex/ReadInCtors2;");

  for (auto& meth : read_ctors_cls2->get_dmethods()) {
    IRCode* code = new IRCode(meth);
    ASSERT_NE(code, nullptr);
    code->build_cfg();
    EXPECT_EQ(1, count_igets(code->cfg()));
  }

  // 3 igets in test methods.
  auto* test_cls =
      find_class_named(classes, "Lredex/InlineFinalInstanceFieldTest;");
  size_t count = 0;
  for (auto& meth : test_cls->get_vmethods()) {
    if (meth->get_name()->str() != "testReadInCtors") {
      continue;
    }
    ++count;
    IRCode* code = new IRCode(meth);
    ASSERT_NE(code, nullptr);
    code->build_cfg();
    EXPECT_EQ(3, count_igets(code->cfg()));
  }
  // Make sure there is a testReadInCtors function
  ASSERT_EQ(count, 1);

  method = find_vmethod_named(*test_cls, "testString");
  ASSERT_NE(nullptr, method);
  IRCode* code = new IRCode(method);
  code->build_cfg();
  EXPECT_EQ(4, count_igets(code->cfg()));
}

/*
 * Ensure that we've removed the appropriate instance fields.
 */
TEST_F(PostVerify, InlineFinalInstanceField) {
  // Even though fields are all inlined, the <init> function should still
  // exist
  expect_class_have_num_init(classes, "Lredex/EncodableFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/NotFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/UnEncodableFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/HasCharSequenceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/OneInitCanReplaceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/OneInitCantReplaceFinal;", 1);
  expect_class_have_num_init(classes, "Lredex/TwoInitCantReplaceFinal;", 2);
  expect_class_have_num_init(classes, "Lredex/MixedTypeInstance;", 1);

  // Because ifield have no DexEncodedValue so they will be assigned in <init>
  // then been referenced in code and can't be removed.
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/EncodableFinal;"), 8);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/NotFinal;"), 8);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/UnEncodableFinal;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/HasCharSequenceFinal;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/OneInitCanReplaceFinal;"),
            1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/OneInitCantReplaceFinal;"),
            1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/TwoInitCantReplaceFinal;"),
            1);

  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/MultipleLayerAccessed;"), 4);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/EscapeObject;"), 1);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/AccessedString;"), 2);
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/NotAccessedString;"), 2);

  auto* cls = find_class_named(classes, "Lredex/MultipleLayerAccessed;");

  auto* method = find_vmethod_named(*cls, "change0");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  auto field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names,
              ::testing::UnorderedElementsAre("m_a", "m_b", "m_final_accessed",
                                              "m_non_final_accessed"));

  cls = find_class_named(classes, "Lredex/ReadEscape;");
  method = find_vmethod_named(*cls, "add_two");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names, ::testing::UnorderedElementsAre("m_a"));

  cls = find_class_named(classes, "Lredex/AccessedString;");
  method = find_vmethod_named(*cls, "toString");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(field_names, ::testing::UnorderedElementsAre("x"));

  // Because m_deletable was only assigned 0 in <init>, which is equal to its
  // default value so it's iput in <init> function can be removed, then there
  // is no other references to m_deletable, so it will be removed by RMU.
  // Other fields will be remained.
  EXPECT_EQ(get_class_num_ifields(classes, "Lredex/MixedTypeInstance;"), 9);

  cls = find_class_named(classes, "Lredex/MixedTypeInstance;");

  method = find_vmethod_named(*cls, "change0");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_0", "m_final_accessed"));

  method = find_vmethod_named(*cls, "change2");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_2", "m_final_accessed"));

  method = find_vmethod_named(*cls, "change4");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_4", "m_non_final_accessed"));

  method = find_vmethod_named(*cls, "change5");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_THAT(
      field_names,
      ::testing::UnorderedElementsAre("m_changed_5", "m_non_final_accessed"));

  // Because m_final_inlineable and m_non_final_inlineable were not accessed
  // from method invoked in <init> function, and they fulfill other requirement
  // of inlineable ifields, so their appearance in functions other than <init>
  // function will be inlined.

  method = find_vmethod_named(*cls, "return_final_inlineable");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_EQ(field_names.size(), 0);

  method = find_vmethod_named(*cls, "return_non_final_inlineable");
  ASSERT_NE(nullptr, method);
  ASSERT_NE(nullptr, method->get_dex_code());
  field_names = get_fields_name_accessed(method);
  EXPECT_EQ(field_names.size(), 0);

  auto* read_ctors_cls1 = find_class_named(classes, "Lredex/ReadInCtors1;");
  auto* read_ctors_cls2 = find_class_named(classes, "Lredex/ReadInCtors2;");

  // Ctors of both read ctors class have one iget.
  for (auto& meth : read_ctors_cls1->get_dmethods()) {
    IRCode* code = new IRCode(meth);
    ASSERT_NE(code, nullptr);
    code->build_cfg();
    EXPECT_EQ(0, count_igets(code->cfg()));
  }
  for (auto& meth : read_ctors_cls2->get_dmethods()) {
    IRCode* code = new IRCode(meth);
    ASSERT_NE(code, nullptr);
    code->build_cfg();
    EXPECT_EQ(0, count_igets(code->cfg()));
  }

  // 3 igets in test methods.
  auto* test_cls =
      find_class_named(classes, "Lredex/InlineFinalInstanceFieldTest;");
  size_t count = 0;
  for (auto& meth : test_cls->get_vmethods()) {
    if (meth->get_name()->str() != "testReadInCtors") {
      continue;
    }
    ++count;
    IRCode* code = new IRCode(meth);
    ASSERT_NE(code, nullptr);
    code->build_cfg();
    EXPECT_EQ(0, count_igets(code->cfg()));
  }
  // Make sure there is a testReadInCtors function
  ASSERT_EQ(count, 1);

  method = find_vmethod_named(*test_cls, "testString");
  ASSERT_NE(nullptr, method);
  IRCode* code = new IRCode(method);
  code->build_cfg();
  // Newer d8 folds `new StringBuilder().append("Blah")` into
  // `new StringBuilder("Blah")`, which lets the pass model and inline both
  // NotAccessedString fields (s and x). Only the escaping AccessedString
  // reads (s and x) remain.
  EXPECT_EQ(2, count_igets(code->cfg()));
}

// Every getter of the early-read classes reads count before Redex runs.
TEST_F(PreVerify, InlineFinalInstanceFieldReadsAfterEscape) {
  for (const auto* cls :
       {"Lredex/CapturedAfterStore;", "Lredex/CapturedBeforeStore;",
        "Lredex/OverwrittenBeforeEscape;"}) {
    EXPECT_THAT(fields_accessed_by(classes, cls, "count"),
                ::testing::Contains("count"))
        << cls;
  }
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/CapturedAfterStore$1;", "get"),
      ::testing::Contains("count"));
  // Both stores of count reach Redex before the store of `this`, so its
  // input overwrites the field before `this` escapes.
  auto* overwritten =
      find_class_named(classes, "Lredex/OverwrittenBeforeEscape;");
  ASSERT_NE(nullptr, overwritten);
  auto* overwritten_ctor = find_dmethod_named(*overwritten, "<init>");
  ASSERT_NE(nullptr, overwritten_ctor);
  ASSERT_NE(nullptr, overwritten_ctor->get_dex_code());
  EXPECT_THAT(
      field_accesses(overwritten_ctor),
      ::testing::ElementsAre(::testing::Pair(DOPCODE_IPUT, "count"),
                             ::testing::Pair(DOPCODE_IPUT, "count"),
                             ::testing::Pair(DOPCODE_SPUT_OBJECT, "last")));
}

// count already holds its final value wherever other code may first read it
// in CapturedAfterStore and OverwrittenBeforeEscape, so their reads become
// constants. CapturedBeforeStore's anonymous class reads count before the
// constructor stores it, so its reads stay.
TEST_F(PostVerify, InlineFinalInstanceFieldReadsAfterEscape) {
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/CapturedAfterStore;", "count"),
      ::testing::Not(::testing::Contains("count")));
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/CapturedAfterStore$1;", "get"),
      ::testing::Not(::testing::Contains("count")));
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/OverwrittenBeforeEscape;", "count"),
      ::testing::Not(::testing::Contains("count")));
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/CapturedBeforeStore;", "count"),
      ::testing::Contains("count"));
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/CapturedBeforeStore$1;", "get"),
      ::testing::Contains("count"));
}

// Whether `method` stores the result of a call of `callee` into the static
// field `field` at once, as d8 compiles `last = getName();`:
//   invoke-virtual {p0}, getName; move-result-object v0; sput-object v0, last
// `callee` and `field` are full names, as show() prints them.
bool stores_call_result(DexMethod* method,
                        const std::string& callee,
                        const std::string& field) {
  const auto& insns = method->get_dex_code()->get_instructions();
  for (size_t i = 0; i + 2 < insns.size(); ++i) {
    const auto* call = insns[i];
    const auto* move = insns[i + 1];
    const auto* store = insns[i + 2];
    if (dex_opcode::is_invoke(call->opcode()) && call->has_method() &&
        show(dynamic_cast<const DexOpcodeMethod*>(call)->get_method()) ==
            callee &&
        move->opcode() == DOPCODE_MOVE_RESULT_OBJECT &&
        store->opcode() == DOPCODE_SPUT_OBJECT &&
        store->src(0) == move->dest() &&
        show(dynamic_cast<const DexOpcodeField*>(store)->get_field()) ==
            field) {
      return true;
    }
  }
  return false;
}

// The getter of each class whose constructor stores the result of a call
// that gets this object reads count before Redex runs.
TEST_F(PreVerify, InlineFinalInstanceFieldStoredCallResults) {
  for (const auto* cls : {"Lredex/StoresGetterResult;", "Lredex/StoresSelf;",
                          "Lredex/NotReturnedThroughRecursion;"}) {
    EXPECT_THAT(fields_accessed_by(classes, cls, "count"),
                ::testing::Contains("count"))
        << cls;
  }
  // The result of getName() reaches the store to `last` unchanged.
  auto* stores_getter = find_class_named(classes, "Lredex/StoresGetterResult;");
  ASSERT_NE(nullptr, stores_getter);
  auto* stores_getter_ctor = find_dmethod_named(*stores_getter, "<init>");
  ASSERT_NE(nullptr, stores_getter_ctor);
  ASSERT_NE(nullptr, stores_getter_ctor->get_dex_code());
  EXPECT_TRUE(stores_call_result(
      stores_getter_ctor,
      "Lredex/StoresGetterResult;.getName:()Ljava/lang/Object;",
      "Lredex/StoresGetterResult;.last:Ljava/lang/Object;"));
}

// getName() and the recursive a() and b() never return this object, so
// storing their results lets no code read count early, and the getters read
// 7. self() returns this object before count is set, so StoresSelf's reads
// stay.
TEST_F(PostVerify, InlineFinalInstanceFieldStoredCallResults) {
  EXPECT_THAT(
      fields_accessed_by(classes, "Lredex/StoresGetterResult;", "count"),
      ::testing::Not(::testing::Contains("count")));
  EXPECT_THAT(fields_accessed_by(classes, "Lredex/NotReturnedThroughRecursion;",
                                 "count"),
              ::testing::Not(::testing::Contains("count")));
  EXPECT_THAT(fields_accessed_by(classes, "Lredex/StoresSelf;", "count"),
              ::testing::Contains("count"));
}
