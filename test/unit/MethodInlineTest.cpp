/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <optional>

#include "ApiLevelChecker.h"
#include "ClassUtil.h"
#include "Creators.h"
#include "Debug.h"
#include "Deleter.h"
#include "DexAnnotation.h"
#include "DexAsm.h"
#include "DexUtil.h"
#include "FrameworkApi.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "Inliner.h"
#include "InlinerConfig.h"
#include "LegacyInliner.h"
#include "MethodInlinePass.h"
#include "MethodOverrideGraph.h"
#include "PartialInliner.h"
#include "PassManager.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "Resolver.h"
#include "Show.h"
#include "Walkers.h"

struct MethodInlineTest : public RedexTest {
  MethodInlineTest() {
    DexMethod::make_method("Ljava/lang/Object;.<init>:()V")
        ->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, false);
    DexMethod::make_method("Ljava/lang/Enum;.equals:(Ljava/lang/Object;)Z")
        ->make_concrete(ACC_PUBLIC, true);

    DexField::make_field("Ljava/lang/Boolean;.TRUE:Ljava/lang/Boolean;")
        ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
    DexField::make_field("Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
        ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL);

    DexMethod::make_method("Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;")
        ->make_concrete(ACC_PUBLIC, true);
    DexMethod::make_method("Ljava/lang/Boolean;.booleanValue:()Z")
        ->make_concrete(ACC_PUBLIC, true);
  }

  ConfigFiles conf = ConfigFiles(Json::nullValue);
};

void test_inliner(const std::string& caller_str,
                  const std::string& callee_str,
                  const std::string& expected_str) {
  auto caller = assembler::ircode_from_string(caller_str);
  auto callee = assembler::ircode_from_string(callee_str);

  const auto& callsite = std::find_if(
      caller->begin(), caller->end(), [](const MethodItemEntry& mie) {
        return mie.type == MFLOW_OPCODE &&
               opcode::is_a_method_invoke(mie.insn->opcode());
      });
  legacy_inliner::inline_method_unsafe(
      /*caller_method=*/nullptr, caller.get(), callee.get(), callsite);

  auto expected = assembler::ircode_from_string(expected_str);

  EXPECT_CODE_EQ(expected.get(), caller.get());
}

DexClass* create_a_class(const char* description) {
  ClassCreator cc(DexType::make_type(description));
  cc.set_super(type::java_lang_Object());
  return cc.create();
}

void create_runtime_exception_init() {
  auto* init_method =
      static_cast<DexMethod*>(method::java_lang_RuntimeException_init_String());
  init_method->set_external();
}

static void remove_position(IRCode* code) {
  for (auto it = code->begin(); it != code->end();) {
    if (it->type == MFLOW_POSITION) {
      it = code->erase_and_dispose(it);
    } else {
      it++;
    }
  }
}

/**
 * Create a method like
 * void {{name}}() {
 *   const v0 {{val}};
 * }
 */
DexMethod* make_a_method(DexClass* cls, const char* name, int val) {
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  auto* ref = DexMethod::make_method(cls->get_type(),
                                     DexString::make_string(name), proto);
  MethodCreator mc(ref, ACC_STATIC | ACC_PUBLIC, /*anno*/ nullptr,
                   /*with_debug_item*/ false);
  auto* main_block = mc.get_main_block();
  auto loc = mc.make_local(type::_int());
  main_block->load_const(loc, val);
  main_block->ret_void();
  auto* method = mc.create();
  cls->add_method(method);
  return method;
}

/**
 * Create a small method with just one argument like
 * public static void {{name}}(int x) {
 *  return;
 *   }
 * }
 */
DexMethod* make_small_method_with_one_arg(DexClass* cls, const char* name) {
  auto method_name = cls->get_name()->str() + "." + name;
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")" + method_name +
                                               R"(:(Z)V"
      (
        (load-param v0)
        (return-void)
     )
    )
  )");
  cls->add_method(method);
  return method;
}

/**
 * Create a method like
 * void {{name}}() {
 *   while (true) {}
 * }
 */
DexMethod* make_loopy_method(DexClass* cls, const char* name) {
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  auto* ref = DexMethod::make_method(cls->get_type(),
                                     DexString::make_string(name), proto);
  MethodCreator mc(ref, ACC_STATIC | ACC_PUBLIC, /*anno*/ nullptr,
                   /*with_debug_item*/ false);
  auto* method = mc.create();
  method->set_code(assembler::ircode_from_string("((:begin) (goto :begin))"));
  cls->add_method(method);
  return method;
}

/**
 * Create a method like
 * public static void {{name}}(int x) {
 *   if (x != 0) {
 *     throw new RuntimeException("bla");
 *   }
 * }
 */
DexMethod* make_precondition_method(DexClass* cls, const char* name) {
  auto method_name = cls->get_name()->str() + "." + name;
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")" + method_name +
                                               R"(:(I)V"
      (
        (load-param v0)
        (if-eqz v0 :fail)
        (return-void)

        (:fail)
        (new-instance "Ljava/lang/RuntimeException;")
        (move-result-pseudo-object v1)
        (const-string "Bla")
        (move-result-pseudo-object v2)
        (invoke-direct (v1 v2) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
        (throw v1)
     )
    )
  )");
  cls->add_method(method);
  return method;
}

/**
 * Create a method like
 * public static void {{name}}(int x) {
 *   if (x+0+0+0+0 != 0) {
 *     throw new RuntimeException("bla");
 *   }
 * }
 */
DexMethod* make_silly_precondition_method(DexClass* cls, const char* name) {
  auto method_name = cls->get_name()->str() + "." + name;
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")" + method_name +
                                               R"(:(I)V"
      (
        (load-param v0)
        (add-int/lit v0 v0 0)
        (add-int/lit v0 v0 0)
        (add-int/lit v0 v0 0)
        (add-int/lit v0 v0 0)
        (if-eqz v0 :fail)
        (return-void)

        (:fail)
        (new-instance "Ljava/lang/RuntimeException;")
        (move-result-pseudo-object v1)
        (const-string "Bla")
        (move-result-pseudo-object v2)
        (invoke-direct (v1 v2) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
        (throw v1)
     )
    )
  )");
  cls->add_method(method);
  return method;
}

/**
 * Create a method like
 * public static void {{name}}(Boolean x) {
 *   if (Boolean.booleanValue() != 0) {
 *     throw new RuntimeException("bla");
 *   }
 * }
 */
DexMethod* make_unboxing_precondition_method(DexClass* cls, const char* name) {
  auto method_name = cls->get_name()->str() + "." + name;
  auto* method = assembler::method_from_string(std::string("") + R"(
    (method (public static) ")" + method_name +
                                               R"(:(Ljava/lang/Boolean;)V"
      (
        (load-param-object v0)
        (invoke-virtual (v0) "Ljava/lang/Boolean;.booleanValue:()Z")
        (move-result v0)
        (if-eqz v0 :fail)
        (return-void)

        (:fail)
        (new-instance "Ljava/lang/RuntimeException;")
        (move-result-pseudo-object v1)
        (const-string "Bla")
        (move-result-pseudo-object v2)
        (invoke-direct (v1 v2) "Ljava/lang/RuntimeException;.<init>:(Ljava/lang/String;)V")
        (throw v1)
     )
    )
  )");
  cls->add_method(method);
  return method;
}

/**
 * Create a method calls other methods.
 * void {{name}}() {
 *   other1();
 *   other2();
 *   ...
 * }
 */
DexMethod* make_a_method_calls_others(DexClass* cls,
                                      const char* name,
                                      const std::vector<DexMethod*>& methods) {
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  auto* ref = DexMethod::make_method(cls->get_type(),
                                     DexString::make_string(name), proto);
  MethodCreator mc(ref, ACC_STATIC | ACC_PUBLIC, /*anno*/ nullptr,
                   /*with_debug_item*/ false);
  auto* main_block = mc.get_main_block();
  for (auto* callee : methods) {
    main_block->invoke(callee, {});
  }
  main_block->ret_void();
  auto* method = mc.create();
  cls->add_method(method);
  return method;
}

DexMethod* make_a_method_calls_others_with_arg(
    DexClass* cls,
    const char* name,
    const std::vector<std::pair<DexMethod*, int32_t>>& methods) {
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  auto* ref = DexMethod::make_method(cls->get_type(),
                                     DexString::make_string(name), proto);
  MethodCreator mc(ref, ACC_STATIC | ACC_PUBLIC, /*anno*/ nullptr,
                   /*with_debug_item*/ false);
  auto* main_block = mc.get_main_block();
  auto loc = mc.make_local(type::_int());
  for (const auto& p : methods) {
    main_block->load_const(loc, p.second);
    main_block->invoke(p.first, {loc});
  }
  main_block->ret_void();
  auto* method = mc.create();
  cls->add_method(method);
  return method;
}

DexMethod* make_a_method_calls_others_with_arg(
    DexClass* cls,
    const char* name,
    const std::vector<std::pair<DexMethod*, DexField*>>& methods) {
  auto* proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));
  auto* ref = DexMethod::make_method(cls->get_type(),
                                     DexString::make_string(name), proto);
  MethodCreator mc(ref, ACC_STATIC | ACC_PUBLIC, /*anno*/ nullptr,
                   /*with_debug_item*/ false);
  auto* main_block = mc.get_main_block();
  auto loc = mc.make_local(type::_int());
  for (const auto& p : methods) {
    main_block->sget(p.second, loc);
    main_block->invoke(p.first, {loc});
  }
  main_block->ret_void();
  auto* method = mc.create();
  cls->add_method(method);
  return method;
}

/*
 * Test that we correctly insert move instructions that map caller args to
 * callee params.
 */
TEST_F(MethodInlineTest, insertMoves) {
  using namespace dex_asm;
  auto* callee = dynamic_cast<DexMethod*>(DexMethod::make_method(
      "Lfoo;", "testCallee", "V", {"I", "Ljava/lang/Object;"}));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  callee->set_code(std::make_unique<IRCode>(callee, 0));

  auto* caller = dynamic_cast<DexMethod*>(
      DexMethod::make_method("Lfoo;", "testCaller", "V", {}));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
  caller->set_code(std::make_unique<IRCode>(caller, 0));

  auto* invoke = dasm(OPCODE_INVOKE_STATIC, callee, {});
  invoke->set_srcs_size(2);
  invoke->set_src(0, 1);
  invoke->set_src(1, 2);

  auto* caller_code = caller->get_code();
  caller_code->push_back(dasm(OPCODE_CONST, {1_v, 1_L}));
  caller_code->push_back(dasm(OPCODE_CONST, {2_v, 0_L})); // load null ref
  caller_code->push_back(invoke);
  auto invoke_it = std::prev(caller_code->end());
  caller_code->push_back(dasm(OPCODE_RETURN_VOID));
  caller_code->set_registers_size(3);

  auto* callee_code = callee->get_code();
  callee_code->push_back(dasm(OPCODE_CONST, {1_v, 1_L}));
  callee_code->push_back(dasm(OPCODE_RETURN_VOID));

  legacy_inliner::inline_method_unsafe(
      /*caller_method=*/nullptr,
      caller->get_code(),
      callee->get_code(),
      invoke_it);

  auto it = InstructionIterable(caller_code).begin();
  EXPECT_EQ(*it->insn, *dasm(OPCODE_CONST, {1_v, 1_L}));
  ++it;
  EXPECT_EQ(*it->insn, *dasm(OPCODE_CONST, {2_v, 0_L}));
  ++it;
  EXPECT_EQ(*it->insn, *dasm(OPCODE_MOVE, {3_v, 1_v}));
  ++it;
  EXPECT_EQ(*it->insn, *dasm(OPCODE_MOVE_OBJECT, {4_v, 2_v}));
  ++it;
  EXPECT_EQ(*it->insn, *dasm(OPCODE_CONST, {4_v, 1_L}));
  ++it;
  EXPECT_EQ(*it->insn, *dasm(OPCODE_RETURN_VOID));

  EXPECT_EQ(caller_code->get_registers_size(), 5);
}

TEST_F(MethodInlineTest, debugPositionsAfterReturn) {
  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC, /* is_virtual */ false);
  DexMethod* callee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.callee:()V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ false);
  const auto& caller_str = R"(
    (
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (invoke-static () "LFoo;.bar:()V")
      (return-void)
    )
  )";
  const auto& callee_str = R"(
    (
      (.pos:dbg_0 "LFoo;.callee:()V" "Foo.java" 123)
      (const v0 1)
      (if-eqz v0 :after)

      (:exit)
      (.pos:dbg_1 "LFoo;.callee:()V" "Foo.java" 124)
      (const v1 2)
      (return-void)

      (:after)
      (const v2 3)
      (goto :exit)
    )
  )";
  const auto& expected_str = R"(
    (
      (.pos:dbg_0 "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)

      (.pos:dbg_1 "LFoo;.callee:()V" "Foo.java" 123 dbg_0)
      (const v1 1)
      (if-eqz v1 :after)

      (:exit)
      (.pos:dbg_2 "LFoo;.callee:()V" "Foo.java" 124 dbg_0)
      (const v2 2)
      (.pos:dbg_3 "LFoo;.caller:()V" "Foo.java" 10)
      (return-void)

      ; Check that this position was correctly added to the code after the
      ; callee's return
      (.pos:dbg_4 "LFoo;.callee:()V" "Foo.java" 124 dbg_0)
      (:after)
      (const v3 3)
      (goto :exit)
    )
  )";
  test_inliner(caller_str, callee_str, expected_str);
}

TEST_F(MethodInlineTest, test_intra_dex_inlining) {
  ConcurrentMethodResolver concurrent_method_resolver;

  // Only inline methods within dex.
  bool intra_dex = true;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> canidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");
  {
    // foo is in dex 2, bar is in dex 3.
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    store.add_classes({bar_cls});
    stores.push_back(std::move(store));
  }
  {
    auto* foo_m1 = make_a_method(foo_cls, "foo_m1", 1);
    auto* bar_m1 = make_a_method(bar_cls, "bar_m1", 2001);
    auto* bar_m2 = make_a_method(bar_cls, "bar_m2", 2002);
    canidates.insert(foo_m1);
    canidates.insert(bar_m1);
    canidates.insert(bar_m2);
    // foo_main calls foo_m1 and bar_m2.
    [[maybe_unused]] auto* foo_main =
        make_a_method_calls_others(foo_cls, "foo_main", {foo_m1, bar_m2});
    // bar_main calls bar_m1.
    [[maybe_unused]] auto* bar_main =
        make_a_method_calls_others(bar_cls, "bar_main", {bar_m1});
    // Expect foo_m1 and bar_m1 be inlined if `intra_dex` is true.
    expected_inlined.insert(foo_m1);
    expected_inlined.insert(bar_m1);
    // Expect bar_m2 to be inlined as well if `intra_dex` is true, as it does
    // not bring in any new references.
    expected_inlined.insert(bar_m2);
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, canidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }
}

TEST_F(MethodInlineTest, test_intra_dex_inlining_new_references) {
  ConcurrentMethodResolver concurrent_method_resolver;

  // Only inline methods within dex.
  bool intra_dex = true;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> canidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");
  auto* baz_cls = create_a_class("Lbaz;");
  {
    // foo is in dex 2, bar is in dex 3.
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    store.add_classes({bar_cls, baz_cls});
    stores.push_back(std::move(store));
  }
  {
    auto* foo_m1 = make_a_method(foo_cls, "foo_m1", 1);
    auto* baz_m1 = make_a_method(baz_cls, "baz_m1", 3001);

    // bar_m1 calls baz_m1.
    auto* bar_m1 = make_a_method_calls_others(bar_cls, "bar_m1", {baz_m1});

    // foo_main calls foo_m1 and bar_m1.
    [[maybe_unused]] auto* foo_main =
        make_a_method_calls_others(foo_cls, "foo_main", {foo_m1, bar_m1});

    canidates.insert(foo_m1);
    canidates.insert(bar_m1);

    // Expect foo_m1 to be inlined if `intra_dex` is true.
    expected_inlined.insert(foo_m1);

    // Expect bar_m1 not to be inlined, as it does
    // bring a new reference from baz_m1.
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, canidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }
}

TEST_F(MethodInlineTest, test_intra_dex_inlining_init_class) {
  ConcurrentMethodResolver concurrent_method_resolver;

  create_object_class();

  // Only inline methods within dex.
  bool intra_dex = true;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> canidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");

  {
    const auto* clinit_name = DexString::make_string("<clinit>");
    auto* void_args = DexTypeList::make_type_list({});
    auto* void_void = DexProto::make_proto(type::_void(), void_args);
    auto* clinit = dynamic_cast<DexMethod*>(
        DexMethod::make_method(bar_cls->get_type(), clinit_name, void_void));
    clinit->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_CONSTRUCTOR, false);
    clinit->set_code(std::make_unique<IRCode>());
    auto* code = clinit->get_code();
    auto* method = DexMethod::make_method("Lunknown;.unknown:()V");
    code->push_back(dex_asm::dasm(OPCODE_INVOKE_STATIC, method, {}));
    code->push_back(dex_asm::dasm(OPCODE_RETURN_VOID));
    bar_cls->add_method(clinit);

    const auto* sfield_name = DexString::make_string("existing_field");
    auto* field = dynamic_cast<DexField*>(
        DexField::make_field(bar_cls->get_type(), sfield_name, type::_int()));
    field->make_concrete(ACC_PUBLIC | ACC_STATIC);
    type_class(bar_cls->get_type())->add_field(field);
  }
  {
    // foo is in dex 2, bar is in dex 3.
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    store.add_classes({bar_cls});
    stores.push_back(std::move(store));
  }
  {
    auto* foo_m1 = make_a_method(foo_cls, "foo_m1", 1);
    auto* bar_m1 = make_a_method(bar_cls, "bar_m1", 10);
    auto init_code = assembler::ircode_from_string(R"(
    (
      (init-class "Lbar;")
      (return-void)
    )
  )");
    bar_m1->set_code(std::move(init_code));

    // foo_main calls foo_m1 and init.
    [[maybe_unused]] auto* foo_main =
        make_a_method_calls_others(foo_cls, "foo_main", {foo_m1, bar_m1});

    canidates.insert(foo_m1);
    canidates.insert(bar_m1);

    // Expect foo_m1 to be inlined if `intra_dex` is true.
    expected_inlined.insert(foo_m1);

    // Expect bar_m1 not to be inlined, as it has an init-class instruction.
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, canidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }
}

// javac and d8 keep a call to an empty static method:
//
//   class Bar { static { Log.d("Bar", "init"); } static void empty() {} }
//   class Baz { static void empty() {} }
//   class Foo { static void main() { Bar.empty(); Baz.empty(); } }
//
// Inlining `empty` removes the call, but the call also initializes the
// callee's class. The static initializer of `Bar` has an effect outside `Bar`,
// so an init-class of `Bar` replaces the call to `Bar.empty()`. `Baz` has no
// static initializer to keep, so the call to `Baz.empty()` is deleted with no
// replacement.
// Exercises L02: the log of `Bar` must not be lost.
TEST_F(MethodInlineTest, trivial_callee_keeps_init_class) {
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");
  auto* baz_cls = create_a_class("Lbaz;");
  bar_cls->add_method(assembler::method_from_string(R"(
    (method (public static constructor) "Lbar;.<clinit>:()V"
      (
        (const-string "Bar")
        (move-result-pseudo-object v0)
        (const-string "init")
        (move-result-pseudo-object v1)
        (invoke-static (v0 v1) "Landroid/util/Log;.d:(Ljava/lang/String;Ljava/lang/String;)I")
        (return-void)
      )
    )
  )"));
  auto* bar_empty = make_a_method_calls_others(bar_cls, "empty", {});
  auto* baz_empty = make_a_method_calls_others(baz_cls, "empty", {});
  auto* foo_main =
      make_a_method_calls_others(foo_cls, "main", {bar_empty, baz_empty});

  DexStoresVector stores;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls, baz_cls});
    stores.push_back(std::move(store));
  }
  UnorderedSet<DexMethod*> candidates{bar_empty, baz_empty};
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ true);
  ConcurrentMethodResolver concurrent_method_resolver;
  MultiMethodInliner inliner(scope, init_classes_with_side_effects, stores,
                             conf, candidates,
                             std::ref(concurrent_method_resolver),
                             inliner_config, /* min_sdk */ 0, InterDex);
  inliner.inline_methods();
  EXPECT_EQ(inliner.get_inlined().count(bar_empty), 1);
  EXPECT_EQ(inliner.get_inlined().count(baz_empty), 1);

  foo_main->get_code()->clear_cfg();
  auto expected = assembler::ircode_from_string(R"(
    (
      (init-class "Lbar;")
      (return-void)
    )
  )");
  EXPECT_CODE_EQ(expected.get(), foo_main->get_code());
}

TEST_F(MethodInlineTest, redex_options_architecture_round_trip) {
  for (auto architecture :
       {Architecture::UNKNOWN, Architecture::ARM, Architecture::ARMV7,
        Architecture::ARM64, Architecture::X86, Architecture::X86_64}) {
    RedexOptions input;
    input.arch = architecture;
    Json::Value entry_data;
    input.serialize(entry_data);

    RedexOptions output;
    output.deserialize(entry_data);
    EXPECT_EQ(output.arch, architecture);

    entry_data["redex_options"].removeMember("arch");
    output.arch = Architecture::ARMV7;
    output.deserialize(entry_data);
    EXPECT_EQ(output.arch, Architecture::UNKNOWN);
  }
}

TEST_F(MethodInlineTest, armv7_hard_max_instruction_size_is_arch_specific) {
  constexpr uint64_t kLimit = 15000;

  inliner::InlinerConfig armv7_config;
  armv7_config.armv7_hard_max_instruction_size = kLimit;
  armv7_config.set_architecture(Architecture::ARMV7);
  EXPECT_EQ(armv7_config.get_armv7_hard_max_instruction_size(), kLimit);
  EXPECT_FALSE(armv7_config.is_over_armv7_hard_max_instruction_size(14999, 1));
  EXPECT_FALSE(armv7_config.is_over_armv7_hard_max_instruction_size(0, kLimit));
  EXPECT_TRUE(
      armv7_config.is_over_armv7_hard_max_instruction_size(0, kLimit + 1));
  EXPECT_TRUE(armv7_config.is_over_armv7_hard_max_instruction_size(15000, 1));
  EXPECT_TRUE(
      armv7_config.is_over_armv7_hard_max_instruction_size(10000, 5001));

  for (auto architecture : {Architecture::ARM64, Architecture::ARM,
                            Architecture::UNKNOWN, Architecture::X86}) {
    inliner::InlinerConfig config;
    config.armv7_hard_max_instruction_size = kLimit;
    config.set_architecture(architecture);
    EXPECT_EQ(config.get_armv7_hard_max_instruction_size(), 0);
    EXPECT_FALSE(config.is_over_armv7_hard_max_instruction_size(15000, 1));
  }
}

// Don't inline when it would exceed (configured) size
TEST_F(MethodInlineTest, size_limit) {
  ConcurrentMethodResolver concurrent_method_resolver;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> canidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");
  {
    // foo is in dex 2, bar is in dex 3.
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    store.add_classes({bar_cls});
    stores.push_back(std::move(store));
  }
  {
    auto* foo_m1 = make_a_method(foo_cls, "foo_m1", 1);
    auto* bar_m1 = make_a_method(bar_cls, "bar_m1", 2001);
    auto* bar_m2 = make_a_method(bar_cls, "bar_m2", 2002);
    canidates.insert(foo_m1);
    canidates.insert(bar_m1);
    canidates.insert(bar_m2);
    // foo_main calls foo_m1 and bar_m2.
    make_a_method_calls_others(foo_cls, "foo_main", {foo_m1, bar_m2});
    // bar_main calls bar_m1.
    make_a_method_calls_others(bar_cls, "bar_main", {bar_m1});
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.soft_max_instruction_size = 0;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, canidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk, IntraDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), 0);
}

TEST_F(MethodInlineTest, armv7_hard_size_limit_overrides_force_inline) {
  ConcurrentMethodResolver concurrent_method_resolver;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  auto* cls = create_a_class("LArmv7HardLimit;");
  DexStore store("root");
  store.add_classes({cls});
  stores.push_back(std::move(store));

  auto* callee = make_a_method(cls, "callee", 2001);
  callee->rstate.set_force_inline();
  candidates.insert(callee);
  make_a_method_calls_others(cls, "caller", {callee});

  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.armv7_hard_max_instruction_size = 1;
  inliner_config.set_architecture(Architecture::ARMV7);
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  MultiMethodInliner inliner(scope, init_classes_with_side_effects, stores,
                             conf, candidates,
                             std::ref(concurrent_method_resolver),
                             inliner_config, /* min_sdk */ 0, IntraDex);
  inliner.inline_methods();
  EXPECT_TRUE(inliner.get_inlined().empty());
}

TEST_F(MethodInlineTest, minimal_self_loop_regression) {
  ConcurrentMethodResolver concurrent_method_resolver;
  DexMethod* foo_main = nullptr;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    auto* foo_m1 = make_loopy_method(foo_cls, "foo_m1");
    candidates.insert(foo_m1);
    // foo_main calls foo_m1.
    foo_main = make_a_method_calls_others(foo_cls, "foo_main", {foo_m1});
    expected_inlined.insert(foo_m1);
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }
  // The inlined loop never returns, so foo_main must not return either.
  auto& foo_main_cfg = foo_main->get_code()->cfg();
  foo_main_cfg.remove_unreachable_blocks();
  EXPECT_TRUE(foo_main_cfg.return_blocks().empty());
}

// Inlining the loop into the wrapper leaves the wrapper's return-void behind,
// unreachable; the wrapper still never returns, so neither may the caller.
TEST_F(MethodInlineTest, nested_self_loop_regression) {
  auto* foo_cls = create_a_class("Lfoo;");
  DexStoresVector stores;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  auto* loop = make_loopy_method(foo_cls, "loop");
  auto* wrapper = make_a_method_calls_others(foo_cls, "wrapper", {loop});
  auto* caller = make_a_method_calls_others(foo_cls, "caller", {wrapper});
  UnorderedSet<DexMethod*> candidates{loop, wrapper};
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  ConcurrentMethodResolver concurrent_method_resolver;
  MultiMethodInliner inliner(scope, init_classes_with_side_effects, stores,
                             conf, candidates,
                             std::ref(concurrent_method_resolver),
                             inliner_config, /* min_sdk */ 0, InterDex);
  inliner.inline_methods();
  EXPECT_EQ(inliner.get_inlined().count(wrapper), 1);
  auto& caller_cfg = caller->get_code()->cfg();
  caller_cfg.remove_unreachable_blocks();
  EXPECT_TRUE(caller_cfg.return_blocks().empty());
}

TEST_F(MethodInlineTest, non_unique_inlined_registers) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod* foo_main;
  {
    auto* foo_m1 = make_a_method(foo_cls, "foo_m1", 1);
    auto* foo_m2 = make_a_method(foo_cls, "foo_m2", 2);
    candidates.insert(foo_m1);
    candidates.insert(foo_m2);
    // foo_main calls foo_m1 and foo_m2.
    foo_main =
        make_a_method_calls_others(foo_cls, "foo_main", {foo_m1, foo_m2});
    expected_inlined.insert(foo_m1);
    expected_inlined.insert(foo_m2);
  }
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.unique_inlined_registers = false;
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.clear_cfg(); });
  // Note: the position is an artifact and may get cleaned up.
  const auto& expected_str = R"(
    (
      (.pos:dbg_0 "Lfoo;.foo_main:()V" UnknownSource 0)
      (const v0 1)
      (const v0 2)
      (return-void)
    )
  )";
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, inline_beneficial_on_average_after_constant_prop) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    foo_main = make_a_method_calls_others_with_arg(foo_cls,
                                                   "foo_main",
                                                   {
                                                       {check_method, 1},
                                                       {check_method, 1},
                                                       {check_method, 1},
                                                       {check_method, 1},
                                                       {check_method, 1},
                                                       {check_method, 1},
                                                   });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (return-void)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest,
       inline_beneficial_for_particular_instance_after_constant_prop) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    foo_main = make_a_method_calls_others_with_arg(foo_cls,
                                                   "foo_main",
                                                   {
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 1},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                   });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (return-void)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, intradex_legal_after_constant_prop) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = true;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  auto* bar_cls = create_a_class("Lbar;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    store.add_classes({bar_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_precondition_method(bar_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    foo_main = make_a_method_calls_others_with_arg(foo_cls,
                                                   "foo_main",
                                                   {
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 1},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                   });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Lbar;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lbar;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lbar;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lbar;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lbar;.check:(I)V")
      (return-void)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(
    MethodInlineTest,
    inline_beneficial_for_particular_instance_after_constant_prop_and_local_dce) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_silly_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    foo_main = make_a_method_calls_others_with_arg(foo_cls,
                                                   "foo_main",
                                                   {
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 1},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                   });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (return-void)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, throw_after_no_return) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_silly_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times. Already the first call is one
    // that will always throw.
    foo_main = make_a_method_calls_others_with_arg(foo_cls,
                                                   "foo_main",
                                                   {
                                                       {check_method, 0},
                                                       {check_method, 0},
                                                       {check_method, 1},
                                                   });
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.throw_after_no_return = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), 0);

  const auto& expected_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "Lfoo;.check:(I)V")
      (unreachable v1)
      (throw v1)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, boxed_boolean) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_unboxing_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    auto* FALSE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;"));
    always_assert(FALSE_field != nullptr);
    auto* TRUE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.TRUE:Ljava/lang/Boolean;"));
    always_assert(TRUE_field != nullptr);
    foo_main =
        make_a_method_calls_others_with_arg(foo_cls,
                                            "foo_main",
                                            {
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                                {check_method, TRUE_field},
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                            });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  UnorderedSet<DexMethodRef*> pure_methods{
      DexMethod::get_method("Ljava/lang/Boolean;.booleanValue:()Z")};
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex,
      /* true_virtual_callers */ {},
      /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, pure_methods);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (.pos:dbg_0 "Lfoo;.foo_main:()V" UnknownSource 0)
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (return-void)
    )
  )";
  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, boxed_boolean_without_shrinking) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_unboxing_precondition_method(foo_cls, "check");
    candidates.insert(check_method);
    // foo_main calls check_method a few times.
    auto* FALSE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;"));
    always_assert(FALSE_field != nullptr);
    auto* TRUE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.TRUE:Ljava/lang/Boolean;"));
    always_assert(TRUE_field != nullptr);
    foo_main =
        make_a_method_calls_others_with_arg(foo_cls,
                                            "foo_main",
                                            {
                                                {check_method, TRUE_field},
                                                {check_method, FALSE_field},
                                            });
    expected_inlined.insert(check_method);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  check_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  UnorderedSet<DexMethodRef*> pure_methods{
      DexMethod::get_method("Ljava/lang/Boolean;.booleanValue:()Z")};
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex,
      /* true_virtual_callers */ {},
      /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, pure_methods);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), expected_inlined.size());
  for (auto* method : expected_inlined) {
    EXPECT_EQ(inlined.count(method), 1);
  }

  const auto& expected_str = R"(
    (
      (.pos:dbg_0 "Lfoo;.foo_main:()V" UnknownSource 0)
      (sget-object "Ljava/lang/Boolean;.TRUE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (sget-object "Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "Lfoo;.check:(Ljava/lang/Boolean;)V")
      (return-void)
    )
  )";

  foo_main->get_code()->clear_cfg();
  auto* actual = foo_main->get_code();
  auto expected = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected.get(), actual);
}

TEST_F(MethodInlineTest, visibility_change_static_invoke) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.callee:()V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);
  DexMethod* nested_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.nested_callee:()V"));
  nested_callee->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  DexMethod* caller_inside = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.caller_inside:()V"));
  caller_inside->make_concrete(ACC_PRIVATE,
                               /* is_virtual */ false);

  DexMethod* nested_callee_2 = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.nested_callee_2:()V"));
  nested_callee_2->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:()V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);
  foo_cls->add_method(callee);
  foo_cls->add_method(nested_callee);
  foo_cls->add_method(nested_callee_2);
  foo_cls->add_method(caller_inside);

  const auto& caller_str = R"(
    (
      (const v0 0)
      (invoke-static () "LFoo;.callee:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& callee_str = R"(
    (
      (const v0 1)

      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LFoo;.<init>:()V")
      (invoke-direct (v1) "LFoo;.nested_callee:()V")

      (if-eqz v0 :after)

      (:exit)
      (const v1 2)
      (return-void)

      (:after)
      (const v2 3)
      (goto :exit)
    )
  )";

  const auto& caller_inside_str = R"(
    (
      (load-param-object v1)
      (invoke-direct (v1) "LFoo;.nested_callee:()V")
      (const v0 0)
      (return-void)
    )
  )";

  const auto& nested_callee_str = R"(
    (
      (load-param-object v1)
      (invoke-direct (v1) "LFoo;.nested_callee_2:()V")
      (const v0 0)
      (return-void)
    )
  )";

  const auto& nested_callee_2_str = R"(
    (
      (load-param-object v1)
      (const v0 0)
      (return-void)
    )
  )";

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));
  nested_callee->set_code(assembler::ircode_from_string(nested_callee_str));
  caller_inside->set_code(assembler::ircode_from_string(caller_inside_str));
  nested_callee_2->set_code(assembler::ircode_from_string(nested_callee_2_str));
  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(callee);
    candidates.insert(nested_callee);
    expected_inlined.insert(callee);
    expected_inlined.insert(nested_callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.run_local_dce = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();
  nested_callee->get_code()->build_cfg();
  caller_inside->get_code()->build_cfg();
  nested_callee_2->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();
  nested_callee->get_code()->clear_cfg();
  caller_inside->get_code()->clear_cfg();
  nested_callee_2->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  EXPECT_TRUE(is_public(nested_callee_2));

  // visibility does not change, as the call to nested_callee is
  // futher inlined to nested_callee's code
  EXPECT_TRUE(is_private(nested_callee));

  const auto& caller_expected_str = R"(
    (
      (.pos:dbg_0 "LBar;.caller:()V" UnknownSource 0)
      (const v0 0)
      (.pos:dbg_1 "LFoo;.callee:()V" UnknownSource 0 dbg_0)
      (const v1 1)
      (new-instance "LFoo;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "LFoo;.<init>:()V")
      (move-object v5 v2)
      (invoke-static (v5) "LFoo;.nested_callee_2:(LFoo;)V")
      (const v4 0)
      (if-eqz v1 :L1)
      (:L0)
      (const v2 2)
      (.pos:dbg_2 "LBar;.caller:()V" UnknownSource 0)
      (return-void)
      (:L1)
      (const v3 3)
      (goto :L0)
    )
  )";

  auto* caller_actual = caller->get_code();
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());

  const auto& caller_inside_expected_str = R"(
    (
      (load-param-object v1)
      (.pos:dbg_0 "LFoo;.caller_inside:()V" UnknownSource 0)
      (move-object v3 v1)
      (invoke-static (v3) "LFoo;.nested_callee_2:(LFoo;)V")
      (const v2 0)
      (const v0 0)
      (return-void)
    )
  )";

  auto* caller_inside_actual = caller_inside->get_code();
  auto caller_inside_expected =
      assembler::ircode_from_string(caller_inside_expected_str);
  EXPECT_CODE_EQ(caller_inside_actual, caller_inside_expected.get());

  const auto& nested_callee_expected_str = R"(
    (
      (load-param-object v1)
      (invoke-static (v1) "LFoo;.nested_callee_2:(LFoo;)V")
      (const v0 0)
      (return-void)
    )
  )";

  auto* nested_callee_actual = nested_callee->get_code();
  auto nested_callee_expected =
      assembler::ircode_from_string(nested_callee_expected_str);
  EXPECT_CODE_EQ(nested_callee_actual, nested_callee_expected.get());
}

TEST_F(MethodInlineTest, unused_result) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.callee:(I)I"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (const v0 0)
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& callee_str = R"(
    (
      (load-param v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (return v0)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(callee);
    expected_inlined.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.multiple_callers = true;
  inliner_config.use_call_site_summaries = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (return-void)
    )
  )";

  auto* caller_actual = caller->get_code();
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// top-down call-site analysis will determine that it's beneficial to inline
// across all nested call-sites
TEST_F(MethodInlineTest, caller_caller_callee_call_site) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* outer_caller = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.outer_caller:()V"));
  outer_caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* inner_caller = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.inner_caller:(I)V"));
  inner_caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.callee:(I)I"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  foo_cls->add_method(outer_caller);
  foo_cls->add_method(inner_caller);
  foo_cls->add_method(callee);

  const auto& outer_caller_str = R"(
    (
      (const v0 1)
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (invoke-static (v0) "LFoo;.inner_caller:(I)V")
      (return-void)
    )
  )";

  outer_caller->set_code(assembler::ircode_from_string(outer_caller_str));

  const auto& inner_caller_str = R"(
    (
      (load-param v0)
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (invoke-static (v0) "LFoo;.callee:(I)I")
      (return-void)
    )
  )";

  inner_caller->set_code(assembler::ircode_from_string(inner_caller_str));

  const auto& callee_str = R"(
    (
      (load-param v0)
      (if-nez v0 :exit)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (add-int v0 v0 v0)
      (:exit)
      (return v0)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(inner_caller);
    candidates.insert(callee);
    expected_inlined.insert(inner_caller);
    expected_inlined.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.multiple_callers = true;
  inliner_config.use_call_site_summaries = true;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.compute_pure_methods = false;

  outer_caller->get_code()->build_cfg();
  inner_caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  outer_caller->get_code()->clear_cfg();
  inner_caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  const auto& outer_caller_expected_str = R"(
    (
      (return-void)
    )
  )";

  auto* outer_caller_actual = outer_caller->get_code();

  // Let's filter out all positions.
  // TODO: Enhance position filtering so that we don't get redundant positions.
  remove_position(outer_caller_actual);

  auto outer_caller_expected =
      assembler::ircode_from_string(outer_caller_expected_str);
  EXPECT_CODE_EQ(outer_caller_actual, outer_caller_expected.get());
}

namespace {

// A new class `LFoo;` with these methods; a test adds more methods with
// `make`. Every call is repeated ten times, which makes `callee` too large to
// inline unless its `x == 0` case is removed.
//   static void outer() { for 10 times: inner(1); }
//   static void inner(int x) { for 10 times: callee(x); }
//   static int callee(int x) {
//     if (x == 0) { for 10 times: Bar.effect(); }
//     return x;
//   }
struct SpecializableInner {
  DexClass* foo_cls{create_a_class("LFoo;")};

  DexMethod* make(const char* name, const std::string& code) const {
    auto* method = DexMethod::make_method(name)->make_concrete(
        ACC_PUBLIC | ACC_STATIC, assembler::ircode_from_string(code),
        /* is_virtual */ false);
    foo_cls->add_method(method);
    return method;
  }

  static std::string repeat(const std::string& code) {
    std::string result;
    for (int i = 0; i < 10; i++) {
      result += code;
    }
    return result;
  }

  DexMethod* outer{make(
      "LFoo;.outer:()V",
      "((const v0 1)" + repeat(R"((invoke-static (v0) "LFoo;.inner:(I)V"))") +
          "(return-void))")};
  DexMethod* inner{
      make("LFoo;.inner:(I)V",
           "((load-param v0)" +
               repeat(R"((invoke-static (v0) "LFoo;.callee:(I)I"))") +
               "(return-void))")};
  DexMethod* callee{
      make("LFoo;.callee:(I)I",
           "((load-param v0) (if-nez v0 :exit)" +
               repeat(R"((invoke-static () "LBar;.effect:()V"))") +
               "(:exit) (return v0))")};

  // Runs the inliner with call-site summaries, with `inner` and `callee` as
  // its candidates, and returns how many calls of `effect` or `callee` are
  // left in `inner`.
  size_t inline_and_count_calls_in_inner() const {
    ConcurrentMethodResolver concurrent_method_resolver;
    DexStoresVector stores;
    {
      DexStore store("root");
      store.add_classes({});
      store.add_classes({foo_cls});
      stores.push_back(std::move(store));
    }
    UnorderedSet<DexMethod*> candidates{inner, callee};
    auto scope = build_class_scope(stores);
    api::LevelChecker::init(0, scope);
    inliner::InlinerConfig inliner_config;
    inliner_config.populate(scope);
    inliner_config.multiple_callers = true;
    inliner_config.use_call_site_summaries = true;
    inliner_config.throws_inline = true;
    inliner_config.shrinker.run_local_dce = true;
    inliner_config.shrinker.run_const_prop = true;
    inliner_config.shrinker.compute_pure_methods = false;
    walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });
    {
      ConfigFiles conf(Json::nullValue);
      init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
          scope, /* create_init_class_insns */ false);
      MultiMethodInliner inliner(
          scope, init_classes_with_side_effects, stores, conf, candidates,
          std::ref(concurrent_method_resolver), inliner_config,
          /* min_sdk */ 0, InterDex,
          /* true_virtual_callers */ {},
          /* inline_for_speed */ nullptr,
          /* analyze_and_prune_inits */ false, {});
      inliner.inline_methods();
    }
    walk::code(scope, [](auto*, IRCode& code) { code.clear_cfg(); });

    size_t calls = 0;
    for (const auto& mie : InstructionIterable(inner->get_code())) {
      if (mie.insn->has_method()) {
        const auto name = mie.insn->get_method()->get_name()->str();
        calls += static_cast<size_t>(name == "effect" || name == "callee");
      }
    }
    return calls;
  }
};

} // namespace

// Every invoke of `inner` passes 1, but a method handle (tool-generated here)
// of `inner` can call it with 0, so the call-site summaries do not assume that
// `x` is 1 in `inner`, and its calls keep running `effect` when `x` is 0.
TEST_F(MethodInlineTest, call_site_summaries_do_not_specialize_handle_callee) {
  SpecializableInner foo;
  foo.make("LFoo;.handle:()V", R"((
    (const-method-handle invoke-static "LFoo;.inner:(I)V")
    (move-result-pseudo-object v0)
    (return-void)
  ))");

  EXPECT_GT(foo.inline_and_count_calls_in_inner(), 0u);
}

// Adds `static void other() { inner(1); }`, so that skipping `outer` would
// still leave a caller that passes 1. Every invoke of `inner` that Redex sees
// passes 1, but `outer` is marked `no_optimizations`: another build of `outer`
// may run and pass 0. Then `inner(0)` must still reach `Bar.effect()`.
TEST_F(MethodInlineTest,
       call_site_summaries_do_not_trust_no_optimizations_caller) {
  SpecializableInner foo;
  foo.outer->rstate.set_no_optimizations();
  foo.make("LFoo;.other:()V", R"((
    (const v0 1)
    (invoke-static (v0) "LFoo;.inner:(I)V")
    (return-void)
  ))");

  EXPECT_GT(foo.inline_and_count_calls_in_inner(), 0u);
}

// Adds `static void guarded() { int x = 0; if (x != 0) { inner(x); } }`.
// The bytecode of `guarded` never reaches its call of `inner`, and the calls
// in `outer` pass 1. But `guarded` is marked `no_optimizations`: another build
// of `guarded` may run and call `inner(0)`, which must still reach
// `Bar.effect()`.
TEST_F(MethodInlineTest,
       call_site_summaries_do_not_skip_no_optimizations_call_in_dead_block) {
  SpecializableInner foo;
  auto* guarded = foo.make("LFoo;.guarded:()V", R"((
    (const v0 0)
    (if-eqz v0 :skip)
    (invoke-static (v0) "LFoo;.inner:(I)V")
    (:skip)
    (return-void)
  ))");
  guarded->rstate.set_no_optimizations();

  EXPECT_GT(foo.inline_and_count_calls_in_inner(), 0u);
}

TEST_F(MethodInlineTest,
       dont_inline_callee_with_tries_and_no_catch_all_at_sketchy_call_site) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.sketchyCaller:()V"));
  caller->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  DexMethod* callee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.callee:()V"));
  callee->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (load-param v0)
      (monitor-enter v0)

      (.try_start a)
      (invoke-static () "LBar;.canThrowInsideTry:()V")
      (.try_end a)
      (invoke-direct (v0) "LFoo;.callee:()V")

      (.catch (a))
      (monitor-exit v0)
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& callee_str = R"(
    (
      (load-param-object v0)

      (.try_start a)
      (invoke-static () "LBar;.canThrowNotImportant:()V")
      (.try_end a)

      (.catch (a) "LSomeSpecificType;")
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  DexStoresVector stores;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  UnorderedSet<DexMethod*> candidates{callee};
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk, IntraDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), 0);
  }
}

TEST_F(MethodInlineTest, dont_inline_sketchy_callee_into_into_try) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.sketchy_callee:()V"));
  callee->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (load-param-object v0)

      (.try_start a)
      (invoke-direct (v0) "LFoo;.sketchy_callee:()V")
      (.try_end a)

      (.catch (a) "LWhatEver;")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& callee_str = R"(
    (
      (load-param v0)
      (monitor-enter v0)

      (.try_start a)
      (invoke-static () "LBar;.canThrowNotImportant:()V")
      (.try_end a)
      (invoke-static () "LBar;.canThrowOutsideTry:()V")

      (.catch (a))
      (monitor-exit v0)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  DexStoresVector stores;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  UnorderedSet<DexMethod*> candidates{callee};
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk, IntraDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), 0);
  }
}

TEST_F(MethodInlineTest, inline_with_string_analyzer) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (const-string "Different String")
      (move-result-pseudo-object v1)
      (if-ne v0 v1 :exit)
      (const v2 0)
      (throw v2)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
    expected_inlined.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.multiple_callers = true;
  inliner_config.use_call_site_summaries = true;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ false, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (return-void)
    )
  )";

  auto* caller_actual = caller->get_code();

  // Let's filter out all positions.
  // TODO: Enhance position filtering so that we don't get redundant positions.
  remove_position(caller_actual);

  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

/// testing parameter max_cost_for_constant_propagation
TEST_F(MethodInlineTest, max_cost_for_constant_propagation) {
  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;
  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  auto* foo_cls = create_a_class("Lfoo;");
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  DexMethod *check_method, *small_method, *foo_main;
  {
    create_runtime_exception_init();
    check_method = make_unboxing_precondition_method(foo_cls, "check");
    small_method = make_small_method_with_one_arg(foo_cls, "small");
    candidates.insert(check_method);
    candidates.insert(small_method);
    // foo_main calls check_method a few times.
    auto* FALSE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.FALSE:Ljava/lang/Boolean;"));
    always_assert(FALSE_field != nullptr);
    auto* TRUE_field = dynamic_cast<DexField*>(
        DexField::get_field("Ljava/lang/Boolean;.TRUE:Ljava/lang/Boolean;"));
    always_assert(TRUE_field != nullptr);
    foo_main =
        make_a_method_calls_others_with_arg(foo_cls,
                                            "foo_main",
                                            {
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                                {check_method, TRUE_field},
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                                {check_method, FALSE_field},
                                                {small_method, TRUE_field},
                                            });
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  // set the cost threshold so low, the effect is that
  // inliner would think it is too expensive to analyze for inlining
  // thus end up no inlining. this number 8 is carefully chosen as to
  // let check_method fail to inline and small_method go
  inliner_config.max_cost_for_constant_propagation = 8;
  check_method->get_code()->build_cfg();
  small_method->get_code()->build_cfg();
  foo_main->get_code()->build_cfg();
  UnorderedSet<DexMethodRef*> pure_methods{
      DexMethod::get_method("Ljava/lang/Boolean;.booleanValue:()Z")};
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  int min_sdk = 0;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, min_sdk,
      intra_dex ? IntraDex : InterDex,
      /* true_virtual_callers */ {},
      /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, pure_methods);
  inliner.inline_methods();
  auto inlined = inliner.get_inlined();
  EXPECT_EQ(inlined.size(), 1);
  EXPECT_EQ(inlined.count(check_method), 0);
  EXPECT_EQ(inlined.count(small_method), 1);
}

TEST_F(MethodInlineTest, inline_init_not_relaxed) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:()V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);

  const auto& caller_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LFoo;.<init>:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  const auto& caller_expected_str = caller_str;
  auto* caller_actual = caller->get_code();
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// Exercises L15.
TEST_F(MethodInlineTest, inline_init_relaxed) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:()V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);

  const auto& caller_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LFoo;.<init>:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);
  expected_inlined.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (return-void)
    )
  )";
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

TEST_F(MethodInlineTest, inline_init_relaxed_finalize) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:()V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);
  DexMethod* finalize =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.finalize:()V"));
  finalize->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);
  foo_cls->add_method(finalize);

  const auto& caller_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LFoo;.<init>:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  const auto& caller_expected_str = caller_str;
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

TEST_F(MethodInlineTest, inline_init_relaxed_stores) {
  auto* s = assembler::class_from_string(R"(
    (class (public) "LS;"
      (method (public constructor) "LS;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (return-void)
        )
      )
    )
  )");

  auto* x = assembler::class_from_string(R"(
    (class (public) "LX;" extends "LS;"
      (method (public constructor) "LX;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "LS;.<init>:()V")
          (return-void)
        )
      )
    )
  )");
  auto* x_init = x->get_ctors().at(0);

  auto* use = assembler::class_from_string(R"(
    (class (public) "LUse;"
      (method (public static) "LUse;.a:()V"
        (
          (new-instance "LX;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "LX;.<init>:()V")
          (return-void)
        )
      )
    )
  )");
  auto* caller = use->get_all_methods().at(0);

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined; // intentionally empty.
  {
    DexStore store("classes");
    store.add_classes({});
    store.add_classes({use, s});
    stores.push_back(std::move(store));
  }
  {
    DexStore store("x", {"classes"});
    store.add_classes({x});
    stores.push_back(std::move(store));
  }

  candidates.insert(x_init);

  auto scope = build_class_scope(stores);
  for (auto* cls : scope) {
    for (auto* m : cls->get_all_methods()) {
      auto* code = m->get_code();
      if (code != nullptr) {
        code->build_cfg();
      }
    }
  }

  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();

  // Unchanged from above.
  const auto& caller_expected_str = R"(
    (
      (new-instance "LX;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LX;.<init>:()V")
      (return-void)
    )
  )";
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// Exercises L15, L16.
TEST_F(MethodInlineTest, inline_init_unfinalized_relaxed) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexField* field =
      dynamic_cast<DexField*>(DexField::make_field("LFoo;.final_field:Z"));
  field->make_concrete(ACC_PUBLIC);
  foo_cls->add_field(field);
  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:(I)V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);

  const auto& caller_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (const v2 0)
      (invoke-direct (v1 v2) "LFoo;.<init>:(I)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (load-param v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 0)
      (iput-boolean v2 v0 "LFoo;.final_field:Z")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);
  expected_inlined.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;
  inliner_config.unfinalize_perf_mode = inliner::UnfinalizePerfMode::NONE;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    UnorderedSet<const DexMethod*> unfinalized_init_methods{init};
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, /* configured_pure_methods */ {},
        /* min_sdk_api */ nullptr, /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, &unfinalized_init_methods);
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (const v5 0)
      (iput-boolean v5 v1 "LFoo;.final_field:Z")
      (write-barrier)
      (return-void)
    )
  )";
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// Exercises L15.
TEST_F(MethodInlineTest, inline_init_no_unfinalized_relaxed) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */
                        false);

  DexField* field =
      dynamic_cast<DexField*>(DexField::make_field("LFoo;.not_final_field:Z"));
  field->make_concrete(ACC_PUBLIC);
  foo_cls->add_field(field);
  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:(I)V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);

  const auto& caller_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (const v2 0)
      (invoke-direct (v1 v2) "LFoo;.<init>:(I)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (load-param v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 0)
      (iput-boolean v2 v0 "LFoo;.not_final_field:Z")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);
  expected_inlined.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, /* configured_pure_methods */ {},
        /* min_sdk_api */ nullptr, /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ {});
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Ljava/lang/Object;.<init>:()V")
      (const v5 0)
      (iput-boolean v5 v1 "LFoo;.not_final_field:Z")
      (return-void)
    )
  )";
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

TEST_F(MethodInlineTest, inline_init_unfinalized_with_finalize_norelax) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* bar_cls = create_a_class("LBar;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LBar;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexField* field =
      dynamic_cast<DexField*>(DexField::make_field("LFoo;.final_field:Z"));
  field->make_concrete(ACC_PUBLIC);
  foo_cls->add_field(field);
  DexMethod* init =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.<init>:(I)V"));
  init->make_concrete(ACC_CONSTRUCTOR | ACC_PUBLIC, /* is_virtual */ false);

  DexMethod* finalize =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.finalize:()V"));
  finalize->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  bar_cls->add_method(caller);

  foo_cls->add_method(init);
  foo_cls->add_method(finalize);

  const auto& caller_str = R"(
    (
      (const v2 0)
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1 v2) "LFoo;.<init>:(I)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));

  const auto& init_str = R"(
    (
      (load-param-object v0)
      (load-param v1)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v2 0)
      (iput-boolean v2 v0 "LFoo;.not_final_field:Z")
      (return-void)
    )
  )";

  init->set_code(assembler::ircode_from_string(init_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls, bar_cls});
    stores.push_back(std::move(store));
  }
  candidates.insert(init);

  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.shrinker.run_copy_prop = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.relaxed_init_inline = true;

  caller->get_code()->build_cfg();
  init->get_code()->build_cfg();

  {
    UnorderedSet<const DexMethod*> unfinalized_init_methods{init};
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 21; // the "relaxed init inline" mode only kicks in starting
                      // with min_sdk 21.
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex,
        /* true_virtual_callers */ {},
        /* inline_for_speed */ nullptr,
        /* analyze_and_prune_inits */ true, /* configured_pure_methods */ {},
        /* min_sdk_api */ nullptr, /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, &unfinalized_init_methods);
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
  }

  caller->get_code()->clear_cfg();
  init->get_code()->clear_cfg();

  // Unchanged from above.
  const auto& caller_expected_str = R"(
    (
      (const v2 0)
      (new-instance "LFoo;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1 v2) "LFoo;.<init>:(I)V")
      (return-void)
    )
  )";
  auto* caller_actual = caller->get_code();
  remove_position(caller_actual);
  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// Given a hot callsite and a hot callee (= callee with hot entry-point block)
// that has significant cold code portion, test "partial inlining" where the
// inliner peels off the hot (and pure) portion of the callee and inlines it,
// leaving behind a call to the callee as a fallthrough case.
TEST_F(MethodInlineTest, partially_inline) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v0 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
    expected_inlined.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex);
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20 callsite)
      (move-object v3 v1)
      (if-eqz v1 :L1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (invoke-static (v3) "LFoo;.callee:(Ljava/lang/Object;)V")
    (:L1)
      (.src_block "LFoo;.caller:()V" 4294967295 (1.0 1.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (move-object v4 v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20 callsite)
      (move-object v6 v4)
      (if-eqz v4 :L2)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (invoke-static (v6) "LFoo;.callee:(Ljava/lang/Object;)V")
    (:L2)
      (.src_block "LFoo;.caller:()V" 4294967295 (1.0 1.0))
      (return-void)
    )
  )";

  auto* caller_actual = caller->get_code();

  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// A true-virtual call site poisons only itself: the caller's other, ordinary
// call sites remain eligible for partial inlining. This pins the
// `it2 == cvc.insns.end()` branch of `get_callee`, which those ordinary call
// sites take because their caller has a true-virtual call site elsewhere.
TEST_F(MethodInlineTest,
       partially_inline_with_unrelated_true_virtual_callsite) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* vcallee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.vcallee:()V"));
  vcallee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);
  foo_cls->add_method(vcallee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v2 0)
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-virtual (v2) "LFoo;.vcallee:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v0 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  const auto& vcallee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.vcallee:()V" 1 (1.0 1.0))
      (return-void)
    )
  )";

  vcallee->set_code(assembler::ircode_from_string(vcallee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    // `vcallee` is deliberately not a candidate: it must enter
    // `m_caller_callee` only via `true_virtual_callers`, so that it lands in
    // `exclusive_callees` while `callee` does not.
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();
  vcallee->get_code()->build_cfg();

  // Register only the invoke-virtual, so the two invoke-statics miss in
  // `cvc.insns` while the caller still has an entry in
  // `m_caller_virtual_callees`.
  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      true_virtual_callers[vcallee].caller_insns[caller].insert(mie.insn);
    }
  }
  ASSERT_EQ(true_virtual_callers[vcallee].caller_insns[caller].size(), 1);

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    // Both ordinary call sites get partially inlined.
    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();
  vcallee->get_code()->clear_cfg();
}

// A callee reached only through a true virtual must not be inlined at a call
// site that was NOT registered as one: `get_callee` returns nullopt there. That
// guard is what makes it safe for the test above to stop blocking partial
// inlining across the rest of the method.
TEST_F(MethodInlineTest,
       no_partial_inline_at_an_unregistered_exclusive_callee_site) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* vcallee =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.vcallee:()V"));
  vcallee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);
  foo_cls->add_method(vcallee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v2 0)
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-virtual (v2) "LFoo;.vcallee:()V")
      (invoke-virtual (v2) "LFoo;.vcallee:()V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v0 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  const auto& vcallee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.vcallee:()V" 1 (1.0 1.0))
      (return-void)
    )
  )";

  vcallee->set_code(assembler::ircode_from_string(vcallee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    // `vcallee` is deliberately not a candidate: it must enter
    // `m_caller_callee` only via `true_virtual_callers`, so that it lands in
    // `exclusive_callees` while `callee` does not.
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();
  vcallee->get_code()->build_cfg();

  // Register only the invoke-virtual, so the two invoke-statics miss in
  // `cvc.insns` while the caller still has an entry in
  // `m_caller_virtual_callees`.
  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      true_virtual_callers[vcallee].caller_insns[caller].insert(mie.insn);
      break;
    }
  }
  ASSERT_EQ(true_virtual_callers[vcallee].caller_insns[caller].size(), 1);

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    // The ordinary call sites are unaffected, as in the test above.
    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);

    // The real assertion. `partially_inlined` is 2 either way, so it cannot see
    // this: what distinguishes the two behaviours is which of the two
    // invoke-virtuals survives. The registered one is inlined; the unregistered
    // one resolves to a callee that only ever arrives through a true virtual,
    // so `get_callee` must return nullopt and leave it alone. Drop the
    // exclusivity check and this count goes to 0.
    size_t surviving_virtual_calls = 0;
    for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
      if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
        surviving_virtual_calls++;
      }
    }
    EXPECT_EQ(surviving_virtual_calls, 1u)
        << "the unregistered call site of an exclusive callee must not be "
           "inlined";
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();
  vcallee->get_code()->clear_cfg();
}

// A callsite may name an inherited method via the subtype it is invoked on.
// The fallback invocation names the callee, `LBase;.callee`, where the
// original names `LSub;.callee`; the receiver is a `LSub;` and hence also a
// `LBase;`, so that invocation is a valid stand-in.
TEST_F(MethodInlineTest, partially_inline_inherited_formal_method) {
  auto* base_cls = create_a_class("LBase;");
  ClassCreator sub_cc(DexType::make_type("LSub;"));
  sub_cc.set_super(base_cls->get_type());
  auto* sub_cls = sub_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LSub;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LBase;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  base_cls->add_method(callee);
  sub_cls->add_method(caller);

  // `LSub;` does not define `callee`, so both callsites resolve to
  // `LBase;.callee`.
  const auto& caller_str = R"(
    (
      (.src_block "LSub;.caller:()V" 1 (1.0 1.0))
      (.pos "LSub;.caller:()V" "Sub.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "LSub;.callee:(Ljava/lang/Object;)V")
      (invoke-virtual (v0 v1) "LSub;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LBase;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LBase;.callee:(Ljava/lang/Object;)V" "Base.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LBase;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LBase;.callee:(Ljava/lang/Object;)V" "Base.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({base_cls, sub_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex);
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  // Each peeled-off prefix falls back to an invocation naming the callee.
  size_t fallback_invokes = 0;
  for (const auto& mie : InstructionIterable(caller->get_code())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL &&
        mie.insn->get_method() == callee) {
      fallback_invokes++;
    }
  }
  EXPECT_EQ(fallback_invokes, 2u);
}

// A callee declared in an interface is invoked with an `invoke-interface`, so
// that is what the fallback invocation uses.
TEST_F(MethodInlineTest, partially_inline_interface_callee) {
  ClassCreator intf_cc(DexType::make_type("LI;"));
  intf_cc.set_super(type::java_lang_Object());
  intf_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* intf_cls = intf_cc.create();
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  // A default method: declared in an interface, and carrying code.
  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LI;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  intf_cls->add_method(callee);
  foo_cls->add_method(caller);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-interface (v0 v1) "LI;.callee:(Ljava/lang/Object;)V")
      (invoke-interface (v0 v1) "LI;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LI;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LI;.callee:(Ljava/lang/Object;)V" "I.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LI;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LI;.callee:(Ljava/lang/Object;)V" "I.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({intf_cls, foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex);
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  size_t fallback_invokes = 0;
  for (const auto& mie : InstructionIterable(caller->get_code())) {
    if (mie.insn->has_method() && mie.insn->get_method() == callee) {
      EXPECT_EQ(mie.insn->opcode(), OPCODE_INVOKE_INTERFACE);
      fallback_invokes++;
    }
  }
  EXPECT_EQ(fallback_invokes, 2u);
}

// A non-virtual callee is invoked with an `invoke-direct`, so that is what the
// fallback invocation uses.
TEST_F(MethodInlineTest, partially_inline_direct_callee) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PRIVATE, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-direct (v0 v1) "LFoo;.callee:(Ljava/lang/Object;)V")
      (invoke-direct (v0 v1) "LFoo;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex);
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  size_t fallback_invokes = 0;
  for (const auto& mie : InstructionIterable(caller->get_code())) {
    if (mie.insn->has_method() && mie.insn->get_method() == callee) {
      EXPECT_EQ(mie.insn->opcode(), OPCODE_INVOKE_DIRECT);
      fallback_invokes++;
    }
  }
  EXPECT_EQ(fallback_invokes, 2u);
}

// A true-virtual callsite reaches its unique implementation through a receiver
// cast: the callee is a `LFoo;` method while the callsite names `LBase;`. The
// cast must land ahead of the peeled-off prefix, so that the fallback
// invocation of `LFoo;.callee` sees the cast receiver.
TEST_F(MethodInlineTest, partially_inline_true_virtual_with_receiver_cast) {
  auto* base_cls = create_a_class("LBase;");
  base_cls->set_access(base_cls->get_access() | ACC_ABSTRACT);
  ClassCreator foo_cc(DexType::make_type("LFoo;"));
  foo_cc.set_super(base_cls->get_type());
  auto* foo_cls = foo_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* base_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LBase;.callee:(Ljava/lang/Object;)V"));
  base_callee->make_concrete(ACC_ABSTRACT, /* is_virtual */ true);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  base_cls->add_method(base_callee);
  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({base_cls, foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  // Both callsites resolve to `LFoo;.callee` only via a receiver cast, as the
  // true-virtual analysis would record it.
  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      true_virtual_callers[callee].caller_insns[caller].insert(mie.insn);
      true_virtual_callers[callee].inlined_invokes_need_cast.emplace(
          mie.insn, foo_cls->get_type());
    }
  }
  ASSERT_EQ(true_virtual_callers[callee].caller_insns[caller].size(), 2);

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  // Each fallback invocation must take its receiver from the cast, which
  // requires the cast to precede the argument copies that feed it.
  UnorderedMap<reg_t, bool> from_cast;
  bool pending_cast = false;
  size_t fallback_invokes = 0;
  for (const auto& mie : InstructionIterable(caller->get_code())) {
    auto* insn = mie.insn;
    auto op = insn->opcode();
    if (op == OPCODE_CHECK_CAST) {
      pending_cast = insn->get_type() == foo_cls->get_type();
    } else if (op == IOPCODE_MOVE_RESULT_PSEUDO_OBJECT) {
      if (pending_cast) {
        from_cast[insn->dest()] = true;
        pending_cast = false;
      }
    } else if (op == OPCODE_MOVE_OBJECT) {
      from_cast[insn->dest()] = from_cast[insn->src(0)];
    } else if (op == OPCODE_INVOKE_VIRTUAL && insn->get_method() == callee) {
      EXPECT_TRUE(from_cast[insn->src(0)]);
      fallback_invokes++;
    }
  }
  EXPECT_EQ(fallback_invokes, 2u);
}

// A receiver cast to a supertype of the callee's class, as a
// same-implementation cluster records, leaves the receiver something other than
// an instance of that class -- the fallback invocation of `LFoo;.callee` would
// not verify -- so such a callsite is not partially inlined.
TEST_F(MethodInlineTest,
       partially_inline_receiver_cast_to_supertype_regression) {
  auto* base_cls = create_a_class("LBase;");
  base_cls->set_access(base_cls->get_access() | ACC_ABSTRACT);
  ClassCreator foo_cc(DexType::make_type("LFoo;"));
  foo_cc.set_super(base_cls->get_type());
  auto* foo_cls = foo_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* base_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LBase;.callee:(Ljava/lang/Object;)V"));
  base_callee->make_concrete(ACC_ABSTRACT, /* is_virtual */ true);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  base_cls->add_method(base_callee);
  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({base_cls, foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  // Both callsites are registered with a cast to `LBase;`, which is what a
  // same-implementation cluster spanning several `LBase;` subtypes records.
  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      true_virtual_callers[callee].caller_insns[caller].insert(mie.insn);
      true_virtual_callers[callee].inlined_invokes_need_cast.emplace(
          mie.insn, base_cls->get_type());
    }
  }
  ASSERT_EQ(true_virtual_callers[callee].caller_insns[caller].size(), 2);

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 0u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();
}

// An invoke-interface callsite whose unique implementation is a class method:
// the receiver is cast to `LImpl;` and the fallback invocation devirtualizes to
// an `invoke-virtual` of `LImpl;.callee`, which dispatches on the receiver just
// as the original did.
TEST_F(MethodInlineTest, partially_inline_devirtualized_interface_callsite) {
  ClassCreator intf_cc(DexType::make_type("LI;"));
  intf_cc.set_super(type::java_lang_Object());
  intf_cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* intf_cls = intf_cc.create();

  ClassCreator impl_cc(DexType::make_type("LImpl;"));
  impl_cc.set_super(type::java_lang_Object());
  impl_cc.add_interface(intf_cls->get_type());
  auto* impl_cls = impl_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LImpl;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* intf_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LI;.callee:(Ljava/lang/Object;)V"));
  intf_callee->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LImpl;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  intf_cls->add_method(intf_callee);
  impl_cls->add_method(caller);
  impl_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LImpl;.caller:()V" 1 (1.0 1.0))
      (.pos "LImpl;.caller:()V" "Impl.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-interface (v0 v1) "LI;.callee:(Ljava/lang/Object;)V")
      (invoke-interface (v0 v1) "LI;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LImpl;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LImpl;.callee:(Ljava/lang/Object;)V" "Impl.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LImpl;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LImpl;.callee:(Ljava/lang/Object;)V" "Impl.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({intf_cls, impl_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  // Both interface callsites reach `LImpl;.callee` via a cast to `LImpl;`, as
  // the true-virtual analysis records for a sole implementation.
  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_INTERFACE) {
      true_virtual_callers[callee].caller_insns[caller].insert(mie.insn);
      true_virtual_callers[callee].inlined_invokes_need_cast.emplace(
          mie.insn, impl_cls->get_type());
    }
  }
  ASSERT_EQ(true_virtual_callers[callee].caller_insns[caller].size(), 2);

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    EXPECT_EQ(inliner.get_info().partially_inlined, 2u);
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  size_t fallback_invokes = 0;
  for (const auto& mie : InstructionIterable(caller->get_code())) {
    if (mie.insn->has_method() && mie.insn->get_method() == callee) {
      EXPECT_EQ(mie.insn->opcode(), OPCODE_INVOKE_VIRTUAL);
      fallback_invokes++;
    }
  }
  EXPECT_EQ(fallback_invokes, 2u);
}

// Partially inlining invoke-super is not supported.
TEST_F(MethodInlineTest, partially_inline_invoke_super_regression) {
  auto* base_cls = create_a_class("LBase;");
  ClassCreator foo_cc(DexType::make_type("LFoo;"));
  foo_cc.set_super(base_cls->get_type());
  auto* foo_cls = foo_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* base_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LBase;.callee:(Ljava/lang/Object;)V"));
  base_callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC, /* is_virtual */ true);

  base_cls->add_method(base_callee);
  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-super (v0 v1) "LFoo;.callee:(Ljava/lang/Object;)V")
      (move-result-pseudo-object v0)
      (invoke-super (v0 v1) "LFoo;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  base_callee->set_code(assembler::ircode_from_string(callee_str));
  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({base_cls, foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  base_callee->get_code()->build_cfg();
  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_SUPER) {
      true_virtual_callers[callee].caller_insns[caller].insert(mie.insn);
    }
  }
  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  base_callee->get_code()->clear_cfg();
  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  auto* caller_actual = caller->get_code();
  auto caller_expected = assembler::ircode_from_string(caller_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// The fallback invocation names the callee, so the receiver must be an
// instance of the callee's class. Here it is only known to be a `Base`, and
// no cast is on record, so partial inlining is off the table.
TEST_F(MethodInlineTest,
       partially_inline_non_matching_formal_method_regression) {
  auto* base_cls = create_a_class("LBase;");
  base_cls->set_access(base_cls->get_access() | ACC_ABSTRACT);
  ClassCreator foo_cc(DexType::make_type("LFoo;"));
  foo_cc.set_super(base_cls->get_type());
  auto* foo_cls = foo_cc.create();

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* base_callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LBase;.callee:(Ljava/lang/Object;)V"));
  base_callee->make_concrete(ACC_ABSTRACT, /* is_virtual */ true);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PRIVATE, /* is_virtual */ true);

  base_cls->add_method(base_callee);
  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (const v0 0)
      (const-string "Some string")
      (move-result-pseudo-object v1)
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (move-result-pseudo-object v0)
      (invoke-virtual (v0 v1) "LBase;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (load-param-object v1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v1 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (invoke-virtual (v0 v1) "LFoo;.callee:(Ljava/lang/Object;)V")
      (const v1 0)
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({base_cls, foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.virtual_inline = true;
  inliner_config.true_virtual_inline = true;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  CalleeCallerInsns true_virtual_callers;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_VIRTUAL) {
      true_virtual_callers[callee].caller_insns[caller].insert(mie.insn);
    }
  }
  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  auto* caller_actual = caller->get_code();
  auto caller_expected = assembler::ircode_from_string(caller_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}

// For debug info attachment a synthetic marker is used. Ensure it is gone
// in the case that the caller has no dex position itself to anchor on.
TEST_F(MethodInlineTest, partially_inline_dex_position_marker_gone) {
  auto* foo_cls = create_a_class("LFoo;");

  DexMethod* caller =
      dynamic_cast<DexMethod*>(DexMethod::make_method("LFoo;.caller:()V"));
  caller->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  DexMethod* callee = dynamic_cast<DexMethod*>(
      DexMethod::make_method("LFoo;.callee:(Ljava/lang/Object;)V"));
  callee->make_concrete(ACC_PUBLIC | ACC_STATIC, /* is_virtual */ false);

  foo_cls->add_method(caller);
  foo_cls->add_method(callee);

  const auto& caller_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (.pos "LFoo;.caller:()V" "Foo.java" 10)
      (move-result-pseudo-object v0)
      (invoke-static (v0) "LFoo;.callee:(Ljava/lang/Object;)V")
      (return-void)
    )
  )";

  caller->set_code(assembler::ircode_from_string(caller_str));
  caller->get_code()->set_debug_item(std::make_unique<DexDebugItem>());

  // We insert a "dummy" instruction into the cold portion of the callee to
  // make the callee large enough to make the transformation worthwhile.
  const auto& callee_str = R"(
    (
      (load-param-object v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20)
      (if-eqz v0 :exit)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 30)
      (const v1 0)
      (invoke-static (v1) "Ldummy;.dummy:(Ljava/lang/Object;)V")
      (throw v1)
      (:exit)
      (return-void)
    )
  )";

  callee->set_code(assembler::ircode_from_string(callee_str));

  ConcurrentMethodResolver concurrent_method_resolver;

  bool intra_dex = false;

  DexStoresVector stores;
  UnorderedSet<DexMethod*> candidates;
  std::unordered_set<DexMethod*> expected_inlined;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  {
    candidates.insert(caller);
    candidates.insert(callee);
    expected_inlined.insert(callee);
  }
  auto scope = build_class_scope(stores);
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.partial_hot_hot_inline = true;
  inliner_config.multiple_callers = false;
  inliner_config.use_call_site_summaries = false;
  inliner_config.throws_inline = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;

  caller->get_code()->build_cfg();
  callee->get_code()->build_cfg();

  {
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    int min_sdk = 0;
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, min_sdk,
        intra_dex ? IntraDex : InterDex);
    inliner.inline_methods();

    auto inlined = inliner.get_inlined();
    EXPECT_EQ(inlined.size(), expected_inlined.size());
    for (auto* method : expected_inlined) {
      EXPECT_EQ(inlined.count(method), 1);
    }
  }

  caller->get_code()->clear_cfg();
  callee->get_code()->clear_cfg();

  const auto& caller_expected_str = R"(
    (
      (.src_block "LFoo;.caller:()V" 1 (1.0 1.0))
      (const-string "Some string")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20 callsite)
      (move-object v3 v1)
      (if-eqz v1 :L1)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (invoke-static (v3) "LFoo;.callee:(Ljava/lang/Object;)V")
    (:L1)
      (.src_block "LFoo;.caller:()V" 4294967295 (1.0 1.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (move-object v4 v0)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 1 (1.0 1.0))
      (.pos "LFoo;.callee:(Ljava/lang/Object;)V" "Foo.java" 20 callsite)
      (move-object v6 v4)
      (if-eqz v4 :L2)
      (.src_block "LFoo;.callee:(Ljava/lang/Object;)V" 2 (0.0 0.0))
      (.pos:callsite "LFoo;.caller:()V" "Foo.java" 10)
      (invoke-static (v6) "LFoo;.callee:(Ljava/lang/Object;)V")
    (:L2)
      (.src_block "LFoo;.caller:()V" 4294967295 (1.0 1.0))
      (return-void)
    )
  )";

  auto* caller_actual = caller->get_code();

  auto caller_expected = assembler::ircode_from_string(caller_expected_str);
  EXPECT_CODE_EQ(caller_actual, caller_expected.get());
}
namespace {

// Runs MethodInlinePass with true-virtual inlining over prepared stores and
// returns its metrics. The pass leaves method bodies without a CFG.
auto run_method_inline_pass(DexStoresVector& stores, bool normal_primary_dex) {
  Json::Value config;
  config["inliner"]["virtual"] = true;
  config["inliner"]["true_virtual_inline"] = true;
  config["inliner"]["run_const_prop"] = false;
  config["InterDexPass"]["normal_primary_dex"] = normal_primary_dex;
  ConfigFiles conf(config);
  conf.parse_global_config();
  MethodInlinePass pass;
  PassManager manager({&pass}, conf);
  manager.run_passes(stores, conf);
  return manager.get_pass_info().at(0).metrics;
}

// Runs MethodInlinePass with relaxed init inlining over prepared stores and
// returns its metrics. `relaxed_init_inline_maybe_anonymous` keeps its default
// unless `maybe_anonymous` is set. The pass leaves method bodies without a CFG.
auto run_relaxed_init_method_inline_pass(DexStoresVector& stores,
                                         bool maybe_anonymous) {
  Json::Value config;
  config["inliner"]["relaxed_init_inline"] = true;
  if (maybe_anonymous) {
    config["inliner"]["relaxed_init_inline_maybe_anonymous"] = true;
  }
  config["inliner"]["unfinalize_relaxed_init_inline"] = true;
  config["inliner"]["unfinalize_perf_mode"] = "none";
  ConfigFiles conf(config);
  conf.parse_global_config();
  RedexOptions options;
  options.min_sdk = 21;
  MethodInlinePass pass;
  PassManager manager({&pass}, conf, options);
  manager.run_passes(stores, conf);
  return manager.get_pass_info().at(0).metrics;
}

// `LHelper;.choose:(I)I` returns 10 for 0 and 20 otherwise.
DexClass* make_choose_helper() {
  return assembler::class_from_string(R"(
    (class (public) "LHelper;"
      (method (public static) "LHelper;.choose:(I)I"
        (
          (load-param v0)
          (if-eqz v0 :zero)
          (const v1 20)
          (return v1)
          (:zero)
          (const v1 10)
          (return v1)
        )
      )
    )
  )");
}

// An implementation of `LI;.get:(I)I` that returns `LHelper;.choose(x)`.
DexClass* make_choosing_impl(const std::string& type,
                             const std::string& super = "") {
  return assembler::class_from_string(
      "(class (public) \"" + type + "\" " + super +
      " implements \"LI;\" (method (public) \"" + type +
      ".get:(I)I\" ((load-param-object v0) (load-param v1) (invoke-static "
      "(v1) \"LHelper;.choose:(I)I\") (move-result v2) (return v2))))");
}

// A static `use:(LI;)I` that returns `get(arg)` on its argument.
DexClass* make_constant_caller(const std::string& type, int arg) {
  return assembler::class_from_string(
      "(class (public) \"" + type + "\" (method (public static) \"" + type +
      ".use:(LI;)I\" ((load-param-object v0) (const v1 " + std::to_string(arg) +
      ") (invoke-interface (v0 v1) \"LI;.get:(I)I\") (move-result v2) "
      "(return v2))))");
}

// The helper may be inlined without specialization, so either form is valid.
bool keeps_choose_result(DexMethod* method, int64_t value) {
  const auto* choose = DexMethod::get_method("LHelper;.choose:(I)I");
  method->get_code()->build_cfg();
  for (auto& mie : InstructionIterable(method->get_code()->cfg())) {
    if ((mie.insn->opcode() == OPCODE_INVOKE_STATIC &&
         mie.insn->get_method() == choose) ||
        (opcode::is_a_const(mie.insn->opcode()) &&
         mie.insn->get_literal() == value)) {
      return true;
    }
  }
  return false;
}

// `LA;` sorts first, so shared calls are recorded against its representative
// method but may run the other implementations despite their super calls
// passing 0. The extra implementation also adds a second shared caller.
void check_identical_implementation_callers(bool keep_shared_calls,
                                            bool extra_implementation) {
  auto* intf_cls = assembler::class_from_string(
      R"((interface (public) "LI;" (method "LI;.get:(I)I")))");
  auto* b_cls = make_choosing_impl("LB;");
  auto* caller_cls = make_constant_caller("LCaller;", 1);
  if (keep_shared_calls) {
    caller_cls->get_dmethods().at(0)->rstate.set_no_optimizations();
  }
  auto make_super_caller = [](const std::string& type,
                              const std::string& base) {
    return assembler::class_from_string(
        "(class (public) \"" + type + "\" extends \"" + base +
        "\" (method (public) \"" + type +
        ".use:()I\" ((load-param-object v0) (const v1 0) "
        "(invoke-super (v0 v1) \"" +
        base + ".get:(I)I\") (move-result v2) (return v2))))");
  };
  auto* sub_cls = make_super_caller("LSub;", "LB;");
  sub_cls->get_vmethods().at(0)->rstate.set_no_optimizations();
  std::vector<DexClass*> classes{
      intf_cls, make_choose_helper(), make_choosing_impl("LA;"),
      b_cls,    caller_cls,           sub_cls};
  DexClass* c_cls = nullptr;
  if (extra_implementation) {
    c_cls = make_choosing_impl("LC;");
    auto* other_caller = make_constant_caller("LOtherCaller;", 1);
    if (keep_shared_calls) {
      other_caller->get_dmethods().at(0)->rstate.set_no_optimizations();
    }
    auto* sub_c = make_super_caller("LSubC;", "LC;");
    sub_c->get_vmethods().at(0)->rstate.set_no_optimizations();
    classes.insert(classes.end(), {c_cls, other_caller, sub_c});
  }

  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(classes);
  stores.push_back(std::move(store));
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  always_assert(DexMethod::get_method("LHelper;.choose:(I)I") != nullptr);
  auto metrics = run_method_inline_pass(stores, /* normal_primary_dex */ false);

  EXPECT_TRUE(keeps_choose_result(b_cls->get_vmethods().at(0), 20));
  if (c_cls != nullptr) {
    EXPECT_TRUE(keeps_choose_result(c_cls->get_vmethods().at(0), 20));
  }
  if (!keep_shared_calls) {
    auto* code = caller_cls->get_dmethods().at(0)->get_code();
    code->build_cfg();
    for (auto& mie : InstructionIterable(code->cfg())) {
      EXPECT_NE(mie.insn->opcode(), OPCODE_INVOKE_INTERFACE);
    }
    EXPECT_GT(metrics.at("calls_inlined"), 0);
  }
}

} // namespace

namespace {

// `LMissing;` has no definition and may declare `get(I)I`, which `LD;`
// inherits as its implementation of `LI;.get:(I)I`. So the call in `LCaller;`
// may run a method other than the implementations of the program, and must
// not be inlined.
void check_hidden_implementation_not_inlined(bool identical_implementations) {
  std::vector<DexClass*> classes{
      assembler::class_from_string(
          R"((interface (public) "LI;" (method "LI;.get:(I)I")))"),
      make_choose_helper(),
      make_choosing_impl("LA;"),
      assembler::class_from_string(
          R"((class (public) "LD;" extends "LMissing;" implements "LI;"))"),
  };
  if (identical_implementations) {
    classes.push_back(make_choosing_impl("LB;"));
  }
  auto* caller_cls = make_constant_caller("LCaller;", 1);
  classes.push_back(caller_cls);

  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(classes);
  stores.push_back(std::move(store));
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  run_method_inline_pass(stores, /* normal_primary_dex */ false);

  auto* code = caller_cls->get_dmethods().at(0)->get_code();
  code->build_cfg();
  size_t invokes = 0;
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_INTERFACE) {
      invokes++;
    }
  }
  EXPECT_EQ(invokes, 1);
}

} // namespace

TEST_F(MethodInlineTest, hidden_implementation_keeps_monomorphic_call) {
  check_hidden_implementation_not_inlined(
      /* identical_implementations */ false);
}

TEST_F(MethodInlineTest, hidden_implementation_keeps_identical_impl_call) {
  check_hidden_implementation_not_inlined(
      /* identical_implementations */ true);
}

TEST_F(MethodInlineTest, identical_implementation_keeps_shared_call_sites) {
  check_identical_implementation_callers(/* keep_shared_calls */ true,
                                         /* extra_implementation */ false);
}

TEST_F(MethodInlineTest, identical_implementation_keeps_all_cluster_members) {
  check_identical_implementation_callers(/* keep_shared_calls */ true,
                                         /* extra_implementation */ true);
}

TEST_F(MethodInlineTest, identical_implementation_still_inlines_shared_calls) {
  check_identical_implementation_callers(/* keep_shared_calls */ false,
                                         /* extra_implementation */ false);
}

// A block that calls a method handle may do anything, so it is not inlined
// partially.
TEST_F(MethodInlineTest, partial_inlining_rejects_invoke_polymorphic) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFoo;.p:(Ljava/lang/invoke/MethodHandle;I)V"
     (
      (load-param-object v0)
      (load-param v1)
      (.src_block "LFoo;.p:(Ljava/lang/invoke/MethodHandle;I)V" 1 (1.0 1.0))
      (if-eqz v1 :cold)
      (.src_block "LFoo;.p:(Ljava/lang/invoke/MethodHandle;I)V" 2 (1.0 1.0))
      (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
      (return-void)
     (:cold)
      (.src_block "LFoo;.p:(Ljava/lang/invoke/MethodHandle;I)V" 3 (0 0))
      (return-void)
     )
    )
  )");
  method->get_code()->build_cfg();
  EXPECT_FALSE(inliner::get_partially_inlined_code(
                   method, method->get_code()->cfg(), 100)
                   .is_valid());
}

namespace {

struct CrossStoreCallee {
  // The body of the static method `LCallee;.callee:()V`.
  std::string code;
  // Runs before the CFGs are built.
  std::function<void(DexMethod*)> edit = nullptr;
  // Whether `LBoot;`, the bootstrap class of the call sites that
  // `redex::make_invoke_custom` makes, is in the callee's store rather than
  // in the root store.
  bool bootstrap_in_callee_store{false};
  // Marks the callee force-inline and gives the inliner a minimum SDK, which
  // enables its later reference check for other callees.
  bool force_inline_with_min_sdk_api{false};
};

// Returns whether `callee` is inlined into a caller of the root store.
// `LCallee;` and `LOther;` are in a second store, which the root store cannot
// reference.
bool inlines_across_stores(const ConfigFiles& conf,
                           const CrossStoreCallee& callee_spec) {
  auto* caller_cls = create_a_class("LCaller;");
  auto* callee_cls = create_a_class("LCallee;");
  auto* other_cls = create_a_class("LOther;");
  auto* boot_cls = create_a_class("LBoot;");
  other_cls->add_method(
      DexMethod::make_method("LOther;.m:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                          assembler::ircode_from_string("((return-void))"),
                          /* is_virtual */ false));
  auto* callee =
      DexMethod::make_method("LCallee;.callee:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                          assembler::ircode_from_string(callee_spec.code),
                          /* is_virtual */ false);
  callee_cls->add_method(callee);
  caller_cls->add_method(DexMethod::make_method("LCaller;.caller:()V")
                             ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                             assembler::ircode_from_string(R"((
                            (invoke-static () "LCallee;.callee:()V")
                            (return-void)
                          ))"),
                                             /* is_virtual */ false));
  if (callee_spec.edit) {
    callee_spec.edit(callee);
  }
  if (callee_spec.force_inline_with_min_sdk_api) {
    callee->rstate.set_force_inline();
  }

  DexStoresVector stores;
  DexStore root_store("classes");
  root_store.add_classes({caller_cls});
  DexStore callee_store("callee");
  callee_store.add_classes({callee_cls, other_cls});
  (callee_spec.bootstrap_in_callee_store ? callee_store : root_store)
      .add_classes({boot_cls});
  stores.push_back(std::move(root_store));
  stores.push_back(std::move(callee_store));
  auto scope = build_class_scope(stores);
  walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  UnorderedSet<DexMethod*> candidates{callee};
  ConcurrentMethodResolver concurrent_method_resolver;
  api::AndroidSDK min_sdk_api(std::nullopt);
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, /* min_sdk */ 0,
      InterDex, /* true_virtual_callers */ {}, /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, /* configured_pure_methods */ {},
      callee_spec.force_inline_with_min_sdk_api ? &min_sdk_api : nullptr);
  inliner.inline_methods();
  return inliner.get_inlined().count(callee) != 0;
}

} // namespace

TEST_F(MethodInlineTest, cross_store_const_class_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(conf, {.code = R"((
    (const-class "LOther;")
    (move-result-pseudo-object v0)
    (return-void)
  ))"}));
}

TEST_F(MethodInlineTest, cross_store_const_method_type_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(conf, {.code = R"((
    (const-method-type "(LOther;)V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"}));
}

TEST_F(MethodInlineTest, cross_store_const_method_handle_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(conf, {.code = R"((
    (const-method-handle invoke-static "LOther;.m:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"}));
}

TEST_F(MethodInlineTest, cross_store_invoke_polymorphic_proto_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(conf, {.code = R"((
    (const v0 0)
    (invoke-polymorphic (v0 v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LOther;)V")
    (return-void)
  ))"}));
}

TEST_F(MethodInlineTest, cross_store_invoke_custom_method_type_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(conf, {.code = R"((
    (const v0 0)
    (invoke-static (v0) "LCallee;.placeholder:(LOther;)V")
    (return-void)
  ))",
                                            .edit = [](DexMethod* callee) {
                                              redex::make_invoke_custom(
                                                  callee->get_code(), "run",
                                                  "(LOther;)V");
                                            }}));
}

TEST_F(MethodInlineTest,
       cross_store_invoke_custom_bootstrap_method_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(
      conf, {.code = R"((
    (invoke-static () "LCallee;.placeholder:()V")
    (return-void)
  ))",
             .edit =
                 [](DexMethod* callee) {
                   redex::make_invoke_custom(callee->get_code(), "run", "()V");
                 },
             .bootstrap_in_callee_store = true}));
}

TEST_F(MethodInlineTest,
       cross_store_invoke_custom_bootstrap_argument_is_not_inlined) {
  EXPECT_FALSE(inlines_across_stores(
      conf, {.code = R"((
    (invoke-static () "LCallee;.placeholder:()V")
    (return-void)
  ))",
             .edit = [](DexMethod* callee) {
               std::vector<std::unique_ptr<DexEncodedValue>> args;
               args.push_back(std::make_unique<DexEncodedValueMethodHandle>(
                   redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_STATIC,
                                             "LOther;.m:()V")));
               redex::make_invoke_custom(callee->get_code(), "run", "()V",
                                         std::move(args));
             }}));
}

// A force-inline callee skips the inliner's later reference check, so the
// cross-store check alone must refuse it.
TEST_F(MethodInlineTest, cross_store_force_inline_method_type_is_not_inlined) {
  EXPECT_FALSE(
      inlines_across_stores(conf, {.code = R"((
    (const-method-type "(LOther;)V")
    (move-result-pseudo-object v0)
    (return-void)
  ))",
                                   .force_inline_with_min_sdk_api = true}));
}

namespace {

// Returns whether the static method `LFoo;.callee:()V`, whose body is `code`,
// is inlined into `LBar;.caller:()V`. `edit` runs on the callee before the
// CFGs are built. `LFoo;` extends `LBase;`; `LBase;` has the public virtual
// method `run`, and `LFoo;` has the public virtual method `own` and the private
// instance method `helper`.
bool inlines_into_other_class(
    const ConfigFiles& conf,
    const std::string& code,
    const std::function<void(DexMethod*)>& edit = {}) {
  auto make_method = [](const char* name, DexAccessFlags access,
                        bool is_virtual) {
    return DexMethod::make_method(name)->make_concrete(
        access, assembler::ircode_from_string(R"((
          (load-param-object v0)
          (return-void)
        ))"),
        is_virtual);
  };
  auto* base_cls = create_a_class("LBase;");
  base_cls->add_method(make_method("LBase;.run:()V", ACC_PUBLIC, true));
  ClassCreator foo_creator(DexType::make_type("LFoo;"));
  foo_creator.set_super(base_cls->get_type());
  foo_creator.add_method(make_method("LFoo;.own:()V", ACC_PUBLIC, true));
  foo_creator.add_method(make_method("LFoo;.helper:()V", ACC_PRIVATE, false));
  auto* callee = DexMethod::make_method("LFoo;.callee:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                     assembler::ircode_from_string(code),
                                     /* is_virtual */ false);
  foo_creator.add_method(callee);
  auto* foo_cls = foo_creator.create();
  auto* bar_cls = create_a_class("LBar;");
  bar_cls->add_method(DexMethod::make_method("LBar;.caller:()V")
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                          assembler::ircode_from_string(R"((
                            (invoke-static () "LFoo;.callee:()V")
                            (return-void)
                          ))"),
                                          /* is_virtual */ false));
  auto* boot_cls = create_a_class("LBoot;");
  if (edit) {
    edit(callee);
  }

  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes({base_cls, foo_cls, bar_cls, boot_cls});
  stores.push_back(std::move(store));
  auto scope = build_class_scope(stores);
  walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);

  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  UnorderedSet<DexMethod*> candidates{callee};
  ConcurrentMethodResolver concurrent_method_resolver;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, /* min_sdk */ 0,
      InterDex, /* true_virtual_callers */ {}, /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, /* configured_pure_methods */ {});
  inliner.inline_methods();
  return inliner.get_inlined().count(callee) != 0;
}

} // namespace

// What an invoke-direct handle of a method that is not private runs depends on
// the class that holds it (see `resolve_method_handle`).
TEST_F(MethodInlineTest, nonvirtual_method_handle_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf, R"((
    (const-method-handle invoke-direct "LBase;.run:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
}

// An invoke-direct handle of a method that the holding class declares and
// that is not private calls that method itself; held by another class it would
// run that class's implementation.
TEST_F(MethodInlineTest,
       method_handle_of_own_non_private_method_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf, R"((
    (const-method-handle invoke-direct "LFoo;.own:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
}

// The same holds for a handle among the bootstrap arguments of a call site.
TEST_F(MethodInlineTest, nonvirtual_method_handle_of_call_site_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(
      conf,
      R"((
    (invoke-static () "LFoo;.placeholder:()V")
    (return-void)
  ))",
      [](DexMethod* callee) {
        std::vector<std::unique_ptr<DexEncodedValue>> args;
        args.push_back(std::make_unique<DexEncodedValueMethodHandle>(
            redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_DIRECT,
                                      "LBase;.run:()V")));
        redex::make_invoke_custom(callee->get_code(), "run", "()V",
                                  std::move(args));
      }));
}

// As for an invoke-virtual, the access of a method that does not resolve is
// unknown.
TEST_F(MethodInlineTest, method_handle_of_unknown_virtual_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf, R"((
    (const-method-handle invoke-instance "LUnknown;.m:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
}

// As for an sget, the access of a field that does not resolve is unknown.
TEST_F(MethodInlineTest, method_handle_of_unknown_field_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf, R"((
    (const-method-handle static-get "LUnknown;.f:I")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
}

// A handle that code may hold in any class does not keep its code in place.
TEST_F(MethodInlineTest, method_handle_of_public_virtual_is_inlined) {
  EXPECT_TRUE(inlines_into_other_class(conf, R"((
    (const-method-handle invoke-instance "LBase;.run:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
}

// Inlining into `LBar;` would make the private instance method `helper`
// public and static, which an invoke-direct handle cannot call, so the callee
// stays in its class.
TEST_F(MethodInlineTest, method_handle_of_private_method_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf, R"((
    (const-method-handle invoke-direct "LFoo;.helper:()V")
    (move-result-pseudo-object v0)
    (return-void)
  ))"));
  EXPECT_TRUE(is_private(DexMethod::get_method("LFoo;.helper:()V")->as_def()));
}

// Inlining `LFoo;.callee` into `LBar;` would make the private method
// `helper`, which it calls, public and static, so a method handle of `helper`
// elsewhere, here in a static field value, would no longer fit it. The callee
// stays in its class.
TEST_F(MethodInlineTest,
       private_method_that_a_static_value_handle_names_is_not_made_static) {
  EXPECT_FALSE(inlines_into_other_class(
      conf,
      R"((
    (new-instance "LFoo;")
    (move-result-pseudo-object v0)
    (invoke-direct (v0) "LFoo;.helper:()V")
    (return-void)
  ))",
      [&](DexMethod* callee) {
        auto* field =
            DexField::make_field("LFoo;.HANDLE:Ljava/lang/invoke/MethodHandle;")
                ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                                std::make_unique<DexEncodedValueMethodHandle>(
                                    redex::make_method_handle(
                                        METHOD_HANDLE_TYPE_INVOKE_DIRECT,
                                        "LFoo;.helper:()V")));
        type_class(callee->get_class())->add_field(field);
      }));
  EXPECT_TRUE(is_private(DexMethod::get_method("LFoo;.helper:()V")->as_def()));
}

// The same holds for a handle of any kind in other code.
TEST_F(MethodInlineTest,
       private_method_that_a_handle_in_other_code_names_is_not_made_static) {
  EXPECT_FALSE(inlines_into_other_class(
      conf,
      R"((
    (new-instance "LFoo;")
    (move-result-pseudo-object v0)
    (invoke-direct (v0) "LFoo;.helper:()V")
    (return-void)
  ))",
      [&](DexMethod* callee) {
        type_class(callee->get_class())
            ->add_method(DexMethod::make_method("LFoo;.other:()V")
                             ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                             assembler::ircode_from_string(R"((
                (const-method-handle invoke-instance "LFoo;.helper:()V")
                (move-result-pseudo-object v0)
                (return-void)
              ))"),
                                             /* is_virtual */ false));
      }));
  EXPECT_TRUE(is_private(DexMethod::get_method("LFoo;.helper:()V")->as_def()));
}

// Without method handles, inlining makes `helper` public and static.
TEST_F(MethodInlineTest, private_method_without_handles_is_made_static) {
  EXPECT_TRUE(inlines_into_other_class(conf, R"((
    (new-instance "LFoo;")
    (move-result-pseudo-object v0)
    (invoke-direct (v0) "LFoo;.helper:()V")
    (return-void)
  ))"));
  auto* helper = DexMethod::get_method("LFoo;.helper:(LFoo;)V");
  ASSERT_NE(helper, nullptr);
  EXPECT_TRUE(is_static(helper->as_def()));
}

// `-keep,allowobfuscation` lets `helper` be renamed but keeps it, so
// reflection may still find it by its parameter types and call it on an
// instance of `LFoo;`. Making it static would add the receiver to its
// parameters, so the callee, which calls it, stays in its class.
TEST_F(MethodInlineTest, kept_obfuscatable_private_method_is_not_made_static) {
  EXPECT_FALSE(inlines_into_other_class(
      conf,
      R"((
    (sget-object "LFoo;.INSTANCE:LFoo;")
    (move-result-pseudo-object v0)
    (invoke-direct (v0) "LFoo;.helper:()V")
    (return-void)
  ))",
      [](DexMethod* callee) {
        auto* foo_cls = type_class(callee->get_class());
        foo_cls->add_field(DexField::make_field("LFoo;.INSTANCE:LFoo;")
                               ->make_concrete(ACC_PUBLIC | ACC_STATIC));
        apply_keep_rules(
            Scope{foo_cls},
            "-keep,allowobfuscation class Foo { private void helper(); }");
        auto* helper = DexMethod::get_method("LFoo;.helper:()V")->as_def();
        ASSERT_TRUE(root(helper));
        ASSERT_TRUE(can_rename(helper));
      }));
  auto* helper = DexMethod::get_method("LFoo;.helper:()V");
  ASSERT_NE(helper, nullptr);
  EXPECT_TRUE(is_private(helper->as_def()));
  EXPECT_FALSE(is_static(helper->as_def()));
}

TEST_F(MethodInlineTest,
       call_site_method_handle_of_private_method_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(
      conf,
      R"((
    (invoke-static () "LFoo;.placeholder:()V")
    (return-void)
  ))",
      [](DexMethod* callee) {
        std::vector<std::unique_ptr<DexEncodedValue>> args;
        args.push_back(std::make_unique<DexEncodedValueMethodHandle>(
            redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_DIRECT,
                                      "LFoo;.helper:()V")));
        redex::make_invoke_custom(callee->get_code(), "run", "()V",
                                  std::move(args));
      }));
  EXPECT_TRUE(is_private(DexMethod::get_method("LFoo;.helper:()V")->as_def()));
}

// The bootstrap method of an invoke-custom receives a lookup in the class of
// the code that holds it, so the callee stays in its class.
TEST_F(MethodInlineTest, invoke_custom_is_not_inlined) {
  EXPECT_FALSE(inlines_into_other_class(conf,
                                        R"((
    (invoke-static () "LFoo;.placeholder:()V")
    (return-void)
  ))",
                                        [](DexMethod* callee) {
                                          redex::make_invoke_custom(
                                              callee->get_code(), "run", "()V");
                                        }));
}

// An inlined method that a method handle (tool-generated here) still calls
// must not be deleted: the handle would no longer link.
TEST_F(MethodInlineTest, delete_methods_keeps_method_handle_target) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* helper = DexMethod::make_method("LFoo;.helper:(I)V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                     assembler::ircode_from_string(R"((
                                       (load-param v0)
                                       (return-void)
                                     ))"),
                                     /* is_virtual */ false);
  foo_cls->add_method(helper);
  auto* bar_cls = create_a_class("LBar;");
  bar_cls->add_method(DexMethod::make_method("LBar;.run:()V")
                          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                          assembler::ircode_from_string(R"((
                            (const-method-handle invoke-static "LFoo;.helper:(I)V")
                            (move-result-pseudo-object v0)
                            (const v1 7)
                            (invoke-polymorphic (v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(I)V")
                            (return-void)
                          ))"),
                                          /* is_virtual */ false));
  Scope scope{foo_cls, bar_cls};
  walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });

  UnorderedSet<DexMethod*> removable{helper};
  ConcurrentMethodResolver concurrent_method_resolver;
  auto deleted =
      delete_methods(scope, removable, std::ref(concurrent_method_resolver));
  EXPECT_TRUE(deleted.empty());
  EXPECT_EQ(foo_cls->get_dmethods().size(), 1);
}

// The same for a method handle that no code holds: the value of a static field.
TEST_F(MethodInlineTest, delete_methods_keeps_encoded_method_handle_target) {
  auto* foo_cls = create_a_class("LFoo;");
  auto* helper = DexMethod::make_method("LFoo;.helper:(I)V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                     assembler::ircode_from_string(R"((
                                       (load-param v0)
                                       (return-void)
                                     ))"),
                                     /* is_virtual */ false);
  foo_cls->add_method(helper);
  auto* bar_cls = create_a_class("LBar;");
  bar_cls->add_field(
      DexField::make_field("LBar;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_STATIC,
                                            "LFoo;.helper:(I)V"))));
  Scope scope{foo_cls, bar_cls};
  walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });

  UnorderedSet<DexMethod*> removable{helper};
  ConcurrentMethodResolver concurrent_method_resolver;
  auto deleted =
      delete_methods(scope, removable, std::ref(concurrent_method_resolver));
  EXPECT_TRUE(deleted.empty());
  EXPECT_EQ(foo_cls->get_dmethods().size(), 1);
}

// class Base extends Missing {}  // Missing is not in the input
// class Sub extends Base { void m() {} }
// A method handle of `Base.m` in a static field value resolves to no method,
// so calling it may run `Sub.m`, which is not deleted.
TEST_F(MethodInlineTest,
       delete_methods_keeps_target_of_unresolved_method_handle) {
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LMissing;"));
  auto* base_cls = base_creator.create();
  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base_cls->get_type());
  auto* m = DexMethod::make_method("LSub;.m:()V")
                ->make_concrete(ACC_PUBLIC,
                                assembler::ircode_from_string(R"((
                                  (load-param-object v0)
                                  (return-void)
                                ))"),
                                /* is_virtual */ true);
  sub_creator.add_method(m);
  auto* sub_cls = sub_creator.create();
  auto* bar_cls = create_a_class("LBar;");
  bar_cls->add_field(
      DexField::make_field("LBar;.HANDLE:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_INVOKE_INSTANCE,
                                            "LBase;.m:()V"))));
  Scope scope{base_cls, sub_cls, bar_cls};
  walk::code(scope, [](auto*, IRCode& code) { code.build_cfg(); });

  UnorderedSet<DexMethod*> removable{m};
  ConcurrentMethodResolver concurrent_method_resolver;
  auto deleted =
      delete_methods(scope, removable, std::ref(concurrent_method_resolver));
  EXPECT_TRUE(deleted.empty());
  EXPECT_EQ(sub_cls->get_vmethods().size(), 1);
}

// Builds `LFoo;.callee:(I)I`, a switch on its argument whose every case costs
// more than the invoke it would replace, called by three wrappers. Each wrapper
// passes on the constant its two callers give it, so the constant is known at
// the call site but not in the wrapper's code; the wrappers are too big to be
// inlined into their callers. Runs the inliner over callee and wrappers and
// returns the wrappers, or nothing when the callee was not inlined everywhere.
static std::optional<std::vector<DexMethod*>> inline_switch_through_wrappers(
    ConfigFiles& conf, size_t max_reduced_size = MAX_REDUCED_SIZE) {
  auto effects = [](int n) {
    std::string s;
    for (int i = 0; i < n; i++) {
      s += R"((invoke-static () "LBar;.effect:()V"))";
    }
    return s;
  };
  std::string cases;
  for (int c = 0; c < 5; c++) {
    cases += "(:c" + std::to_string(c) + " " + std::to_string(c) + ")" +
             effects(4) + "(const v1 " + std::to_string(10 + c) +
             ") (return v1)";
  }
  std::string methods = R"((method (public static) "LFoo;.callee:(I)I"
      ((load-param v0) (switch v0 (:c0 :c1 :c2 :c3 :c4)) (const v1 0)
       (return v1) )" + cases +
                        "))";
  for (int i = 0; i < 3; i++) {
    auto n = std::to_string(i);
    methods += R"((method (public static) "LFoo;.wrapper)" + n +
               R"(:(I)I" ((load-param v0) )" + effects(12) +
               R"( (invoke-static (v0) "LFoo;.callee:(I)I") (move-result v0)
                   (return v0))))";
    for (int k = 0; k < 2; k++) {
      methods += R"((method (public static) "LFoo;.caller)" + n + "_" +
                 std::to_string(k) + R"(:()I" ((const v0 )" + n +
                 R"() (invoke-static (v0) "LFoo;.wrapper)" + n +
                 R"(:(I)I") (move-result v0) (return v0))))";
    }
  }
  auto* foo_cls = assembler::class_from_string(R"((class (public) "LFoo;" )" +
                                               methods + ")");
  auto* callee = DexMethod::get_method("LFoo;.callee:(I)I")->as_def();
  std::vector<DexMethod*> wrappers;
  wrappers.reserve(3);
  for (int i = 0; i < 3; i++) {
    wrappers.push_back(
        DexMethod::get_method("LFoo;.wrapper" + std::to_string(i) + ":(I)I")
            ->as_def());
  }

  DexStoresVector stores;
  {
    DexStore store("root");
    store.add_classes({});
    store.add_classes({foo_cls});
    stores.push_back(std::move(store));
  }
  UnorderedSet<DexMethod*> candidates{callee};
  insert_unordered_iterable(candidates, wrappers);
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.multiple_callers = true;
  inliner_config.use_call_site_summaries = true;
  inliner_config.shrinker.run_local_dce = true;
  inliner_config.shrinker.run_const_prop = true;
  inliner_config.shrinker.compute_pure_methods = false;
  inliner_config.max_reduced_size = max_reduced_size;
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  ConcurrentMethodResolver concurrent_method_resolver;
  MultiMethodInliner inliner(
      scope, init_classes_with_side_effects, stores, conf, candidates,
      std::ref(concurrent_method_resolver), inliner_config, /* min_sdk */ 0,
      InterDex, /* true_virtual_callers */ {}, /* inline_for_speed */ nullptr,
      /* analyze_and_prune_inits */ false, {});
  inliner.inline_methods();
  if (inliner.get_inlined().count(callee) == 0u) {
    return std::nullopt;
  }
  for (auto* wrapper : wrappers) {
    wrapper->get_code()->clear_cfg();
    remove_position(wrapper->get_code());
  }
  return wrappers;
}

// Expects each wrapper to hold only its own case of the switch, folded.
static void expect_folded_switch(const std::vector<DexMethod*>& wrappers) {
  std::string effects;
  for (int j = 0; j < 16; j++) {
    effects += R"((invoke-static () "LBar;.effect:()V"))";
  }
  for (size_t i = 0; i < wrappers.size(); i++) {
    auto expected = assembler::ircode_from_string(
        "((load-param v0) " + effects + " (const v0 " + std::to_string(10 + i) +
        ") (return v0))");
    SCOPED_TRACE(i);
    EXPECT_CODE_EQ(expected.get(), wrappers[i]->get_code());
  }
}

// Inlining a method everywhere is decided by estimating each call site's cost
// from the callee as reduced by the site's constant arguments. Each call site
// here only pays off through deleting the callee, so the per-site check rejects
// it; the reduced callee, not the whole switch, must still be what gets
// inlined.
TEST_F(MethodInlineTest, inline_everywhere_inlines_reduced_callee) {
  auto wrappers = inline_switch_through_wrappers(conf);
  ASSERT_TRUE(wrappers);
  expect_folded_switch(*wrappers);
}

// The same, with each call site's reduced callee released as soon as its cost
// is measured: it is rebuilt for inlining, so inlining still matches the cost.
TEST_F(MethodInlineTest, inline_everywhere_rebuilds_released_reduced_callee) {
  auto wrappers =
      inline_switch_through_wrappers(conf, /* max_reduced_size */ 1);
  ASSERT_TRUE(wrappers);
  expect_folded_switch(*wrappers);
}

// `LOuter;.make:(I)Ljava/lang/Object;` instantiates the anonymous class
// `LOuter$1;`, whose constructor assigns a final field after the super
// constructor call, so it can only be inlined the relaxed way.
std::pair<DexClass*, DexClass*> make_anonymous_class_instantiation(
    DexStoresVector& stores) {
  auto* outer_cls = assembler::class_from_string(R"(
    (class (public) "LOuter;"
      (method (public static) "LOuter;.make:(I)Ljava/lang/Object;"
        (
          (load-param v0)
          (new-instance "LOuter$1;")
          (move-result-pseudo-object v1)
          (invoke-direct (v1 v0) "LOuter$1;.<init>:(I)V")
          (return-object v1)
        )
      )
    )
  )");
  auto* anonymous_cls = assembler::class_from_string(R"(
    (class (public final) "LOuter$1;"
      (field (public final) "LOuter$1;.f:I")
      (method (public constructor) "LOuter$1;.<init>:(I)V"
        (
          (load-param-object v0)
          (load-param v1)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (iput v1 v0 "LOuter$1;.f:I")
          (return-void)
        )
      )
    )
  )");
  anonymous_cls->set_deobfuscated_name("LOuter$1;");
  always_assert(klass::maybe_anonymous_class(anonymous_cls));
  DexStore store("root");
  store.add_classes({outer_cls, anonymous_cls});
  stores.push_back(std::move(store));
  return {outer_cls, anonymous_cls};
}

// With relaxed_init_inline_maybe_anonymous, the anonymous class's constructor
// is relaxed-inlined like any other class's, with the field unfinalized.
// Exercises L15, L16.
TEST_F(MethodInlineTest, inline_init_relaxed_anonymous_class) {
  DexStoresVector stores;
  auto [outer_cls, anonymous_cls] = make_anonymous_class_instantiation(stores);

  auto metrics =
      run_relaxed_init_method_inline_pass(stores, /* maybe_anonymous */ true);

  EXPECT_EQ(metrics.at("unfinalized_fields"), 1);
  EXPECT_TRUE(anonymous_cls->get_ctors().empty());
  EXPECT_FALSE(is_final(anonymous_cls->get_ifields().front()));
  auto* make = outer_cls->get_dmethods().front();
  make->get_code()->build_cfg();
  bool inits_with_object_ctor = false;
  for (const auto& mie : cfg::InstructionIterable(make->get_code()->cfg())) {
    if (opcode::is_invoke_direct(mie.insn->opcode())) {
      EXPECT_EQ(show(mie.insn->get_method()), "Ljava/lang/Object;.<init>:()V");
      inits_with_object_ctor = true;
    }
  }
  EXPECT_TRUE(inits_with_object_ctor);
}

// By default, the anonymous class keeps its constructor and its final field.
TEST_F(MethodInlineTest, no_inline_init_relaxed_anonymous_class_by_default) {
  DexStoresVector stores;
  auto [outer_cls, anonymous_cls] = make_anonymous_class_instantiation(stores);

  auto metrics =
      run_relaxed_init_method_inline_pass(stores, /* maybe_anonymous */ false);

  EXPECT_EQ(metrics.at("unfinalized_fields"), 0);
  EXPECT_EQ(anonymous_cls->get_ctors().size(), 1);
  EXPECT_TRUE(is_final(anonymous_cls->get_ifields().front()));
}

namespace {

enum class SoleImplementationInlining { Direct, Registered, Explicit, Pass };

bool run_cross_store_inliner(DexStoresVector& stores,
                             const ConfigFiles& conf,
                             DexMethod* caller,
                             DexMethod* callee,
                             SoleImplementationInlining mode,
                             size_t* cross_store) {
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  UnorderedMap<IRInstruction*, DexMethod*> invokes;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (opcode::is_an_invoke(mie.insn->opcode())) {
      invokes.emplace(mie.insn, callee);
    }
  }
  always_assert(!invokes.empty());
  auto* original_ref = unordered_any(invokes)->first->get_method();
  always_assert(unordered_all_of(invokes, [original_ref](const auto& p) {
    return p.first->get_method() == original_ref;
  }));
  bool inlined;
  if (mode == SoleImplementationInlining::Pass) {
    Json::Value config;
    config["inliner"]["virtual"] = true;
    config["inliner"]["true_virtual_inline"] = true;
    config["inliner"]["run_const_prop"] = false;
    config["InterDexPass"]["normal_primary_dex"] = conf.normal_primary_dex();
    ConfigFiles pass_conf(config);
    pass_conf.parse_global_config();
    MethodInlinePass pass;
    PassManager manager({&pass}, pass_conf);
    manager.run_passes(stores, pass_conf);
    caller->get_code()->build_cfg();
    const auto& metrics = manager.get_pass_info().at(0).metrics;
    *cross_store = metrics.at("cross_store");
    inlined = metrics.at("calls_inlined") != 0;
  } else {
    inliner::InlinerConfig inliner_config;
    inliner_config.populate(scope);
    inliner_config.virtual_inline = true;
    inliner_config.true_virtual_inline = true;
    // Enable consideration of callees with multiple call sites.
    inliner_config.multiple_callers = true;
    inliner_config.use_call_site_summaries = false;
    inliner_config.shrinker.run_const_prop = false;
    inliner_config.shrinker.compute_pure_methods = false;
    CalleeCallerInsns true_virtual_callers;
    if (mode == SoleImplementationInlining::Registered) {
      for (const auto& p : UnorderedIterable(invokes)) {
        true_virtual_callers[callee].caller_insns[caller].insert(p.first);
      }
    }
    UnorderedSet<DexMethod*> candidates{callee};
    ConcurrentMethodResolver concurrent_method_resolver;
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, /* create_init_class_insns */ false);
    auto override_graph = method_override_graph::build_graph(scope);
    MultiMethodInliner inliner(
        scope, init_classes_with_side_effects, stores, conf, candidates,
        std::ref(concurrent_method_resolver), inliner_config, /* min_sdk */ 0,
        MultiMethodInlinerMode::InterDex, true_virtual_callers,
        /* inline_for_speed */ nullptr, /* analyze_and_prune_inits */ false,
        /* configured_pure_methods */ {}, /* min_sdk_api */ nullptr,
        /* cross_dex_penalty */ false,
        /* configured_finalish_field_names */ {}, /* local_only */ false,
        HotColdInliningBehavior::None, /* baseline_profile */ {},
        DEFAULT_COST_CONFIG, /* unfinalized_init_methods */ nullptr,
        /* methods_with_write_barrier */ nullptr, override_graph.get());
    if (mode == SoleImplementationInlining::Explicit) {
      inliner.inline_callees(caller, invokes);
    } else {
      inliner.inline_methods();
    }
    *cross_store = inliner.get_info().cross_store;
    inlined = inliner.get_inlined().count(callee) != 0;
  }
  bool caller_still_invokes = false;
  for (auto& mie : InstructionIterable(caller->get_code()->cfg())) {
    if (opcode::is_an_invoke(mie.insn->opcode()) &&
        mie.insn->get_method() == original_ref) {
      caller_still_invokes = true;
    }
  }
  always_assert(inlined != caller_still_invokes);
  return inlined;
}

bool inline_sole_implementation_across_dexes(
    const ConfigFiles& conf,
    bool impl_in_module,
    size_t* cross_store,
    SoleImplementationInlining mode = SoleImplementationInlining::Registered,
    bool root_secondary_implementation = false,
    bool two_calls = false) {
  auto* intf_cls = assembler::class_from_string(R"(
    (interface (public) "LI;"
      (method "LI;.get:()I")
    )
  )");

  auto* impl_cls = assembler::class_from_string(R"(
    (class (public) "LImpl;" implements "LI;"
      (method (public) "LImpl;.get:()I"
        (
          (load-param-object v0)
          (const v1 42)
          (return v1)
        )
      )
    )
  )");
  auto* impl_get = impl_cls->get_vmethods().at(0);

  auto* use_cls = assembler::class_from_string(std::string(R"(
    (class (public) "LUse;"
      (method (public static) "LUse;.use:(LI;)I"
        (
          (load-param-object v0)
          (invoke-interface (v0) "LI;.get:()I")
          (move-result v1)
  )") +
                                               (two_calls ? R"(
          (invoke-interface (v0) "LI;.get:()I")
          (move-result v2)
          (add-int v1 v1 v2)
  )"
                                                          : "") +
                                               R"(
          (return v1)
        )
      )
    )
  )");
  auto* caller = use_cls->get_dmethods().at(0);

  DexStoresVector stores;
  {
    DexStore store("classes");
    if (root_secondary_implementation) {
      store.add_classes({intf_cls, use_cls});
      store.add_classes({impl_cls});
    } else {
      store.add_classes({});
      store.add_classes(impl_in_module
                            ? std::vector<DexClass*>{intf_cls, use_cls}
                            : std::vector<DexClass*>{intf_cls, impl_cls});
    }
    stores.push_back(std::move(store));
  }
  if (!root_secondary_implementation) {
    DexStore store("module", {"classes"});
    store.add_classes({impl_in_module ? impl_cls : use_cls});
    stores.push_back(std::move(store));
  }

  return run_cross_store_inliner(stores, conf, caller, impl_get, mode,
                                 cross_store);
}

} // namespace

// The module depends on the root store, so a module caller may reference the
// root-store implementation's class, and the implementation may be inlined.
TEST_F(MethodInlineTest, root_implementation_inlined_into_module_caller) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_sole_implementation_across_dexes(
      conf, /* impl_in_module */ false, &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest, explicit_root_implementation_inlined_into_module) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_sole_implementation_across_dexes(
      conf, /* impl_in_module */ false, &cross_store,
      SoleImplementationInlining::Explicit));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest, pass_inlines_root_implementation_into_module) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_sole_implementation_across_dexes(
      conf, /* impl_in_module */ false, &cross_store,
      SoleImplementationInlining::Pass));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest, both_module_calls_to_root_implementation_inlined) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_sole_implementation_across_dexes(
      conf, /* impl_in_module */ false, &cross_store,
      SoleImplementationInlining::Registered,
      /* root_secondary_implementation */ false, /* two_calls */ true));
  EXPECT_EQ(cross_store, 0u);
}

namespace {

// Builds `LCallee;` in a secondary dex of the root store, with a static
// `get:()I` and a constructor whose bodies reference only `java.lang` types,
// and `LCaller;` in the primary dex, whose static `call:()I` either calls
// `LCallee;.get` directly or constructs a `LCallee;`. Returns whether the
// called method was inlined into `LCaller;.call`.
bool inline_direct_call_from_primary_dex(bool normal_primary_dex,
                                         bool call_constructor,
                                         size_t* cross_store) {
  auto* callee_cls = assembler::class_from_string(R"(
    (class (public) "LCallee;"
      (method (public constructor) "LCallee;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (return-void)
        )
      )
      (method (public static) "LCallee;.get:()I"
        (
          (const v0 42)
          (return v0)
        )
      )
    )
  )");
  auto* callee = call_constructor ? callee_cls->get_dmethods().at(0)
                                  : callee_cls->get_dmethods().at(1);
  always_assert(method::is_init(callee) == call_constructor);

  auto* caller_cls = assembler::class_from_string(call_constructor ? R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.call:()I"
        (
          (new-instance "LCallee;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "LCallee;.<init>:()V")
          (const v1 0)
          (return v1)
        )
      )
    )
  )"
                                                                   : R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.call:()I"
        (
          (invoke-static () "LCallee;.get:()I")
          (move-result v0)
          (return v0)
        )
      )
    )
  )");
  auto* caller = caller_cls->get_dmethods().at(0);

  DexStoresVector stores;
  {
    DexStore store("classes");
    store.add_classes({caller_cls});
    store.add_classes({callee_cls});
    stores.push_back(std::move(store));
  }

  Json::Value conf_json;
  conf_json["InterDexPass"]["normal_primary_dex"] = normal_primary_dex;
  ConfigFiles conf(conf_json);

  return run_cross_store_inliner(stores, conf, caller, callee,
                                 SoleImplementationInlining::Direct,
                                 cross_store);
}

} // namespace

// The body of `get` references no class, so inlining it into the primary dex
// adds no reference, even when the primary dex is kept separate.
TEST_F(MethodInlineTest, secondary_dex_static_method_inlined_into_primary) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_direct_call_from_primary_dex(
      /* normal_primary_dex */ false, /* call_constructor */ false,
      &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

// Constructor inlining has an additional check: the verifier must be able to
// resolve the receiver class to check calls on the new object. Here the caller
// already names `LCallee;` in `new-instance`, but with `normal_primary_dex`
// off the store check still rejects inlining its constructor.
TEST_F(MethodInlineTest, secondary_dex_constructor_not_inlined_into_primary) {
  size_t cross_store = 0;
  EXPECT_FALSE(inline_direct_call_from_primary_dex(
      /* normal_primary_dex */ false, /* call_constructor */ true,
      &cross_store));
  EXPECT_EQ(cross_store, 1u);
}

// With a normal primary dex, the same constructor is inlined.
TEST_F(MethodInlineTest,
       secondary_dex_constructor_inlined_into_normal_primary) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_direct_call_from_primary_dex(
      /* normal_primary_dex */ true, /* call_constructor */ true,
      &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

namespace {

bool inline_inherited_method_into_primary(bool invoke_super,
                                          bool normal_primary_dex,
                                          SoleImplementationInlining mode,
                                          size_t* cross_store,
                                          bool two_calls = false) {
  auto* base = assembler::class_from_string(R"(
    (class (public) "LBase;"
      (method (public) "LBase;.get:()I"
        ((load-param-object v0) (const v1 42) (return v1)))
    )
  )");
  auto* named = assembler::class_from_string(R"(
    (class (public) "LNamed;" extends "LBase;")
  )");
  auto* other = assembler::class_from_string(R"(
    (class (public) "LOther;" extends "LBase;"
      (method (public) "LOther;.get:()I"
        ((load-param-object v0) (const v1 0) (return v1)))
    )
  )");
  always_assert(!invoke_super || !two_calls);
  auto* caller_cls = assembler::class_from_string(invoke_super ? R"(
    (class (public) "LCaller;" extends "LNamed;"
      (method (public) "LCaller;.call:()I"
        ((load-param-object v0)
         (invoke-super (v0) "LNamed;.get:()I")
         (move-result v1) (return v1)))
    )
  )"
                                                  : two_calls  ? R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.call:(LNamed;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "LNamed;.get:()I")
         (move-result v1)
         (invoke-virtual (v0) "LNamed;.get:()I")
         (move-result v2)
         (add-int v1 v1 v2)
         (return v1)))
    )
  )"
                                                               : R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.call:(LNamed;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "LNamed;.get:()I")
         (move-result v1) (return v1)))
    )
  )");
  auto* caller = invoke_super ? caller_cls->get_vmethods().at(0)
                              : caller_cls->get_dmethods().at(0);
  DexStore root("classes");
  root.add_classes({caller_cls});
  root.add_classes({base, named, other});
  DexStoresVector stores;
  stores.push_back(std::move(root));
  Json::Value config;
  config["InterDexPass"]["normal_primary_dex"] = normal_primary_dex;
  ConfigFiles conf(config);
  return run_cross_store_inliner(stores, conf, caller,
                                 base->get_vmethods().at(0), mode, cross_store);
}

} // namespace

TEST_F(MethodInlineTest, inherited_method_inlined_into_primary_via_subclass) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_inherited_method_into_primary(
      /* invoke_super */ false, /* normal_primary_dex */ false,
      SoleImplementationInlining::Pass, &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

// Both invokes name `LNamed;.get` and resolve to `LBase;.get`. The test checks
// that both invokes are inlined.
TEST_F(MethodInlineTest, both_calls_to_inherited_method_inlined_via_subclass) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_inherited_method_into_primary(
      /* invoke_super */ false, /* normal_primary_dex */ false,
      SoleImplementationInlining::Registered, &cross_store,
      /* two_calls */ true));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest,
       inherited_method_inlined_into_primary_via_invoke_super) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_inherited_method_into_primary(
      /* invoke_super */ true, /* normal_primary_dex */ false,
      SoleImplementationInlining::Pass, &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest, explicit_inline_of_inherited_method_via_subclass) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_inherited_method_into_primary(
      /* invoke_super */ false, /* normal_primary_dex */ false,
      SoleImplementationInlining::Explicit, &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

TEST_F(MethodInlineTest, secondary_implementation_inlined_into_normal_primary) {
  Json::Value config;
  config["InterDexPass"]["normal_primary_dex"] = true;
  ConfigFiles conf(config);
  size_t cross_store = 0;
  EXPECT_TRUE(inline_sole_implementation_across_dexes(
      conf, /* impl_in_module */ false, &cross_store,
      SoleImplementationInlining::Pass,
      /* root_secondary_implementation */ true));
  EXPECT_EQ(cross_store, 0u);
}

namespace {

// Builds a static `LCaller;.call:()I` that calls a static `helper:()I`, whose
// body calls `LTarget;.get:()I`. With `normal_primary_dex` off, the
// primary-dex fixture puts `LTarget;` in a root-store secondary dex. The
// other fixture puts the caller in a root-store secondary dex and `LTarget;`
// in a module. In both fixtures the helper shares the caller's dex, but not
// necessarily its class. Returns whether the helper was inlined into the
// caller.
bool inline_helper_with_illegal_reference(bool helper_in_caller_class,
                                          bool caller_in_primary_dex,
                                          size_t* cross_store) {
  auto* target_cls = assembler::class_from_string(R"(
    (class (public) "LTarget;"
      (method (public static) "LTarget;.get:()I"
        ((const v0 42) (return v0)))
    )
  )");
  DexClass* caller_cls;
  DexClass* helper_cls = nullptr;
  if (helper_in_caller_class) {
    caller_cls = assembler::class_from_string(R"(
      (class (public) "LCaller;"
        (method (public static) "LCaller;.call:()I"
          ((invoke-static () "LCaller;.helper:()I") (move-result v0)
           (return v0)))
        (method (public static) "LCaller;.helper:()I"
          ((invoke-static () "LTarget;.get:()I") (move-result v0)
           (return v0)))
      )
    )");
  } else {
    caller_cls = assembler::class_from_string(R"(
      (class (public) "LCaller;"
        (method (public static) "LCaller;.call:()I"
          ((invoke-static () "LHelper;.helper:()I") (move-result v0)
           (return v0)))
      )
    )");
    helper_cls = assembler::class_from_string(R"(
      (class (public) "LHelper;"
        (method (public static) "LHelper;.helper:()I"
          ((invoke-static () "LTarget;.get:()I") (move-result v0)
           (return v0)))
      )
    )");
  }
  auto* caller = DexMethod::get_method("LCaller;.call:()I")->as_def();
  auto* helper =
      DexMethod::get_method(helper_in_caller_class ? "LCaller;.helper:()I"
                                                   : "LHelper;.helper:()I")
          ->as_def();

  DexClasses callers{caller_cls};
  if (helper_cls != nullptr) {
    callers.push_back(helper_cls);
  }
  DexStoresVector stores;
  DexStore root("classes");
  if (caller_in_primary_dex) {
    root.add_classes(std::move(callers));
    root.add_classes({target_cls});
    stores.push_back(std::move(root));
  } else {
    root.add_classes({});
    root.add_classes(std::move(callers));
    stores.push_back(std::move(root));
    DexStore module("module", {"classes"});
    module.add_classes({target_cls});
    stores.push_back(std::move(module));
  }

  Json::Value config;
  config["InterDexPass"]["normal_primary_dex"] = false;
  ConfigFiles conf(config);
  return run_cross_store_inliner(stores, conf, caller, helper,
                                 SoleImplementationInlining::Direct,
                                 cross_store);
}

} // namespace

// The helper's reference into the secondary dex is already in the caller's
// class, so inlining adds none.
TEST_F(MethodInlineTest, same_class_helper_inlined_into_primary) {
  size_t cross_store = 0;
  EXPECT_TRUE(inline_helper_with_illegal_reference(
      /* helper_in_caller_class */ true, /* caller_in_primary_dex */ true,
      &cross_store));
  EXPECT_EQ(cross_store, 0u);
}

// Another primary-dex class would gain the reference into the secondary dex.
TEST_F(MethodInlineTest, other_primary_class_helper_not_inlined) {
  size_t cross_store = 0;
  EXPECT_FALSE(inline_helper_with_illegal_reference(
      /* helper_in_caller_class */ false, /* caller_in_primary_dex */ true,
      &cross_store));
  EXPECT_GT(cross_store, 0u);
}

// The helper is in another root-store class, and inlining it would give the
// caller's class a reference to a module class.
TEST_F(
    MethodInlineTest,
    other_root_class_helper_not_inlined_when_caller_would_gain_module_reference) {
  size_t cross_store = 0;
  EXPECT_FALSE(inline_helper_with_illegal_reference(
      /* helper_in_caller_class */ false, /* caller_in_primary_dex */ false,
      &cross_store));
  EXPECT_GT(cross_store, 0u);
}

namespace {

// With `rewrite_invoke_super`, an inlined callee's invoke-super becomes an
// invoke-direct of its target, also when the caller is in the callee's class.
// Here the invoke-super in `Foo.m()` names `super_ref` and runs the default
// method `I.m()`, which an invoke-direct cannot name, for `super.m()`
// (`super_ref` is `Base.m()`) and for `I.super.m()` (`super_ref` is `I.m()`),
// so `Foo.m()` must not be inlined into `Caller.caller`.
void check_invoke_super_is_not_relocated(ConfigFiles& conf,
                                         const std::string& super_ref) {
  create_object_class();
  ClassCreator intf_creator(DexType::make_type("LI;"));
  intf_creator.set_super(type::java_lang_Object());
  intf_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  intf_creator.add_method(DexMethod::make_method("LI;.m:()V")
                              ->make_concrete(ACC_PUBLIC,
                                              assembler::ircode_from_string(R"(
        ((load-param-object v0)
         (invoke-static () "LHelper;.run:()V")
         (return-void))
      )"),
                                              /* is_virtual */ true));
  auto* intf_cls = intf_creator.create();
  auto* base_cls = assembler::class_from_string(
      R"((class (public) "LBase;" implements "LI;"))");
  const auto* caller_str = R"(
    (
      (load-param-object v0)
      (invoke-virtual (v0) "LFoo;.m:()V")
      (return-void)
    )
  )";
  const auto caller_method =
      std::string(R"((method (public static) "LCaller;.caller:(LFoo;)V" )") +
      caller_str + ")";
  auto* foo_cls = assembler::class_from_string(
      std::string(
          R"((class (public) "LFoo;" extends "LBase;" implements "LI;")") +
      R"(
           (method (public) "LFoo;.m:()V"
             ((load-param-object v0)
              (invoke-super (v0) ")" +
      super_ref + R"(")
              (return-void)))
           ))");
  auto* caller_cls = assembler::class_from_string(
      R"((class (public) "LCaller;" )" + caller_method + ")");
  std::vector<DexClass*> classes{intf_cls, base_cls, foo_cls, caller_cls};
  auto* caller = caller_cls->get_dmethods().at(0);
  auto* foo_m = foo_cls->get_vmethods().at(0);

  DexStoresVector stores;
  DexStore store("root");
  store.add_classes(classes);
  stores.push_back(std::move(store));
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  inliner::InlinerConfig inliner_config;
  inliner_config.populate(scope);
  inliner_config.virtual_inline = true;
  inliner_config.rewrite_invoke_super = true;
  inliner_config.use_call_site_summaries = false;
  inliner_config.shrinker.run_const_prop = false;
  inliner_config.shrinker.compute_pure_methods = false;
  ConcurrentMethodResolver concurrent_method_resolver;
  UnorderedSet<DexMethod*> candidates{foo_m};
  init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
      scope, /* create_init_class_insns */ false);
  MultiMethodInliner inliner(scope, init_classes_with_side_effects, stores,
                             conf, candidates,
                             std::ref(concurrent_method_resolver),
                             inliner_config, /* min_sdk */ 0, InterDex);
  inliner.inline_methods();

  EXPECT_EQ(inliner.get_inlined().count(foo_m), 0);
  caller->get_code()->clear_cfg();
  auto expected = assembler::ircode_from_string(caller_str);
  EXPECT_CODE_EQ(caller->get_code(), expected.get());
}

} // namespace

TEST_F(MethodInlineTest, invoke_super_of_inherited_default_is_not_relocated) {
  check_invoke_super_is_not_relocated(conf, "LBase;.m:()V");
}

TEST_F(MethodInlineTest, interface_super_call_is_not_relocated) {
  check_invoke_super_is_not_relocated(conf, "LI;.m:()V");
}

// class Base extends Missing {} // Missing is not in the input
// class Sub extends Base { public int m() { return 1; } }
// int use(Base b) { return b.m(); }
// `b.m()` has an unknown target (`Missing` could declare `m()`), but it runs
// `Sub.m()` for a `Sub`, so `Sub.m()` is not deleted.
TEST_F(MethodInlineTest, delete_methods_keeps_subclass_target_of_unknown_call) {
  create_object_class();
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LMissing;"));
  auto* base_cls = base_creator.create();
  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base_cls->get_type());
  auto* sub_m = assembler::method_from_string(R"(
    (method (public) "LSub;.m:()I"
      ((load-param-object v0) (const v1 1) (return v1)))
  )");
  sub_creator.add_method(sub_m);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LSub;.use:(LBase;)I"
      ((load-param-object v0)
       (invoke-virtual (v0) "LBase;.m:()I")
       (move-result v1)
       (return v1)))
  )"));
  auto* sub_cls = sub_creator.create();
  Scope scope{base_cls, sub_cls};
  UnorderedSet<DexMethod*> removable{sub_m};

  auto deleted = delete_methods(
      scope, removable,
      [](DexMethodRef* ref, MethodSearch search, const DexMethod* caller) {
        return resolve_method(ref, search, caller);
      });

  EXPECT_TRUE(deleted.empty());
}

// class Base extends Missing {} // Missing is not in the input
// class Sub extends Base { public int m() { return 1; } }
// int use(Base b) { return (int) BASE_M.invokeExact(b); }
// `BASE_M` is a method handle (tool-generated here) of the virtual method
// `Base.m()`. Like `b.m()`, its call has an unknown target but runs `Sub.m()`
// for a `Sub`, so `Sub.m()` is not deleted.
TEST_F(MethodInlineTest,
       delete_methods_keeps_subclass_target_of_unknown_handle_call) {
  create_object_class();
  ClassCreator base_creator(DexType::make_type("LBase;"));
  base_creator.set_super(DexType::make_type("LMissing;"));
  auto* base_cls = base_creator.create();
  ClassCreator sub_creator(DexType::make_type("LSub;"));
  sub_creator.set_super(base_cls->get_type());
  auto* sub_m = assembler::method_from_string(R"(
    (method (public) "LSub;.m:()I"
      ((load-param-object v0) (const v1 1) (return v1)))
  )");
  sub_creator.add_method(sub_m);
  sub_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LSub;.use:(LBase;)I"
      ((load-param-object v0)
       (const-method-handle invoke-instance "LBase;.m:()I")
       (move-result-pseudo-object v1)
       (invoke-polymorphic (v1 v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LBase;)I")
       (move-result v2)
       (return v2)))
  )"));
  auto* sub_cls = sub_creator.create();
  Scope scope{base_cls, sub_cls};
  UnorderedSet<DexMethod*> removable{sub_m};

  auto deleted = delete_methods(
      scope, removable,
      [](DexMethodRef* ref, MethodSearch search, const DexMethod* caller) {
        return resolve_method(ref, search, caller);
      });

  EXPECT_TRUE(deleted.empty());
}

namespace {

// A static `LOther;.run:()I` that returns `LHelper;.choose(5)`, so that the
// helper has more than one caller and is inlined per call site.
DexClass* make_other_choose_caller() {
  return assembler::class_from_string(R"(
    (class (public) "LOther;"
      (method (public static) "LOther;.run:()I"
        (
          (const v0 5)
          (invoke-static (v0) "LHelper;.choose:(I)I")
          (move-result v1)
          (return v1)
        )
      )
    )
  )");
}

// A static `use:(<param_type>)I` that returns `<ref>(0)` on its argument.
DexClass* make_zero_caller(const std::string& type,
                           const std::string& param_type,
                           const std::string& invoke,
                           const std::string& ref) {
  return assembler::class_from_string(
      "(class (public) \"" + type + "\" (method (public static) \"" + type +
      ".use:(" + param_type + ")I\" ((load-param-object v0) (const v1 0) (" +
      invoke + " (v0 v1) \"" + ref + "\") (move-result v2) (return v2))))");
}

void run_method_inline_pass_on(const std::vector<DexClass*>& classes) {
  DexStoresVector stores;
  DexStore store("classes");
  store.add_classes(classes);
  stores.push_back(std::move(store));
  auto scope = build_class_scope(stores);
  walk::parallel::code(scope, [&](auto*, IRCode& code) { code.build_cfg(); });
  api::LevelChecker::init(0, scope);
  run_method_inline_pass(stores, /* normal_primary_dex */ false);
}

} // namespace

// class D extends Missing {} // Missing is not in the input
// class E extends D { public int get(int x) { return Helper.choose(x); } }
// int use(E e) { return e.get(1); }
// int use(D d) { return d.get(0); } // target unknown, may run E.get()
// E.get() overrides nothing in the input, but it is neither deleted nor
// specialized for x == 1.
TEST_F(MethodInlineTest,
       possible_target_of_unknown_call_is_kept_unspecialized) {
  create_object_class();
  auto* d_cls = assembler::class_from_string(
      R"((class (public) "LD;" extends "LMissing;"))");
  auto* e_cls = assembler::class_from_string(R"(
    (class (public) "LE;" extends "LD;"
      (method (public) "LE;.get:(I)I"
        ((load-param-object v0)
         (load-param v1)
         (invoke-static (v1) "LHelper;.choose:(I)I")
         (move-result v2)
         (return v2))))
  )");
  auto* caller_cls = assembler::class_from_string(R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.use:(LE;)I"
        ((load-param-object v0)
         (const v1 1)
         (invoke-virtual (v0 v1) "LE;.get:(I)I")
         (move-result v2)
         (return v2))))
  )");

  run_method_inline_pass_on(
      {make_choose_helper(), make_other_choose_caller(), d_cls, e_cls,
       caller_cls,
       make_zero_caller("LUnknownCaller;", "LD;", "invoke-virtual",
                        "LD;.get:(I)I")});

  ASSERT_EQ(e_cls->get_vmethods().size(), 1u);
  EXPECT_TRUE(keeps_choose_result(e_cls->get_vmethods().at(0), 10));
}

namespace {

// class D { public int get(int x) { return 0; } }  // or interface D
// class E extends D { public int get(int x) { return Helper.choose(x); } }
// int use(E e) { return e.get(1); }
// int use(D d) { return (int) D_GET.invokeExact(d, 0); }
// `D_GET` is a method handle (tool-generated here) of `D.get(int)`, which
// dispatches to E.get() on an `E`; returns E.get() after inlining.
DexMethod* inline_with_handle_that_dispatches(bool interface) {
  create_object_class();
  auto* d_cls = assembler::class_from_string(
      interface ? R"((interface (public) "LD;" (method "LD;.get:(I)I")))" : R"(
    (class (public) "LD;"
      (method (public) "LD;.get:(I)I"
        ((load-param-object v0)
         (load-param v1)
         (const v2 0)
         (return v2))))
  )");
  auto* e_cls = assembler::class_from_string(
      std::string(R"((class (public) "LE;" )") +
      (interface ? R"(implements "LD;")" : R"(extends "LD;")") + R"(
      (method (public) "LE;.get:(I)I"
        ((load-param-object v0)
         (load-param v1)
         (invoke-static (v1) "LHelper;.choose:(I)I")
         (move-result v2)
         (return v2)))))");
  auto* caller_cls = assembler::class_from_string(R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.use:(LE;)I"
        ((load-param-object v0)
         (const v1 1)
         (invoke-virtual (v0 v1) "LE;.get:(I)I")
         (move-result v2)
         (return v2))))
  )");
  auto* handle_caller_cls = assembler::class_from_string(
      std::string(R"(
    (class (public) "LHandleCaller;"
      (method (public static) "LHandleCaller;.use:(LD;)I"
        ((load-param-object v0)
         (const v1 0)
         (const-method-handle )") +
      (interface ? "invoke-interface" : "invoke-instance") + R"( "LD;.get:(I)I")
         (move-result-pseudo-object v2)
         (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LD;I)I")
         (move-result v3)
         (return v3))))
  )");

  run_method_inline_pass_on({make_choose_helper(), make_other_choose_caller(),
                             d_cls, e_cls, caller_cls, handle_caller_cls});

  always_assert(e_cls->get_vmethods().size() == 1);
  return e_cls->get_vmethods().at(0);
}

} // namespace

// E.get() overrides `D.get`, to which the handle resolves, so it is not
// specialized for x == 1.
TEST_F(MethodInlineTest,
       override_that_a_handle_dispatches_to_is_unspecialized) {
  EXPECT_TRUE(keeps_choose_result(
      inline_with_handle_that_dispatches(/* interface */ false), 10));
}

// The same for an implementation of an interface method.
TEST_F(MethodInlineTest,
       implementation_that_a_handle_dispatches_to_is_unspecialized) {
  EXPECT_TRUE(keeps_choose_result(
      inline_with_handle_that_dispatches(/* interface */ true), 10));
}

// class D extends Missing {} // Missing is not in the input
// class E extends D { public int get(int x) { return Helper.choose(x); } }
// int use(E e) { return e.get(1); }
// int use(D d) { return (int) D_GET.invokeExact(d, 0); }
// `D_GET` is a method handle (tool-generated here) of the virtual method
// `D.get(int)`. Like `d.get(0)`, its call has an unknown target and may run
// E.get(), so E.get() is neither deleted nor specialized for x == 1.
TEST_F(MethodInlineTest,
       possible_target_of_unknown_handle_call_is_kept_unspecialized) {
  create_object_class();
  auto* d_cls = assembler::class_from_string(
      R"((class (public) "LD;" extends "LMissing;"))");
  auto* e_cls = assembler::class_from_string(R"(
    (class (public) "LE;" extends "LD;"
      (method (public) "LE;.get:(I)I"
        ((load-param-object v0)
         (load-param v1)
         (invoke-static (v1) "LHelper;.choose:(I)I")
         (move-result v2)
         (return v2))))
  )");
  auto* caller_cls = assembler::class_from_string(R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.use:(LE;)I"
        ((load-param-object v0)
         (const v1 1)
         (invoke-virtual (v0 v1) "LE;.get:(I)I")
         (move-result v2)
         (return v2))))
  )");
  auto* handle_caller_cls = assembler::class_from_string(R"(
    (class (public) "LHandleCaller;"
      (method (public static) "LHandleCaller;.use:(LD;)I"
        ((load-param-object v0)
         (const v1 0)
         (const-method-handle invoke-instance "LD;.get:(I)I")
         (move-result-pseudo-object v2)
         (invoke-polymorphic (v2 v0 v1) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LD;I)I")
         (move-result v3)
         (return v3))))
  )");

  run_method_inline_pass_on({make_choose_helper(), make_other_choose_caller(),
                             d_cls, e_cls, caller_cls, handle_caller_cls});

  ASSERT_EQ(e_cls->get_vmethods().size(), 1u);
  EXPECT_TRUE(keeps_choose_result(e_cls->get_vmethods().at(0), 10));
}

// interface I { default int m() { return 1; } }
// class D extends Missing implements I {} // Missing is not in the input
// int viaD(D d) { return d.m(); }
// `d.m()` has an unknown target (`Missing` could declare `m()`), but it runs
// `I.m()` unless it does, so `I.m()` is not deleted.
TEST_F(MethodInlineTest,
       delete_methods_keeps_interface_target_of_unknown_call) {
  create_object_class();
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_m = assembler::method_from_string(R"(
    (method (public) "LI;.m:()I"
      ((load-param-object v0) (const v1 1) (return v1)))
  )");
  i_creator.add_method(i_m);
  auto* i_cls = i_creator.create();
  auto* d_cls = assembler::class_from_string(
      R"((class (public) "LD;" extends "LMissing;" implements "LI;"))");
  auto* x_cls = assembler::class_from_string(R"(
    (class (public) "LX;"
      (method (public static) "LX;.viaD:(LD;)I"
        ((load-param-object v0)
         (invoke-virtual (v0) "LD;.m:()I")
         (move-result v1)
         (return v1))))
  )");
  Scope scope{i_cls, d_cls, x_cls};
  UnorderedSet<DexMethod*> removable{i_m};

  auto deleted = delete_methods(
      scope, removable,
      [](DexMethodRef* ref, MethodSearch search, const DexMethod* caller) {
        return resolve_method(ref, search, caller);
      });

  EXPECT_TRUE(deleted.empty());
}

// interface I { int get(int x); }
// class D extends Missing implements I {} // Missing is not in the input
// class E extends D { public int get(int x) { return Helper.choose(x); } }
// int use(E e) { return e.get(1); }
// int use(D d) { return d.get(0); } // target unknown, may run E.get()
// E.get() is neither deleted nor specialized for x == 1.
TEST_F(
    MethodInlineTest,
    possible_target_of_unknown_call_through_interface_is_kept_unspecialized) {
  create_object_class();
  auto* i_cls = assembler::class_from_string(R"(
    (interface (public) "LI;"
      (method "LI;.get:(I)I"))
  )");
  auto* d_cls = assembler::class_from_string(
      R"((class (public abstract) "LD;" extends "LMissing;" implements "LI;"))");
  auto* e_cls = assembler::class_from_string(R"(
    (class (public) "LE;" extends "LD;"
      (method (public) "LE;.get:(I)I"
        ((load-param-object v0)
         (load-param v1)
         (invoke-static (v1) "LHelper;.choose:(I)I")
         (move-result v2)
         (return v2))))
  )");
  auto* caller_cls = assembler::class_from_string(R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.use:(LE;)I"
        ((load-param-object v0)
         (const v1 1)
         (invoke-virtual (v0 v1) "LE;.get:(I)I")
         (move-result v2)
         (return v2))))
  )");

  run_method_inline_pass_on(
      {make_choose_helper(), make_other_choose_caller(), i_cls, d_cls, e_cls,
       caller_cls,
       make_zero_caller("LUnknownCaller;", "LD;", "invoke-virtual",
                        "LD;.get:(I)I")});

  ASSERT_EQ(e_cls->get_vmethods().size(), 1u);
  EXPECT_TRUE(keeps_choose_result(e_cls->get_vmethods().at(0), 10));
}

// interface I { default int m() { return 1; } }
// class D extends Missing implements I {} // Missing is not in the input
// int use(D d) { return (int) D_M.invokeExact(d); }
// `D_M` is a method handle (tool-generated here) of the virtual method
// `D.m()`. Like `d.m()`, its call has an unknown target but runs `I.m()`
// unless `Missing` declares `m()`, so `I.m()` is not deleted.
TEST_F(MethodInlineTest,
       delete_methods_keeps_interface_target_of_unknown_handle_call) {
  create_object_class();
  ClassCreator i_creator(DexType::make_type("LI;"));
  i_creator.set_super(type::java_lang_Object());
  i_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* i_m = assembler::method_from_string(R"(
    (method (public) "LI;.m:()I"
      ((load-param-object v0) (const v1 1) (return v1)))
  )");
  i_creator.add_method(i_m);
  auto* i_cls = i_creator.create();
  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LMissing;"));
  d_creator.add_interface(i_cls->get_type());
  d_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LD;.use:(LD;)I"
      ((load-param-object v0)
       (const-method-handle invoke-instance "LD;.m:()I")
       (move-result-pseudo-object v1)
       (invoke-polymorphic (v1 v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "(LD;)I")
       (move-result v2)
       (return v2)))
  )"));
  auto* d_cls = d_creator.create();
  Scope scope{i_cls, d_cls};
  UnorderedSet<DexMethod*> removable{i_m};

  auto deleted = delete_methods(
      scope, removable,
      [](DexMethodRef* ref, MethodSearch search, const DexMethod* caller) {
        return resolve_method(ref, search, caller);
      });

  EXPECT_TRUE(deleted.empty());
}

// interface I { int get(int x); }
// class D extends Missing implements I {} // Missing is not in the input
// class E extends D { public int get(int x) { return Helper.choose(x); } }
// int use(I i) { return i.get(1); }    // only runs E.get()
// int use(D d) { return d.get(0); }    // target unknown, may run E.get()
// E.get() is not specialized for x == 1.
TEST_F(MethodInlineTest, true_virtual_target_of_unknown_call_keeps_callers) {
  create_object_class();
  auto* intf_cls = assembler::class_from_string(
      R"((interface (public) "LI;" (method "LI;.get:(I)I")))");
  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(DexType::make_type("LMissing;"));
  d_creator.add_interface(intf_cls->get_type());
  auto* d_cls = d_creator.create();
  auto* e_cls = make_choosing_impl("LE;", "extends \"LD;\"");

  run_method_inline_pass_on(
      {intf_cls, make_choose_helper(), make_other_choose_caller(), d_cls, e_cls,
       make_constant_caller("LCaller;", 1),
       make_zero_caller("LUnknownCaller;", "LD;", "invoke-virtual",
                        "LD;.get:(I)I")});

  EXPECT_TRUE(keeps_choose_result(e_cls->get_vmethods().at(0), 10));
}

// @interface Tag { int value(); }
// class FixedTag implements Tag { public int value() { return 42; } }
// int get(Tag tag) { return tag.value(); }
// The runtime creates the instances of Tag that reflection returns, so
// FixedTag.value() is not the only implementation, and the call stays.
TEST_F(MethodInlineTest, true_virtual_call_of_annotation_method_stays) {
  create_object_class();
  ClassCreator tag_creator(DexType::make_type("LTag;"));
  tag_creator.set_super(type::java_lang_Object());
  tag_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT |
                         ACC_ANNOTATION);
  auto* tag_value = DexMethod::make_method("LTag;.value:()I")
                        ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT,
                                        /* is_virtual */ true);
  tag_creator.add_method(tag_value);
  auto* tag_cls = tag_creator.create();
  ClassCreator fixed_creator(DexType::make_type("LFixedTag;"));
  fixed_creator.set_super(type::java_lang_Object());
  fixed_creator.add_interface(tag_cls->get_type());
  fixed_creator.add_method(assembler::method_from_string(R"(
    (method (public) "LFixedTag;.value:()I"
      ((load-param-object v0)
       (const v1 42)
       (return v1)))
  )"));
  auto* fixed_cls = fixed_creator.create();
  auto* caller_cls = assembler::class_from_string(R"(
    (class (public) "LCaller;"
      (method (public static) "LCaller;.get:(LTag;)I"
        ((load-param-object v0)
         (invoke-interface (v0) "LTag;.value:()I")
         (move-result v1)
         (return v1))))
  )");

  run_method_inline_pass_on({tag_cls, fixed_cls, caller_cls});

  auto* code = caller_cls->get_dmethods().at(0)->get_code();
  code->build_cfg();
  size_t calls = 0;
  for (auto& mie : InstructionIterable(code->cfg())) {
    if (mie.insn->opcode() == OPCODE_INVOKE_INTERFACE &&
        mie.insn->get_method() == tag_value) {
      ++calls;
    }
  }
  EXPECT_EQ(calls, 1u);
}
