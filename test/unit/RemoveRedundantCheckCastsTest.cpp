/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RemoveRedundantCheckCasts.h"

#include <gtest/gtest.h>
#include <utility>

#include "Creators.h"
#include "DexAsm.h"
#include "EvaluateTypeChecks.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "Peephole.h"
#include "RedexTest.h"
#include "ScopeHelper.h"
#include "Show.h"

namespace {

using namespace check_casts;

void run_passes(const std::vector<Pass*>& passes,
                std::vector<DexClass*> classes) {
  std::vector<DexStore> stores;
  DexMetadata dm;
  dm.set_id("classes");
  DexStore store(dm);
  store.add_classes(std::move(classes));
  stores.emplace_back(std::move(store));
  PassManager manager(passes);

  Json::Value conf_obj = Json::nullValue;
  ConfigFiles dummy_config(conf_obj);
  dummy_config.parse_global_config();
  manager.run_passes(stores, dummy_config);
}

struct RemoveRedundantCheckCastsTest : public RedexTest {
  std::vector<DexClass*> m_classes;
  DexClass* m_class;
  DexTypeList* m_args;
  DexProto* m_proto;
  DexClass* m_cls;

  /**
   * Hierarchy:
   *
   * A extends B extends C
   * A implements I_A
   * B implements I_B0 and I_B1
   * C implements I_C
   */
  void create_hierarchy() {
    std::vector<DexType*> no_interfaces;

    DexType* i_c_type = DexType::make_type("LI_C;");
    DexClass* i_c_cls = create_class(i_c_type, type::java_lang_Object(),
                                     no_interfaces, ACC_PUBLIC | ACC_INTERFACE);
    m_classes.push_back(i_c_cls);

    std::vector<DexType*> c_interfaces{i_c_type};
    DexType* c_type = DexType::make_type("LC;");
    DexClass* c_cls = create_class(c_type, type::java_lang_Object(),
                                   c_interfaces, ACC_PUBLIC);
    m_classes.push_back(c_cls);

    DexType* i_b0_type = DexType::make_type("I_B0;");
    DexClass* i_b0_cls =
        create_class(i_b0_type, type::java_lang_Object(), no_interfaces,
                     ACC_PUBLIC | ACC_INTERFACE);
    m_classes.push_back(i_b0_cls);

    DexType* i_b1_type = DexType::make_type("I_B1;");
    DexClass* i_b1_cls =
        create_class(i_b1_type, type::java_lang_Object(), no_interfaces,
                     ACC_PUBLIC | ACC_INTERFACE);
    m_classes.push_back(i_b1_cls);

    std::vector<DexType*> b_interfaces{i_b0_type, i_b1_type};
    DexType* b_type = DexType::make_type("LB;");
    DexClass* b_cls = create_class(b_type, c_type, b_interfaces, ACC_PUBLIC);
    m_classes.push_back(b_cls);

    DexType* i_a_type = DexType::make_type("I_A;");
    DexClass* i_a_cls = create_class(i_a_type, type::java_lang_Object(),
                                     no_interfaces, ACC_PUBLIC | ACC_INTERFACE);
    m_classes.push_back(i_a_cls);

    std::vector<DexType*> a_interfaces{i_a_type};
    DexType* a_type = DexType::make_type("LA;");
    DexClass* a_cls = create_class(a_type, b_type, a_interfaces, ACC_PUBLIC);
    m_classes.push_back(a_cls);
  }

  void add_testing_class() {
    std::vector<DexType*> no_interfaces;
    DexType* type = DexType::make_type("testClass");
    m_cls =
        create_class(type, type::java_lang_Object(), no_interfaces, ACC_PUBLIC);
    m_classes.push_back(m_cls);
  }

  RemoveRedundantCheckCastsTest() {
    create_hierarchy();
    add_testing_class();

    m_args = DexTypeList::make_type_list({});
    m_proto = DexProto::make_proto(type::_void(), m_args);
  }

  DexMethod* create_empty_method(const std::string& name) {
    DexMethod* method =
        DexMethod::make_method(m_cls->get_type(), DexString::make_string(name),
                               m_proto)
            ->make_concrete(ACC_PUBLIC | ACC_STATIC, false);
    method->set_code(std::make_unique<IRCode>(method, 1));
    m_cls->add_method(method);
    return method;
  }

  void run_remove_redundant_check_casts() {
    std::vector<Pass*> passes = {new RemoveRedundantCheckCastsPass()};
    run_passes(passes, m_classes);
  }

  ~RemoveRedundantCheckCastsTest() {}
};

} // namespace

TEST_F(RemoveRedundantCheckCastsTest, simplestCase) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("simplestCase");

  const auto* str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
      (check-cast v0 "LC;")
      (move-result-pseudo-object v0)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// Exercises L05: the unused cast to D is removed even though it could fail.
TEST_F(RemoveRedundantCheckCastsTest, weaken_remove) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("weaken_remove");

  const auto* str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
      (check-cast v0 "LD;")
      (move-result-pseudo-object v0)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// Exercises L05: the field needs only BB, so the cast to CC is weakened to BB.
TEST_F(RemoveRedundantCheckCastsTest, weaken) {
  auto* a_type = DexType::make_type("LAA;");
  auto* b_type = DexType::make_type("LBB;");
  auto* c_type = DexType::make_type("LCC;");
  ClassCreator a_creator(a_type);
  a_creator.set_super(type::java_lang_Object());
  ClassCreator b_creator(b_type);
  b_creator.set_super(a_type);
  ClassCreator c_creator(c_type);
  c_creator.set_super(b_type);
  a_creator.create();
  b_creator.create();
  c_creator.create();

  using namespace dex_asm;
  DexMethod* method = create_empty_method("weaken_remove");

  const auto* str = R"(
    (
      (sget-object "LDummy;.fooA:LAA;")
      (move-result-pseudo-object v0)
      (check-cast v0 "LCC;")
      (move-result-pseudo-object v0)
      (sput-object v0 "LDummy;.fooB:LBB;")
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (sget-object "LDummy;.fooA:LAA;")
      (move-result-pseudo-object v0)
      (check-cast v0 "LBB;")
      (move-result-pseudo-object v0)
      (sput-object v0 "LDummy;.fooB:LBB;")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, castingZero) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("castingZero");

  const auto* str = R"(
    (
      (const v0 0)
      (check-cast v0 "LC;")
      (move-result-pseudo-object v0)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (const v0 0)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, parentCheckCast) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("parentCheckCast");

  const auto* str = R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (check-cast v0 "LB;")
      (move-result-pseudo-object v0)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, skipParentCheckCast) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("skipParentCheckCast");

  const auto* str = R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (check-cast v0 "LC;")
      (move-result-pseudo-object v0)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LA;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, subclassCheckCast) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("subclassCheckCast");

  const auto* str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
      (check-cast v0 "LB;")
      (move-result-pseudo-object v0)
      (sput-object v0 "LD;.bar:LB;")
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LC;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LC;.<init>:()V")
      (check-cast v0 "LB;")
      (move-result-pseudo-object v0)
      (sput-object v0 "LD;.bar:LB;")
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, directInterfaceCheckCast_WithMove) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("directInterfaceCheckCast_WithMove");

  const auto* str = R"(
    (
      (new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (check-cast v0 "I_B0;")
      (move-result-pseudo-object v1)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (move-object v1 v0)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, parentInterfaceCheckCast_WithMove) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("parentInterfaceCheckCast_WithMove");

  const auto* str = R"(
    (
      (new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (check-cast v0 "LI_C;")
      (move-result-pseudo-object v1)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (move-object v1 v0)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

TEST_F(RemoveRedundantCheckCastsTest, sameTypeInterfaceCheckCast) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("sameTypeInterfaceCheckCast");

  const auto* str = R"(
    (
      (const v1 0)
      (const v0 0)

      (if-eqz v0 :lb0)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")
      (goto :lb1)

      (:lb0)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")

      (:lb1)
      (check-cast v1 "LI_C;")
      (move-result-pseudo-object v1)
      (return-void)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (const v1 0)
      (const v0 0)

      (if-eqz v0 :lb1)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")
      (:lb0)
      (return-void)
      (:lb1)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")
      (goto :lb0)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

// A and B declare different interfaces, but B is still A's super class, so the
// merge is B -- which inherits I_C from C. The cast is therefore redundant.
TEST_F(RemoveRedundantCheckCastsTest, differentTypeInterfaceCheckCast) {
  using namespace dex_asm;
  DexMethod* method = create_empty_method("differentTypeInterfaceCheckCast");

  const auto* str = R"(
    (
      (const v1 0)
      (const v0 0)

      (if-eqz v0 :lb0)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")
      (goto :lb1)

      (:lb0)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:()V")

      (:lb1)
      (check-cast v1 "LI_C;")
      (move-result-pseudo-object v1)
      (sput-object v1 "LDummy;.foo:LI_C;")
      (return-void)
    )
  )";

  auto code = assembler::ircode_from_string(str);
  method->set_code(std::move(code));

  run_remove_redundant_check_casts();

  const auto* expected_str = R"(
    (
      (const v1 0)
      (const v0 0)

      (if-eqz v0 :lb1)
      (new-instance "LB;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LB;.<init>:()V")
      (:lb0)
      (sput-object v1 "LDummy;.foo:LI_C;")
      (return-void)
      (:lb1)
      (new-instance "LA;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "LA;.<init>:()V")
      (goto :lb0)
    )
  )";
  auto expected_code = assembler::ircode_from_string(expected_str);
  EXPECT_CODE_EQ(expected_code.get(), method->get_code());
}

namespace {

// C and D extend Object and implement interface I.
struct CheckCastsAtArrayMergeTest : public RedexTest {
  std::vector<DexClass*> m_classes;

  CheckCastsAtArrayMergeTest() {
    if (type_class(type::java_lang_Object()) == nullptr) {
      ClassCreator object_creator(type::java_lang_Object());
      object_creator.set_external();
      object_creator.create();
    }
    auto* i_type = DexType::make_type("LI;");
    m_classes.push_back(create_class(i_type, type::java_lang_Object(), {},
                                     ACC_PUBLIC | ACC_INTERFACE));
    for (const auto* name : {"LC;", "LD;"}) {
      m_classes.push_back(create_class(DexType::make_type(name),
                                       type::java_lang_Object(), {i_type},
                                       ACC_PUBLIC));
    }
  }

  // The check-casts left in `body`, a static method of the given signature,
  // after `pass`.
  std::vector<std::string> remaining_casts(Pass* pass,
                                           const std::string& sig,
                                           const std::string& body) {
    auto* method = assembler::method_from_string("(method (public static) \"" +
                                                 sig + "\" (" + body + "))");
    auto* cls = create_class(DexType::make_type("LCaller;"),
                             type::java_lang_Object(), {}, ACC_PUBLIC);
    cls->add_method(method);
    auto classes = m_classes;
    classes.push_back(cls);
    run_passes({pass}, classes);
    std::vector<std::string> casts;
    for (const auto& mie : InstructionIterable(*method->get_code())) {
      if (mie.insn->opcode() == OPCODE_CHECK_CAST) {
        casts.push_back(show(mie.insn->get_type()));
      }
    }
    return casts;
  }
};

// static void call(boolean f, C[] cs, D[] ds) {
//   Object x = f ? cs : ds;  // ART's verifier merges these to Object[]
//   sink((I[]) x);
// }
const char* kCastOfMergedArrays = R"(
  (load-param v5)
  (load-param-object v6)
  (load-param-object v7)
  (move-object v0 v6)
  (if-eqz v5 :join)
  (move-object v0 v7)
  (:join)
  (check-cast v0 "[LI;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LCaller;.sink:([LI;)V")
  (return-void)
)";

} // namespace

/*
 * interface K {}
 * interface I2 extends K {}
 * interface J2 extends K {}
 * static void call(boolean f, I2[] is, J2[] js) {
 *   Object x = f ? is : js;  // ART's verifier merges these to Object[]
 *   sinkK((K[]) x);
 * }
 */
const char* kCastOfMergedInterfaceArrays = R"(
  (load-param v5)
  (load-param-object v6)
  (load-param-object v7)
  (move-object v0 v6)
  (if-eqz v5 :join)
  (move-object v0 v7)
  (:join)
  (check-cast v0 "[LK;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LCaller;.sinkK:([LK;)V")
  (return-void)
)";

struct CheckCastsAtInterfaceArrayMergeTest : public CheckCastsAtArrayMergeTest {
  CheckCastsAtInterfaceArrayMergeTest() {
    auto* k = DexType::make_type("LK;");
    m_classes.push_back(create_class(k, type::java_lang_Object(), {},
                                     ACC_PUBLIC | ACC_INTERFACE));
    for (const auto* name : {"LI2;", "LJ2;"}) {
      m_classes.push_back(create_class(DexType::make_type(name),
                                       type::java_lang_Object(), {k},
                                       ACC_PUBLIC | ACC_INTERFACE));
    }
  }
};

TEST_F(CheckCastsAtInterfaceArrayMergeTest, castStays) {
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(Z[LI2;[LJ2;)V",
                            kCastOfMergedInterfaceArrays),
            (std::vector<std::string>{"[LK;"}));
}

TEST_F(CheckCastsAtInterfaceArrayMergeTest, castIsNotEvaluated) {
  EXPECT_EQ(remaining_casts(new EvaluateTypeChecksPass(),
                            "LCaller;.call:(Z[LI2;[LJ2;)V",
                            kCastOfMergedInterfaceArrays),
            (std::vector<std::string>{"[LK;"}));
}

/*
 * static void call(int n, C[] cs, D[] ds, I[] is) {
 *   Object x = n == 0 ? cs : n == 1 ? ds : is;
 *   sink((I[]) x);
 * }
 *
 * ART's verifier merges the three arrays to Object[] or to I[], depending on
 * the order in which it merges them.
 */
TEST_F(CheckCastsAtArrayMergeTest, castOfThreeMergedArraysStays) {
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(I[LC;[LD;[LI;)V", R"(
    (load-param v4)
    (load-param-object v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v0 v7)
    (if-eqz v4 :c)
    (const v2 1)
    (if-eq v4 v2 :d)
    (goto :join)
    (:c)
    (move-object v0 v5)
    (goto :join)
    (:d)
    (move-object v0 v6)
    (:join)
    (check-cast v0 "[LI;")
    (move-result-pseudo-object v1)
    (invoke-static (v1) "LCaller;.sink:([LI;)V")
    (return-void)
  )"),
            (std::vector<std::string>{"[LI;"}));
}

TEST_F(CheckCastsAtArrayMergeTest, castOfMergedArraysStays) {
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(Z[LC;[LD;)V", kCastOfMergedArrays),
            (std::vector<std::string>{"[LI;"}));
}

TEST_F(CheckCastsAtArrayMergeTest, castOfMergedArraysIsNotEvaluated) {
  EXPECT_EQ(remaining_casts(new EvaluateTypeChecksPass(),
                            "LCaller;.call:(Z[LC;[LD;)V", kCastOfMergedArrays),
            (std::vector<std::string>{"[LI;"}));
}

// The same for an element of merged C[][] and D[][], which ART merges to
// Object[][].
TEST_F(CheckCastsAtArrayMergeTest, castOfElementOfMergedArraysStays) {
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(Z[[LC;[[LD;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v0 v6)
    (if-eqz v5 :join)
    (move-object v0 v7)
    (:join)
    (const v2 0)
    (aget-object v0 v2)
    (move-result-pseudo-object v3)
    (check-cast v3 "[LI;")
    (move-result-pseudo-object v1)
    (invoke-static (v1) "LCaller;.sink:([LI;)V")
    (return-void)
  )"),
            (std::vector<std::string>{"[LI;"}));
}

/*
 * static void sink(I[] a) {}
 * static void call(boolean f, C[] cs, D[] ds) {
 *   I[] r = f ? (I[]) cs : (I[]) ds;
 *   sink(r);
 * }
 *
 * Each cast is an upcast, but ART's verifier merges C[] and D[] to Object[],
 * which it does not accept as an I[], so both casts stay.
 */
TEST_F(CheckCastsAtArrayMergeTest, castsOfArraysMergedAfterwardsStay) {
  auto casts = remaining_casts(new RemoveRedundantCheckCastsPass(),
                               "LCaller;.call:(Z[LC;[LD;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (if-eqz v5 :other)
    (check-cast v6 "[LI;")
    (move-result-pseudo-object v0)
    (goto :join)
    (:other)
    (check-cast v7 "[LI;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LCaller;.sink:([LI;)V")
    (return-void)
  )");
  EXPECT_EQ(casts, (std::vector<std::string>{"[LI;", "[LI;"}));
}

// Without a merge, the upcast goes.
TEST_F(CheckCastsAtArrayMergeTest, castOfArrayNotMergedIsRemoved) {
  auto casts = remaining_casts(new RemoveRedundantCheckCastsPass(),
                               "LCaller;.call:([LC;)V", R"(
    (load-param-object v6)
    (check-cast v6 "[LI;")
    (move-result-pseudo-object v0)
    (invoke-static (v0) "LCaller;.sink:([LI;)V")
    (return-void)
  )");
  EXPECT_TRUE(casts.empty());
}

/*
 * interface J extends K, L {}
 * class B implements K, L {}
 * class A extends B implements J {}
 *
 * static void sink(K[] a) {}
 * static void call(boolean f, Object[] os, J[] js) {
 *   K[] r = f ? (A[]) os : js;
 *   sink(r);
 * }
 *
 * ART's verifier merges A[] and J[] to J[], which is a K[]. Weakening the cast
 * to B[], which is all `sink` needs, would leave B[] and J[] to merge, which
 * the verifier merges to Object[], which is not a K[].
 */
TEST_F(CheckCastsAtArrayMergeTest, castMergedAfterwardsIsNotWeakened) {
  auto make_interface = [&](const char* name,
                            const std::vector<DexType*>& supers = {}) {
    auto* t = DexType::make_type(name);
    m_classes.push_back(create_class(t, type::java_lang_Object(), supers,
                                     ACC_PUBLIC | ACC_INTERFACE));
    return t;
  };
  auto* k = make_interface("LK;");
  auto* l = make_interface("LL;");
  auto* j = make_interface("LJ;", {k, l});
  auto* b = DexType::make_type("LB;");
  m_classes.push_back(
      create_class(b, type::java_lang_Object(), {k, l}, ACC_PUBLIC));
  m_classes.push_back(
      create_class(DexType::make_type("LA;"), b, {j}, ACC_PUBLIC));
  auto casts = remaining_casts(new RemoveRedundantCheckCastsPass(),
                               "LCaller;.call:(Z[Ljava/lang/Object;[LJ;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v1 v7)
    (if-eqz v5 :join)
    (check-cast v6 "[LA;")
    (move-result-pseudo-object v1)
    (:join)
    (invoke-static (v1) "LCaller;.sink:([LK;)V")
    (return-void)
  )");
  EXPECT_EQ(casts, (std::vector<std::string>{"[LA;"}));
}

/*
 * static C[] retC() { ... }
 * static void call(boolean f) {
 *   I[] r = f ? (I[]) retC() : (I[]) retD();
 *   sink(r);
 * }
 *
 * The peephole sees no merges, so it keeps casts to such array types.
 */
TEST_F(CheckCastsAtArrayMergeTest, peepholeKeepsCastsOfArraysMergedAfterwards) {
  EXPECT_EQ(remaining_casts(new PeepholePass(), "LCaller;.call:(Z)V", R"(
    (load-param v5)
    (if-eqz v5 :other)
    (invoke-static () "LCaller;.retC:()[LC;")
    (move-result-object v0)
    (check-cast v0 "[LI;")
    (move-result-pseudo-object v0)
    (goto :join)
    (:other)
    (invoke-static () "LCaller;.retD:()[LD;")
    (move-result-object v0)
    (check-cast v0 "[LI;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LCaller;.sink:([LI;)V")
    (return-void)
  )"),
            (std::vector<std::string>{"[LI;", "[LI;"}));
}

/*
 * static void call(boolean f, C[][] css, D[] ds) {
 *   I[] e = f ? ((I[][]) css)[0] : ds;
 *   sink(e);
 * }
 *
 * Without the cast, the element is a C[], which ART's verifier merges with
 * D[] to Object[].
 */
TEST_F(CheckCastsAtArrayMergeTest, castOfArrayWhoseElementIsMergedStays) {
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(Z[[LC;[LD;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v2 v7)
    (if-eqz v5 :join)
    (check-cast v6 "[[LI;")
    (move-result-pseudo-object v0)
    (const v1 0)
    (aget-object v0 v1)
    (move-result-pseudo-object v2)
    (:join)
    (invoke-static (v2) "LCaller;.sink:([LI;)V")
    (return-void)
  )"),
            (std::vector<std::string>{"[[LI;"}));
}

// A value that merges only with null keeps its type, so the upcast goes.
TEST_F(CheckCastsAtArrayMergeTest, castOfArrayMergedWithNullIsRemoved) {
  EXPECT_TRUE(remaining_casts(new RemoveRedundantCheckCastsPass(),
                              "LCaller;.call:(Z[LC;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (const v0 0)
    (if-eqz v5 :join)
    (check-cast v6 "[LI;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LCaller;.sink:([LI;)V")
    (return-void)
  )")
                  .empty());
}

/*
 * interface J extends X, Y {}
 * class A implements X {}
 * class B extends A implements Y {}
 * static void call(boolean f, B[] bs, J[] js) {
 *   X[] x = f ? (A[]) bs : js;
 *   sinkX(x);
 * }
 *
 * A[] and J[] merge to an array of X. Without the cast B[] merges with J[],
 * and B implements Y too: a verifier that merges a class and an interface to
 * an interface of the class may pick Y[], which `sinkX` does not accept. The
 * cast stays.
 */
TEST_F(CheckCastsAtArrayMergeTest, castOfArrayOfClassWithInterfaceStays) {
  auto* x = DexType::make_type("LX;");
  auto* y = DexType::make_type("LY;");
  auto* a = DexType::make_type("LA;");
  for (auto* t : {x, y}) {
    m_classes.push_back(create_class(t, type::java_lang_Object(), {},
                                     ACC_PUBLIC | ACC_INTERFACE));
  }
  m_classes.push_back(create_class(DexType::make_type("LJ;"),
                                   type::java_lang_Object(), {x, y},
                                   ACC_PUBLIC | ACC_INTERFACE));
  m_classes.push_back(
      create_class(a, type::java_lang_Object(), {x}, ACC_PUBLIC));
  m_classes.push_back(
      create_class(DexType::make_type("LB;"), a, {y}, ACC_PUBLIC));
  EXPECT_EQ(remaining_casts(new RemoveRedundantCheckCastsPass(),
                            "LCaller;.call:(Z[LB;[LJ;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v0 v7)
    (if-eqz v5 :join)
    (check-cast v6 "[LA;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LCaller;.sinkX:([LX;)V")
    (return-void)
  )"),
            (std::vector<std::string>{"[LA;"}));
}

// P and Q have no interfaces, so a Q[] merges to an array of a class as a P[]
// does, and the cast to P[] goes even where the value merges.
TEST_F(CheckCastsAtArrayMergeTest,
       castOfArrayOfClassWithoutInterfaceIsRemoved) {
  auto* p = DexType::make_type("LP;");
  m_classes.push_back(
      create_class(p, type::java_lang_Object(), {}, ACC_PUBLIC));
  m_classes.push_back(
      create_class(DexType::make_type("LQ;"), p, {}, ACC_PUBLIC));
  EXPECT_TRUE(remaining_casts(new RemoveRedundantCheckCastsPass(),
                              "LCaller;.call:(Z[LQ;[LP;)V", R"(
    (load-param v5)
    (load-param-object v6)
    (load-param-object v7)
    (move-object v0 v7)
    (if-eqz v5 :join)
    (check-cast v6 "[LP;")
    (move-result-pseudo-object v0)
    (:join)
    (invoke-static (v0) "LCaller;.sinkP:([LP;)V")
    (return-void)
  )")
                  .empty());
}

/*
 * static void sink(Cloneable[] x) {}
 * static void f(boolean b, byte[][] bytes, int[][] ints) {
 *   int[][] r = b ? (int[][]) (Object) bytes : ints;
 *   sink(r);
 * }
 *
 * `sink` needs only a Cloneable[], which `bytes` is, but without a cast
 * ART's verifier merges byte[][] and int[][] to Object[], which is no
 * Cloneable[]. The same holds for Serializable[]. A cast stays, weakened to
 * what `sink` needs.
 */
struct CheckCastsAtMergeWithMarkerDemandTest
    : public CheckCastsAtArrayMergeTest {
  std::vector<std::string> remaining_casts_for(const char* marker) {
    auto* type = DexType::make_type(marker);
    ClassCreator creator(type);
    creator.set_super(type::java_lang_Object());
    creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    creator.set_external();
    creator.create();
    const std::string sink = std::string("LCaller;.sink:([") + marker + ")V";
    return remaining_casts(new RemoveRedundantCheckCastsPass(),
                           "LCaller;.f:(Z[[B[[I)V", R"(
      (load-param v5)
      (load-param-object v6)
      (load-param-object v7)
      (move-object v0 v7)
      (if-eqz v5 :join)
      (check-cast v6 "[[I")
      (move-result-pseudo-object v0)
      (:join)
      (invoke-static (v0) ")" + sink + R"(")
      (return-void)
    )");
  }
};

TEST_F(CheckCastsAtMergeWithMarkerDemandTest, castToCloneableArrayStays) {
  EXPECT_EQ(remaining_casts_for("Ljava/lang/Cloneable;"),
            (std::vector<std::string>{"[Ljava/lang/Cloneable;"}));
}

TEST_F(CheckCastsAtMergeWithMarkerDemandTest, castToSerializableArrayStays) {
  EXPECT_EQ(remaining_casts_for("Ljava/io/Serializable;"),
            (std::vector<std::string>{"[Ljava/io/Serializable;"}));
}
