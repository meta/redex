/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <memory>
#include <string>

#include <json/value.h>

#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "IRList.h"
#include "IROpcode.h"
#include "RedexTest.h"

#include "DexUtil.h"
#include "TypeAnalysisAwareRemoveUnreachable.h"

class TypeAnalysisRemoveUnreachableTest : public RedexIntegrationTest {
  void SetUp() override {
    create_object_class();
    auto* cls = type_class(type::java_lang_Object());
    // To make the assertion in reachability analysis happy
    cls->set_external();
  }
};

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest1) {
  // I and Sub are both used within testMethod(), while Super is not
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest1();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LBase1;"));
  ASSERT_TRUE(find_class(*classes, "LSub1;"));
  ASSERT_FALSE(find_class(*classes, "LSubSub1;"));
  ASSERT_TRUE(find_vmethod(*classes, "LBase1;", "I", "foo", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LSub1;", "I", "foo", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest2) {
  // I and Sub are both used within testMethod(), while Super is not
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest2();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LIntf1;"));
  ASSERT_TRUE(find_class(*classes, "LImpl1;"));
  ASSERT_TRUE(find_class(*classes, "LImpl2;"));
  ASSERT_TRUE(find_vmethod(*classes, "LIntf1;", "I", "bar", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LImpl1;", "I", "bar", {}));
  ASSERT_FALSE(find_vmethod(*classes, "LImpl2;", "I", "bar", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest3) {
  // Just because an instance of a class is being created, doesn't mean that all
  // of its methods must become vmethod targets; this is due the ability to
  // track exact vmethod targets
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest3();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LBase1;"));
  ASSERT_TRUE(find_class(*classes, "LSub1;"));
  ASSERT_TRUE(find_class(*classes, "LSubSub1;"));
  ASSERT_TRUE(find_vmethod(*classes, "LBase1;", "I", "foo", {}));
  ASSERT_TRUE(find_vmethod(*classes, "LSub1;", "I", "foo", {}));
  ASSERT_FALSE(find_vmethod(*classes, "LSubSub1;", "I", "foo", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest4) {
  // We need to make sure that all directly instantiable classes somehow
  // override all inherited abstract methods.
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest4();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LBase4;"));
  auto* intermediate_cls = find_class(*classes, "LIntermediate4;");
  ASSERT_TRUE(intermediate_cls);
  ASSERT_TRUE(find_class(*classes, "LSub4;"));
  ASSERT_TRUE(find_vmethod(*classes, "LBase4;", "V", "foo", {}));
  auto* intermediate_foo =
      find_vmethod(*classes, "LIntermediate4;", "V", "foo", {});
  ASSERT_TRUE(intermediate_foo);
  ASSERT_TRUE(find_vmethod(*classes, "LSub4;", "V", "foo", {}));
  ASSERT_TRUE(!is_abstract(intermediate_cls));
  ASSERT_TRUE(!is_abstract(intermediate_foo));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest5) {
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest5();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  Json::Value config(Json::objectValue);
  config["redex"] = Json::objectValue;
  config["redex"]["passes"] = Json::arrayValue;
  config["redex"]["passes"].append("GlobalTypeAnalysisPass");
  config["redex"]["passes"].append("TypeAnalysisAwareRemoveUnreachablePass");
  config["GlobalTypeAnalysisPass"] = Json::objectValue;
  config["TypeAnalysisAwareRemoveUnreachablePass"] = Json::objectValue;
  config["TypeAnalysisAwareRemoveUnreachablePass"]
        ["prune_uncallable_instance_method_bodies"] = true;
  config["TypeAnalysisAwareRemoveUnreachablePass"]
        ["prune_uninstantiable_insns"] = true;

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config), config);
  ASSERT_TRUE(find_class(*classes, "LBase5;"));
  ASSERT_TRUE(find_class(*classes, "LSub5;"));
  ASSERT_TRUE(find_vmethod(*classes, "LSub5;", "V", "foo", {}));
  auto* base_foo = find_vmethod(*classes, "LBase5;", "V", "foo", {});
  ASSERT_TRUE(base_foo);
  auto ii = InstructionIterable(base_foo->get_code());
  ASSERT_TRUE(std::any_of(ii.begin(), ii.end(), [](const MethodItemEntry& mie) {
    return opcode::is_throw(mie.insn->opcode());
  }));
  ASSERT_FALSE(find_class(*classes, "LDead;"));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest6) {
  // A default method that an invoke-virtual runs stays:
  //   interface Greeter6 { default int greet() { return 6; } }
  //   class Base6 implements Greeter6 {}
  //   class Sub6 extends Base6 {}
  //   class Test6 { public int test6() { Base6 b = new Sub6(); return
  //   b.greet(); } }
  ClassCreator greeter_creator(DexType::make_type("LGreeter6;"));
  greeter_creator.set_super(type::java_lang_Object());
  greeter_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  greeter_creator.add_method(
      DexMethod::make_method("LGreeter6;.greet:()I")
          ->make_concrete(ACC_PUBLIC, assembler::ircode_from_string(R"(
            ((load-param-object v0) (const v1 6) (return v1))
          )"),
                          /* is_virtual */ true));
  ClassCreator base_creator(DexType::make_type("LBase6;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_interface(DexType::make_type("LGreeter6;"));
  base_creator.add_method(DexMethod::make_method("LBase6;.<init>:()V")
                              ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                                              assembler::ircode_from_string(R"(
            ((load-param-object v0)
             (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
             (return-void))
          )"),
                                              /* is_virtual */ false));
  ClassCreator sub_creator(DexType::make_type("LSub6;"));
  sub_creator.set_super(DexType::make_type("LBase6;"));
  sub_creator.add_method(DexMethod::make_method("LSub6;.<init>:()V")
                             ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                                             assembler::ircode_from_string(R"(
            ((load-param-object v0)
             (invoke-direct (v0) "LBase6;.<init>:()V")
             (return-void))
          )"),
                                             /* is_virtual */ false));
  ClassCreator test_creator(DexType::make_type("LTest6;"));
  test_creator.set_super(type::java_lang_Object());
  test_creator.set_access(ACC_PUBLIC);
  test_creator.add_method(DexMethod::make_method("LTest6;.test6:()I")
                              ->make_concrete(ACC_PUBLIC,
                                              assembler::ircode_from_string(R"(
            ((load-param-object v0)
             (new-instance "LSub6;")
             (move-result-pseudo-object v1)
             (invoke-direct (v1) "LSub6;.<init>:()V")
             (invoke-virtual (v1) "LBase6;.greet:()I")
             (move-result v2)
             (return v2))
          )"),
                                              /* is_virtual */ true));
  auto& dex = stores[0].get_dexen()[0];
  for (auto* cls : {greeter_creator.create(), base_creator.create(),
                    sub_creator.create(), test_creator.create()}) {
    dex.push_back(cls);
  }

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class Test6 {
      public int test6();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LSub6;"));
  ASSERT_TRUE(find_vmethod(*classes, "LGreeter6;", "I", "greet", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest, TypeAnalysisRMUTest7) {
  // A call whose exact receiver type does not implement the interface method
  // it resolves to throws an AbstractMethodError; the method stays:
  //   interface Greeter7 { int greet(); }
  //   class Base7 implements Greeter7 {}  // separately compiled
  //   class Test7 { public int test7() { return new Base7().greet(); } }
  ClassCreator greeter_creator(DexType::make_type("LGreeter7;"));
  greeter_creator.set_super(type::java_lang_Object());
  greeter_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  greeter_creator.add_method(
      DexMethod::make_method("LGreeter7;.greet:()I")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  ClassCreator base_creator(DexType::make_type("LBase7;"));
  base_creator.set_super(type::java_lang_Object());
  base_creator.add_interface(DexType::make_type("LGreeter7;"));
  base_creator.add_method(DexMethod::make_method("LBase7;.<init>:()V")
                              ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                                              assembler::ircode_from_string(R"(
            ((load-param-object v0)
             (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
             (return-void))
          )"),
                                              /* is_virtual */ false));
  ClassCreator test_creator(DexType::make_type("LTest7;"));
  test_creator.set_super(type::java_lang_Object());
  test_creator.set_access(ACC_PUBLIC);
  test_creator.add_method(DexMethod::make_method("LTest7;.test7:()I")
                              ->make_concrete(ACC_PUBLIC,
                                              assembler::ircode_from_string(R"(
            ((load-param-object v0)
             (new-instance "LBase7;")
             (move-result-pseudo-object v1)
             (invoke-direct (v1) "LBase7;.<init>:()V")
             (invoke-virtual (v1) "LBase7;.greet:()I")
             (move-result v2)
             (return v2))
          )"),
                                              /* is_virtual */ true));
  auto& dex = stores[0].get_dexen()[0];
  for (auto* cls : {greeter_creator.create(), base_creator.create(),
                    test_creator.create()}) {
    dex.push_back(cls);
  }

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class Test7 {
      public int test7();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LBase7;"));
  ASSERT_TRUE(find_vmethod(*classes, "LGreeter7;", "I", "greet", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest,
       NativeOverrideKeptForInstantiableClass) {
  // Native8 is directly instantiable, so it keeps an override of the abstract
  // foo() that Base8 declares, even though nothing calls it; that override is
  // native, so it has no body to replace with a throw.
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest8();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  auto* native_cls = find_class(*classes, "LNative8;");
  ASSERT_TRUE(native_cls);
  EXPECT_FALSE(is_abstract(native_cls));
  auto* native_foo = find_vmethod(*classes, "LNative8;", "V", "foo", {});
  ASSERT_TRUE(native_foo);
  EXPECT_TRUE(is_native(native_foo));
  EXPECT_TRUE(find_vmethod(*classes, "LSub8;", "V", "foo", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest,
       NarrowsCallByLocalReceiverTypeInOptimizedMethod) {
  // callM9 calls m() only on a new A9, so no call runs B9.m(), and it is
  // removed.
  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest9();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LB9;"));
  EXPECT_TRUE(find_vmethod(*classes, "LA9;", "I", "m", {}));
  EXPECT_FALSE(find_vmethod(*classes, "LB9;", "I", "m", {}));
}

TEST_F(TypeAnalysisRemoveUnreachableTest,
       KeepsEveryOverrideACallInNoOptimizationsMethodMayRun) {
  // callM9 is marked `no_optimizations`, so its code at run time may differ
  // from what Redex sees. That code may call m() on the parameter, a B9. So
  // B9.m() stays, although the visible call runs only A9.m().
  auto* call_m = DexMethod::get_method(
                     "LTypeAnalysisRemoveUnreachableTest;.callM9:(LBase9;)I")
                     ->as_def();
  ASSERT_NE(call_m, nullptr);
  call_m->rstate.set_no_optimizations();

  const auto& dexen = stores[0].get_dexen();
  auto pg_config = process_and_get_proguard_config(dexen, R"(
    -keepclasseswithmembers public class TypeAnalysisRemoveUnreachableTest {
      public void typeAnalysisRMUTest9();
    }
  )");

  ASSERT_TRUE(pg_config->ok);
  ASSERT_EQ(pg_config->keep_rules.size(), 1);

  run_passes({{new GlobalTypeAnalysisPass(),
               new TypeAnalysisAwareRemoveUnreachablePass()}},
             std::move(pg_config));
  ASSERT_TRUE(find_class(*classes, "LB9;"));
  EXPECT_TRUE(find_vmethod(*classes, "LA9;", "I", "m", {}));
  EXPECT_TRUE(find_vmethod(*classes, "LB9;", "I", "m", {}));
}
