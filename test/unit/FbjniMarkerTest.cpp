/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <fstream>
#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexStore.h"
#include "FbjniMarker.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RemoveUnreachable.h"

class FbjniMarkerTest : public RedexTest {};

// Test individual process function
TEST_F(FbjniMarkerTest, ProcessFunctionTest) {
  FbjniMarker marker;

  // initialize classes
  auto* c1 = DexType::make_type("Ljava/lang/Object;");
  auto* c2 = DexType::make_type("LFoo1;");

  ClassCreator cc1(c1);
  cc1.create();

  ClassCreator cc2(c2);
  cc2.set_super(c1);

  auto* f1 = DexField::make_field("LFoo1;.f1:Ljava/lang/Object;")
                 ->make_concrete(ACC_PUBLIC);
  cc2.add_field(f1);

  auto* f2 = DexField::make_field("LFoo1;.f2:I")->make_concrete(ACC_PUBLIC);
  cc2.add_field(f2);

  auto* f3 = DexField::make_field("LFoo1;.f3:[I")->make_concrete(ACC_PUBLIC);
  cc2.add_field(f3);

  auto* f4 = DexField::make_field("LFoo1;.f4:[[Ljava/lang/Object;")
                 ->make_concrete(ACC_PUBLIC);
  cc2.add_field(f4);

  auto* m1 =
      DexMethod::make_method("LFoo1;.m1:()I")->make_concrete(ACC_PUBLIC, true);
  cc2.add_method(m1);

  auto* m2 = DexMethod::make_method("LFoo1;.m2:(Ljava/lang/Object;B)V")

                 ->make_concrete(ACC_PUBLIC, true);
  cc2.add_method(m2);

  auto* m3 = DexMethod::make_method("LFoo1;.m3:(Ljava/lang/Object;[J)[C")
                 ->make_concrete(ACC_PUBLIC, true);
  cc2.add_method(m3);

  auto* init1 = DexMethod::make_method("LFoo1;.<init>:()V")
                    ->make_concrete(ACC_PUBLIC, true);
  cc2.add_method(init1);

  auto* init2 = DexMethod::make_method("LFoo1;.<init>:([I)V")
                    ->make_concrete(ACC_PUBLIC, true);
  cc2.add_method(init2);

  cc2.create();

  // test process_class_path
  EXPECT_EQ(c1, marker.process_class_path("java.lang.Object"));
  EXPECT_EQ(c2, marker.process_class_path("Foo1"));

  // test process_field
  EXPECT_EQ(f1, marker.process_field(c2, "public Object f1;"));
  EXPECT_EQ(f2, marker.process_field(c2, "static final int f2;"));
  EXPECT_EQ(f3, marker.process_field(c2, "protected int[] f3;"));
  EXPECT_EQ(f4, marker.process_field(c2, "Object[][] f4;"));

  // test process_method
  EXPECT_EQ(m1, marker.process_method(c2, "int m1()"));
  EXPECT_EQ(
      m2,
      marker.process_method(
          c2, "private static void m2(Object a, byte b) throw Exception"));
  EXPECT_EQ(m3, marker.process_method(c2, "char[] m3(Object a, long[] b);"));

  // test constructor
  EXPECT_EQ(init1, marker.process_method(c2, "public Foo1()"));
  EXPECT_EQ(init2, marker.process_method(c2, "public Foo1(int[] a)"));
}

// Test in a more integrated way:
TEST_F(FbjniMarkerTest, FbjniJsonIntegTest) {
  // make type
  auto* obj = DexType::make_type("Ljava/lang/Object;");
  auto cc0 = ClassCreator(obj);
  cc0.create();

  auto* crash_log = DexType::make_type(
      "Lcom/facebook/common/dextricks/DalvikInternals$CrashLogParameters;");
  ClassCreator cc1(crash_log);
  cc1.set_super(obj);
  auto* m = DexMethod::make_method(
                "Lcom/facebook/common/dextricks/"
                "DalvikInternals$CrashLogParameters;.getInstacrashInterval:()I")
                ->make_concrete(ACC_PUBLIC, true);
  cc1.add_method(m);
  cc1.create();

  auto* adapter = DexType::make_type(
      "Lcom/facebook/livemaps/lens/data/parsing/model/RoomModelAdapter;");
  ClassCreator cc2(adapter);
  cc2.set_super(obj);
  auto* f = DexField::make_field(
                "Lcom/facebook/livemaps/lens/data/parsing/model/"
                "RoomModelAdapter;.longitude:D")
                ->make_concrete(ACC_PUBLIC);
  cc2.add_field(f);
  cc2.create();

  auto* exception = DexType::make_type("Ljava/lang/NullPointerException;");
  ClassCreator cc3(exception);
  cc3.set_super(obj);
  cc3.create();

  auto* c1 = type_class(crash_log);
  ASSERT_NE(nullptr, c1);

  auto* c2 = type_class(adapter);
  ASSERT_NE(nullptr, c2);

  auto* c3 = type_class(exception);
  ASSERT_NE(nullptr, c3);

  // can rename before calling marker
  EXPECT_TRUE(c1->rstate.can_rename());
  EXPECT_TRUE(c2->rstate.can_rename());
  EXPECT_TRUE(c3->rstate.can_rename());
  EXPECT_TRUE(f->rstate.can_rename());
  EXPECT_TRUE(m->rstate.can_rename());

  // read json file and call marker
  std::vector<std::string> json_files;
  json_files.push_back(get_env("test_fbjni_json"));
  mark_native_classes_from_fbjni_configs(json_files);

  // test mark successfully
  EXPECT_FALSE(c1->rstate.can_rename());
  EXPECT_FALSE(c2->rstate.can_rename());
  EXPECT_FALSE(c3->rstate.can_rename());
  EXPECT_FALSE(f->rstate.can_rename());
  EXPECT_FALSE(m->rstate.can_rename());
}

// An fbjni JSON entry lists what native code reaches through JNI: the class
// (FindClass), its fields and methods (GetFieldID, GetMethodID) and the
// exceptions it throws. Throwing an exception with a message calls its String
// constructor, or that of its nearest superclass when the exception declares
// none. Nothing in the DEX refers to any of them here, so only the entry keeps
// them; if RemoveUnreachablePass deleted one, the JNI lookup would fail at
// runtime. The entry keeps no other constructor, so the pass deletes the
// (Throwable) one. App builds run the pass with relaxed_keep_class_members,
// which keeps a member only while its class is kept or dynamically
// referenced, so the check runs with and without it.
static void check_listed_entities_survive(bool relaxed_keep_class_members) {
  ClassCreator bar_creator(DexType::make_type("Lcom/foo/Bar;"));
  bar_creator.set_super(type::java_lang_Object());
  auto* count =
      DexField::make_field("Lcom/foo/Bar;.count:I")->make_concrete(ACC_PUBLIC);
  bar_creator.add_field(count);
  auto* callback =
      DexMethod::make_method("Lcom/foo/Bar;.callback:()V")
          ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                          assembler::ircode_from_string("((return-void))"),
                          /* is_virtual */ false);
  bar_creator.add_method(callback);
  auto* on_event = DexMethod::make_method("Lcom/foo/Bar;.onEvent:()V")
                       ->make_concrete(ACC_PUBLIC,
                                       assembler::ircode_from_string(
                                           "((load-param-object v0) "
                                           "(return-void))"),
                                       /* is_virtual */ true);
  bar_creator.add_method(on_event);
  auto* bar = bar_creator.create();

  ClassCreator exception_creator(DexType::make_type("Lcom/foo/BarException;"));
  exception_creator.set_super(type::java_lang_Throwable());
  auto* message_ctor =
      DexMethod::make_method(
          "Lcom/foo/BarException;.<init>:(Ljava/lang/String;)V")
          ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                          assembler::ircode_from_string(R"((
                (load-param-object v0)
                (load-param-object v1)
                (invoke-direct (v0 v1)
                  "Ljava/lang/Throwable;.<init>:(Ljava/lang/String;)V")
                (return-void)
              ))"),
                          /* is_virtual */ false);
  exception_creator.add_method(message_ctor);
  auto* cause_ctor =
      DexMethod::make_method(
          "Lcom/foo/BarException;.<init>:(Ljava/lang/Throwable;)V")
          ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                          assembler::ircode_from_string(R"((
                (load-param-object v0)
                (load-param-object v1)
                (invoke-direct (v0 v1)
                  "Ljava/lang/Throwable;.<init>:(Ljava/lang/Throwable;)V")
                (return-void)
              ))"),
                          /* is_virtual */ false);
  exception_creator.add_method(cause_ctor);
  auto* exception = exception_creator.create();

  ClassCreator base_creator(DexType::make_type("Lcom/foo/BazBaseException;"));
  base_creator.set_super(type::java_lang_Throwable());
  auto* base_message_ctor =
      DexMethod::make_method(
          "Lcom/foo/BazBaseException;.<init>:(Ljava/lang/String;)V")
          ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                          assembler::ircode_from_string(R"((
                (load-param-object v0)
                (load-param-object v1)
                (invoke-direct (v0 v1)
                  "Ljava/lang/Throwable;.<init>:(Ljava/lang/String;)V")
                (return-void)
              ))"),
                          /* is_virtual */ false);
  base_creator.add_method(base_message_ctor);
  auto* base_exception = base_creator.create();

  ClassCreator baz_creator(DexType::make_type("Lcom/foo/BazException;"));
  baz_creator.set_super(base_exception->get_type());
  auto* baz_exception = baz_creator.create();

  auto tmp_dir = redex::make_tmp_dir("FbjniMarkerTest%%%%%%%%");
  const auto json_file = tmp_dir.path + "/fbjni.json";
  {
    std::ofstream json(json_file);
    json << R"json([{
      "class_path": "com.foo.Bar",
      "fields": ["public int count"],
      "methods": ["public static void callback()", "public void onEvent()"],
      "exceptions": ["com.foo.BarException", "com.foo.BazException"]
    }])json";
  }
  mark_native_classes_from_fbjni_configs({json_file});

  Json::Value json(Json::objectValue);
  json["redex"]["passes"].append("RemoveUnreachablePass");
  json["RemoveUnreachablePass"]["relaxed_keep_class_members"] =
      relaxed_keep_class_members;
  ConfigFiles config(json);
  config.parse_global_config();
  RemoveUnreachablePass pass;
  PassManager manager({&pass}, config);
  config.set_outdir(tmp_dir.path);
  DexStore store("classes");
  store.add_classes({bar, exception, base_exception, baz_exception});
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  manager.run_passes(stores, config);

  const auto& classes = stores.front().get_dexen().front();
  auto contains = [](const auto& members, const auto* member) {
    return std::find(members.begin(), members.end(), member) != members.end();
  };
  EXPECT_TRUE(contains(classes, bar));
  EXPECT_TRUE(contains(classes, exception));
  EXPECT_TRUE(contains(bar->get_ifields(), count));
  EXPECT_TRUE(contains(bar->get_dmethods(), callback));
  EXPECT_TRUE(contains(bar->get_vmethods(), on_event));
  EXPECT_TRUE(contains(exception->get_dmethods(), message_ctor));
  EXPECT_FALSE(contains(exception->get_dmethods(), cause_ctor));
  EXPECT_TRUE(contains(classes, baz_exception));
  EXPECT_TRUE(contains(base_exception->get_dmethods(), base_message_ctor));
}

TEST_F(FbjniMarkerTest, ListedEntitiesSurviveRemoveUnreachable) {
  check_listed_entities_survive(/* relaxed_keep_class_members */ false);
}

TEST_F(FbjniMarkerTest, ListedEntitiesSurviveRelaxedRemoveUnreachable) {
  check_listed_entities_survive(/* relaxed_keep_class_members */ true);
}

// `com.a.Callback` and `com.b.Callback` are both listed, so the simple name
// `Callback` in a declaration does not say which of them it means.
TEST_F(FbjniMarkerTest, AmbiguousSimpleNameIsRejected) {
  FbjniMarker marker;

  auto* obj = DexType::make_type("Ljava/lang/Object;");
  ClassCreator cc_obj(obj);
  cc_obj.create();

  auto* a_callback = DexType::make_type("Lcom/a/Callback;");
  ClassCreator cc_a(a_callback);
  cc_a.set_super(obj);
  cc_a.create();

  auto* b_callback = DexType::make_type("Lcom/b/Callback;");
  ClassCreator cc_b(b_callback);
  cc_b.set_super(obj);
  cc_b.create();

  auto* host = DexType::make_type("LHost;");
  ClassCreator cc_host(host);
  cc_host.set_super(obj);
  cc_host.add_method(
      DexMethod::make_method("LHost;.onEvent:(Lcom/a/Callback;)V")
          ->make_concrete(ACC_PUBLIC, true));
  cc_host.add_method(
      DexMethod::make_method("LHost;.onEvent:(Lcom/b/Callback;)V")
          ->make_concrete(ACC_PUBLIC, true));
  cc_host.create();

  marker.process_class_path("com.a.Callback");
  marker.process_class_path("com.b.Callback");
  marker.process_class_path("Host");

  EXPECT_THAT([&] { marker.process_method(host, "void onEvent(Callback c)"); },
              ::testing::ThrowsMessage<RedexException>(::testing::HasSubstr(
                  "Type Callback is ambiguous: it is the simple name of "
                  "Lcom/a/Callback;, Lcom/b/Callback;")));
}
