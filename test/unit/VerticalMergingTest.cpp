/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <utility>

#include <gtest/gtest.h>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "TypeUtil.h"
#include "VerticalMerging.h"

namespace {

DexMethod* add_init(ClassCreator& creator,
                    const std::string& cls,
                    const std::string& super_init) {
  auto* init = DexMethod::make_method(cls + ".<init>:()V")
                   ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, false);
  init->set_code(assembler::ircode_from_string(
      "((load-param-object v0) (invoke-direct (v0) \"" + super_init +
      "\") (return-void))"));
  creator.add_method(init);
  return init;
}

size_t run_pass_on(const std::vector<DexClass*>& classes) {
  DexStore store("classes");
  store.add_classes(classes);
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  VerticalMergingPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  manager.run_passes(stores, config);
  return stores[0].get_dexen()[0].size();
}

class VerticalMergingTest : public RedexTest {};

struct ClinitClasses {
  DexClass* log;
  DexClass* parent;
  DexClass* child;
  DexClass* user;
};

DexClass* create_log_class() {
  ClassCreator log_creator(DexType::make_type("Lcom/redextest/Log;"));
  log_creator.set_access(ACC_PUBLIC);
  log_creator.set_super(type::java_lang_Object());
  log_creator.add_field(DexField::make_field("Lcom/redextest/Log;.count:I")
                            ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  return log_creator.create();
}

DexMethod* create_util_method(const std::string& cls) {
  return assembler::method_from_string("(method (public static) \"" + cls +
                                       ".util:()V\" ((return-void)))");
}

// Java, with `Child.<clinit>` given by `child_clinit` (none when empty):
//   class Log { static int count; }
//   class Parent {}
//   class Child extends Parent {
//     static int n;
//     static { ... }
//     static void util() {}
//   }
//   static Object use(boolean b) {
//     Object p = new Parent();
//     if (b) Child.util();
//     return p;
//   }
// No `Child` is ever created, so `Child` can merge into `Parent`. With
// `use(false)` the input never initializes `Child`.
ClinitClasses create_clinit_classes(const std::string& child_clinit) {
  auto* log = create_log_class();

  ClassCreator parent_creator(DexType::make_type("Lcom/redextest/Parent;"));
  parent_creator.set_access(ACC_PUBLIC);
  parent_creator.set_super(type::java_lang_Object());
  add_init(parent_creator, "Lcom/redextest/Parent;",
           "Ljava/lang/Object;.<init>:()V");
  auto* parent = parent_creator.create();

  ClassCreator child_creator(DexType::make_type("Lcom/redextest/Child;"));
  child_creator.set_access(ACC_PUBLIC);
  child_creator.set_super(parent->get_type());
  child_creator.add_field(DexField::make_field("Lcom/redextest/Child;.n:I")
                              ->make_concrete(ACC_STATIC));
  add_init(child_creator, "Lcom/redextest/Child;",
           "Lcom/redextest/Parent;.<init>:()V");
  if (!child_clinit.empty()) {
    child_creator.add_method(assembler::method_from_string(child_clinit));
  }
  child_creator.add_method(create_util_method("Lcom/redextest/Child;"));
  auto* child = child_creator.create();

  ClassCreator user_creator(DexType::make_type("Lcom/redextest/User;"));
  user_creator.set_super(type::java_lang_Object());
  user_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "Lcom/redextest/User;.use:(Z)Ljava/lang/Object;"
     (
      (load-param v0)
      (new-instance "Lcom/redextest/Parent;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Lcom/redextest/Parent;.<init>:()V")
      (if-eqz v0 :done)
      (invoke-static () "Lcom/redextest/Child;.util:()V")
      (:done)
      (return-object v1)
     )
    )
  )"));
  return {log, parent, child, user_creator.create()};
}

// Java, with `Child.<clinit>` given by `child_clinit`:
//   class Log { static int count; }
//   class Parent { static void util() {} }
//   class Child extends Parent {
//     static int n;
//     static { ... }
//   }
//   static Object use(boolean b) {
//     Parent.util();
//     return b ? new Child() : null;
//   }
// Code uses `Parent` only to call its static method and to construct a
// `Child`, so `Parent` can merge into `Child`, which would get `util`. With
// `use(false)` the input never initializes `Child`.
ClinitClasses create_parent_into_child_classes(
    const std::string& child_clinit) {
  auto* log = create_log_class();

  ClassCreator parent_creator(DexType::make_type("Lcom/redextest/Parent;"));
  parent_creator.set_access(ACC_PUBLIC);
  parent_creator.set_super(type::java_lang_Object());
  add_init(parent_creator, "Lcom/redextest/Parent;",
           "Ljava/lang/Object;.<init>:()V");
  parent_creator.add_method(create_util_method("Lcom/redextest/Parent;"));
  auto* parent = parent_creator.create();

  ClassCreator child_creator(DexType::make_type("Lcom/redextest/Child;"));
  child_creator.set_access(ACC_PUBLIC);
  child_creator.set_super(parent->get_type());
  child_creator.add_field(DexField::make_field("Lcom/redextest/Child;.n:I")
                              ->make_concrete(ACC_STATIC));
  add_init(child_creator, "Lcom/redextest/Child;",
           "Lcom/redextest/Parent;.<init>:()V");
  child_creator.add_method(assembler::method_from_string(child_clinit));
  auto* child = child_creator.create();

  ClassCreator user_creator(DexType::make_type("Lcom/redextest/User;"));
  user_creator.set_super(type::java_lang_Object());
  user_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "Lcom/redextest/User;.use:(Z)Ljava/lang/Object;"
     (
      (load-param v0)
      (invoke-static () "Lcom/redextest/Parent;.util:()V")
      (const v1 0)
      (if-eqz v0 :done)
      (new-instance "Lcom/redextest/Child;")
      (move-result-pseudo-object v1)
      (invoke-direct (v1) "Lcom/redextest/Child;.<init>:()V")
      (:done)
      (return-object v1)
     )
    )
  )"));
  return {log, parent, child, user_creator.create()};
}

constexpr const char* kChildClinitStoringOwnField = R"(
  (method (static constructor) "Lcom/redextest/Child;.<clinit>:()V"
   (
    (const v0 1)
    (sput v0 "Lcom/redextest/Child;.n:I")
    (return-void)
   )
  )
)";

constexpr const char* kChildClinitWithOutsideEffect = R"(
  (method (static constructor) "Lcom/redextest/Child;.<clinit>:()V"
   (
    (const v0 1)
    (sput v0 "Lcom/redextest/Log;.count:I")
    (return-void)
   )
  )
)";

} // namespace

// `static { n = 1; }`: the static initializer only stores to a field of its own
// class, which moves into `Parent` with it. Running it when `Parent`
// initializes changes only when it runs.
TEST_F(VerticalMergingTest, mergesSubclassWhoseClinitOnlyStoresItsOwnFields) {
  auto classes = create_clinit_classes(kChildClinitStoringOwnField);

  EXPECT_EQ(
      run_pass_on({classes.log, classes.parent, classes.child, classes.user}),
      3);
  EXPECT_NE(classes.parent->get_clinit(), nullptr);
}

// `static { Log.count = 1; }`: moving the static initializer into `Parent`
// would make `new Parent()` set `Log.count` to 1 on `use(false)`, where the
// input never initializes `Child` and `Log.count` stays 0. No initialization
// order of the input shows that state.
TEST_F(VerticalMergingTest, keepsSubclassWhoseClinitHasOutsideEffect) {
  auto classes = create_clinit_classes(kChildClinitWithOutsideEffect);

  EXPECT_EQ(
      run_pass_on({classes.log, classes.parent, classes.child, classes.user}),
      4);
  EXPECT_EQ(classes.parent->get_clinit(), nullptr);
  EXPECT_EQ(classes.child->get_super_class(), classes.parent->get_type());
}

// `Parent` alone has a static initializer, `static { Log.count = 1; }`, and
// merging `Child` into `Parent` moves none: whenever the input initializes
// `Child`, it has initialized `Parent` first, so the merge runs no initializer
// on a run where the input does not.
TEST_F(VerticalMergingTest,
       mergesSubclassWhenOnlySuperclassClinitHasOutsideEffect) {
  auto classes = create_clinit_classes("");
  classes.parent->add_method(assembler::method_from_string(R"(
    (method (static constructor) "Lcom/redextest/Parent;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "Lcom/redextest/Log;.count:I")
      (return-void)
     )
    )
  )"));

  EXPECT_EQ(
      run_pass_on({classes.log, classes.parent, classes.child, classes.user}),
      3);
  EXPECT_NE(classes.parent->get_clinit(), nullptr);
}

// `static { n = 1; }`: merging `Parent` into `Child` makes `use(false)`
// initialize `Child`, whose static initializer only stores to a field of its
// own class, so only when it runs changes.
TEST_F(VerticalMergingTest,
       mergesSuperclassIntoSubclassWhoseClinitOnlyStoresItsOwnFields) {
  auto classes = create_parent_into_child_classes(kChildClinitStoringOwnField);

  EXPECT_EQ(
      run_pass_on({classes.log, classes.parent, classes.child, classes.user}),
      3);
  EXPECT_NE(classes.child->get_clinit(), nullptr);
}

// `static { Log.count = 1; }`: merging `Parent` into `Child` would make
// `use(false)` initialize `Child` and set `Log.count` to 1, where the input
// never initializes `Child` and `Log.count` stays 0. No initialization order of
// the input shows that state.
TEST_F(VerticalMergingTest, keepsSuperclassWhenSubclassClinitHasOutsideEffect) {
  auto classes =
      create_parent_into_child_classes(kChildClinitWithOutsideEffect);

  EXPECT_EQ(
      run_pass_on({classes.log, classes.parent, classes.child, classes.user}),
      4);
  EXPECT_EQ(classes.child->get_super_class(), classes.parent->get_type());
  EXPECT_EQ(classes.parent->get_clinit(), nullptr);
}
