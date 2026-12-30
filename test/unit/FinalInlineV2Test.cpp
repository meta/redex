/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexAccess.h"
#include "FinalInlineV2.h"
#include "IFieldAnalysisUtil.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "RedexTest.h"
#include "Walkers.h"

struct FinalInlineTest : public RedexTest {
 public:
  void SetUp() override {
    m_cc = std::make_unique<ClassCreator>(DexType::make_type("LFoo;"));
    m_cc->set_super(type::java_lang_Object());
  }

 protected:
  DexField* create_field_with_zero_value(const char* name,
                                         ClassCreator* class_creator,
                                         DexAccessFlags access = ACC_PUBLIC |
                                                                 ACC_STATIC) {
    auto* field = dynamic_cast<DexField*>(DexField::make_field(name));
    field->make_concrete(access,
                         DexEncodedValue::zero_for_type(field->get_type()));
    class_creator->add_field(field);
    return field;
  }

  static void run(const Scope& scope,
                  const XStoreRefs* xstores,
                  bool create_init_class_insns = false) {
    ConfigFiles conf = ConfigFiles(Json::nullValue);
    init_classes::InitClassesWithSideEffects init_classes_with_side_effects(
        scope, create_init_class_insns);
    walk::code(scope, [&](DexMethod*, IRCode& code) { code.build_cfg(); });
    int min_sdk = 0;
    constant_propagation::NullCheckMethods state;
    FinalInlinePassV2::run(scope, conf, min_sdk, init_classes_with_side_effects,
                           xstores, state);

    auto eligible_ifields =
        constant_propagation::gather_safely_inferable_ifield_candidates(scope,
                                                                        {});
    FinalInlinePassV2::run_inline_ifields(scope, conf, min_sdk,
                                          init_classes_with_side_effects,
                                          xstores, eligible_ifields, state);
    walk::code(scope, [&](DexMethod*, IRCode& code) { code.clear_cfg(); });
  }

  std::unique_ptr<ClassCreator> m_cc;
};

TEST_F(FinalInlineTest, encodeValues) {
  auto* field = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  run({cls}, /* xstores */ nullptr);

  EXPECT_EQ(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->value(), 1);
}

TEST_F(FinalInlineTest, encodeTypeValues) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  auto* cls2 = cc2.create();

  auto* field =
      create_field_with_zero_value("LFoo;.bar:Ljava/lang/Class;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const-class "LBar;")
      (move-result-pseudo-object v0)
      (sput v0 "LFoo;.bar:Ljava/lang/Class;")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_EQ(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->evtype(), DEVT_TYPE);
  EXPECT_EQ(
      dynamic_cast<DexEncodedValueType*>(field->get_static_value())->type(),
      cls2->get_type());
}

TEST_F(FinalInlineTest, encodeTypeValuesXStore) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  auto* cls2 = cc2.create();

  auto* field =
      create_field_with_zero_value("LFoo;.bar:Ljava/lang/Class;", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const-class "LBar;")
      (move-result-pseudo-object v0)
      (sput v0 "LFoo;.bar:Ljava/lang/Class;")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store1 = DexStore("classes");
  store1.add_classes({cls});
  auto store2 = DexStore("other_store");
  store2.add_classes({cls2});
  DexStoresVector stores{store1, store2};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  EXPECT_NE(cls->get_clinit(), nullptr);
  EXPECT_EQ(field->get_static_value()->evtype(), DEVT_NULL);
}

TEST_F(FinalInlineTest, fieldSetInLoop) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (:loop)
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (add-int/lit v0 v0 1)
      (sput v0 "LFoo;.bar:I")
      (const v1 10)
      (if-ne v0 v1 :loop)
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, fieldConditionallySet) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (sget "LUnknown;.field:I")
      (move-result-pseudo v0)
      (if-eqz v0 :true)
      (const v1 1)
      (sput v1 "LFoo;.bar:I")
      (:true)
      ; bar may be 0 or 1 here
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (sput v1 "LFoo;.bar:I")
      ; bar is always 1 on exit
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_EQ(assembler::to_s_expr(cls->get_clinit()->get_code()), original);
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, dominatedSget) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  // This could be further optimized to remove the sput to the field bar. This
  // test illustrates that we are being overly conservative if a field is
  // ever read in its <clinit>. In practice though this rarely occurs.
  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 1)
      (sput v0 "LFoo;.bar:I")
      (return-void)
    )
  )");

  auto original = assembler::to_s_expr(cls->get_clinit()->get_code());
  run({cls}, /* xstores */ nullptr);
  EXPECT_CODE_EQ(cls->get_clinit()->get_code(), expected.get());
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 1);
}

TEST_F(FinalInlineTest, ReplaceSgetAddInitClass) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (invoke-static () "Lunknown;.unknown:()V")
      (return-void)
     )
    )
  )"));
  auto* field = create_field_with_zero_value(
      "LBar;.bar:I", &cc2, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* cls2 = cc2.create();

  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.getbar:()I"
     (
      (sget "LBar;.bar:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores, /* create_init_class_insns */ true);

  auto expected = assembler::ircode_from_string(R"(
    (
      (init-class "LBar;")
      (const v0 0)
      (return v0)
    )
  )");
  EXPECT_EQ(cls->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(cls->get_all_methods()[0]->get_code(), expected.get());
  EXPECT_EQ(field->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, ReplaceSgetNoInitClass) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.set_super(type::java_lang_Object());
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.<clinit>:()V"
     (
      (return-void)
     )
    )
  )"));
  auto* field = create_field_with_zero_value(
      "LBar;.bar:I", &cc2, ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  auto* cls2 = cc2.create();

  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.getbar:()I"
     (
      (sget "LBar;.bar:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls, cls2});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores, /* create_init_class_insns */ true);

  auto expected = assembler::ircode_from_string(R"(
    (
      (const v0 0)
      (return v0)
    )
  )");
  EXPECT_EQ(cls->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(cls->get_all_methods()[0]->get_code(), expected.get());
  EXPECT_EQ(field->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, dominatedSgetRConst) {
  auto* field_bar = create_field_with_zero_value("LFoo;.bar:I", m_cc.get());
  auto* field_baz = create_field_with_zero_value("LFoo;.baz:I", m_cc.get());
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.bar:I")
      (sget "LFoo;.bar:I")
      (move-result-pseudo v0)
      (sput v0 "LFoo;.baz:I")
      (return-void)
     )
    )
  )"));
  auto* cls = m_cc->create();

  // Unlike with regular const instructions, we can't remove the sput to these
  // fields since they would lose their resource ID properties
  auto expected = assembler::ircode_from_string(R"(
    (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.bar:I")
      (r-const v0 2131230721)
      (sput v0 "LFoo;.baz:I")
      (return-void)
    )
  )");

  run({cls}, /* xstores */ nullptr);
  EXPECT_CODE_EQ(cls->get_clinit()->get_code(), expected.get());
  EXPECT_EQ(field_bar->get_static_value()->value(), 0);
  EXPECT_EQ(field_baz->get_static_value()->value(), 0);
}

TEST_F(FinalInlineTest, encodeRConst) {
  ClassCreator cc2(DexType::make_type("LBar;"));
  cc2.add_method(assembler::method_from_string(R"(
    (method (public static) "LBar;.go:()I"
     (
      (sget "LFoo;.app_name:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )"));
  cc2.set_super(type::java_lang_Object());
  auto* bar = cc2.create();

  create_field_with_zero_value("LFoo;.app_name:I", m_cc.get(),
                               ACC_PUBLIC | ACC_STATIC | ACC_FINAL);
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public static) "LFoo;.<clinit>:()V"
     (
      (r-const v0 2131230721)
      (sput v0 "LFoo;.app_name:I")
      (return-void)
     )
    )
  )"));
  auto* foo = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({foo, bar});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  auto expected = assembler::ircode_from_string(R"(
    (
      (r-const v0 2131230721)
      (return v0)
    )
  )");
  EXPECT_EQ(bar->get_all_methods().size(), 1);
  EXPECT_CODE_EQ(bar->get_all_methods()[0]->get_code(), expected.get());
}

TEST_F(FinalInlineTest, rConstInstanceFieldInlining) {
  // Create a class with a final instance field
  auto* field = dynamic_cast<DexField*>(DexField::make_field("LFoo;.resId:I"));
  field->make_concrete(ACC_PUBLIC | ACC_FINAL);
  m_cc->add_field(field);

  // Constructor stores an r-const value into the instance field
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (r-const v1 2131230721)
      (iput v1 v0 "LFoo;.resId:I")
      (return-void)
     )
    )
  )"));

  // Reader method that gets the field
  auto* reader = assembler::method_from_string(R"(
    (method (public static) "LFoo;.getResId:(LFoo;)I"
     (
      (load-param-object v0)
      (iget v0 "LFoo;.resId:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(reader);
  auto* cls = m_cc->create();

  auto store = DexStore("store");
  store.add_classes({cls});
  DexStoresVector stores{store};
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, true);
  run(scope, &xstores);

  // The iget should be replaced with r-const
  auto expected = assembler::ircode_from_string(R"(
    (
      (load-param-object v0)
      (r-const v0 2131230721)
      (return v0)
    )
  )");
  EXPECT_CODE_EQ(reader->get_code(), expected.get());
}

// Java:
//   class Foo implements Serializable {
//     transient final int marker;
//     Foo() { marker = 7; }
//     static int read(ObjectInputStream in) throws Exception {
//       return ((Foo) in.readObject()).marker;
//     }
//   }
// Deserialization creates a `Foo` without running its constructor and leaves
// the transient field `marker` 0, so the read must not become 7.
TEST_F(FinalInlineTest, transientFieldReadAfterDeserializationKept) {
  m_cc->add_interface(DexType::make_type("Ljava/io/Serializable;"));
  m_cc->add_field(DexField::make_field("LFoo;.marker:I")
                      ->make_concrete(ACC_FINAL | ACC_TRANSIENT));
  m_cc->add_method(assembler::method_from_string(R"(
    (method (public constructor) "LFoo;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 7)
      (iput v1 v0 "LFoo;.marker:I")
      (return-void)
     )
    )
  )"));
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LFoo;.read:(Ljava/io/ObjectInputStream;)I"
     (
      (load-param-object v0)
      (invoke-virtual (v0) "Ljava/io/ObjectInputStream;.readObject:()Ljava/lang/Object;")
      (move-result-object v0)
      (check-cast v0 "LFoo;")
      (move-result-pseudo-object v0)
      (iget v0 "LFoo;.marker:I")
      (move-result-pseudo v0)
      (return v0)
     )
    )
  )");
  m_cc->add_method(read);
  auto original = assembler::to_s_expr(read->get_code());

  run({m_cc->create()}, /* xstores */ nullptr);

  EXPECT_EQ(assembler::to_s_expr(read->get_code()), original);
}

namespace {

// Java, before inlining:
//   class M { int x; M() { x = 1; } M(boolean unused) {} }
//   class T extends M { T() { super(false); } }
//   static int read(T t) { return t.x; }
// `M(boolean)` implicitly calls `Object`'s constructor on `this`. With the
// inliner's `relaxed_init_inline` option, Redex may inline `M(boolean)` at
// any call site, not only at a `this(...)` call in another constructor of
// `M`. The caller then calls `Object`'s constructor directly. Once
// `M(boolean)` is inlined into its last caller and deleted, `M()` is the only
// constructor `M` has, but it runs for no `T`, whose `x` stays 0. `t_ctor` is
// `T`'s constructor and `extra` holds any further classes.
struct SkippedConstructorClasses {
  Scope scope;
  DexMethod* read;
};

SkippedConstructorClasses create_classes_with_skipped_constructor(
    const char* t_ctor, std::vector<DexClass*> extra = {}) {
  ClassCreator m_creator(DexType::make_type("LM;"));
  m_creator.set_super(type::java_lang_Object());
  m_creator.add_field(
      DexField::make_field("LM;.x:I")->make_concrete(ACC_PUBLIC));
  m_creator.add_method(assembler::method_from_string(R"(
    (method (public constructor) "LM;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (const v1 1)
      (iput v1 v0 "LM;.x:I")
      (return-void)
     )
    )
  )"));
  ClassCreator t_creator(DexType::make_type("LT;"));
  t_creator.set_super(DexType::make_type("LM;"));
  t_creator.add_method(assembler::method_from_string(t_ctor));
  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  auto* read = assembler::method_from_string(R"(
    (method (public static) "LUser;.read:(LT;)I"
     (
      (load-param-object v0)
      (iget v0 "LM;.x:I")
      (move-result-pseudo v1)
      (return v1)
     )
    )
  )");
  user_creator.add_method(read);
  Scope scope{m_creator.create(), t_creator.create(), user_creator.create()};
  scope.insert(scope.end(), extra.begin(), extra.end());
  return {std::move(scope), read};
}

} // namespace

// `T()` calls `Object`'s constructor directly, as left by inlining
// `M(boolean)`, so `M()` runs for no `T`.
TEST_F(FinalInlineTest,
       constructorSkippingAnAncestorConstructorBlocksInference) {
  auto [scope, read] = create_classes_with_skipped_constructor(R"(
    (method (public constructor) "LT;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)
     )
    )
  )");
  auto expected =
      assembler::ircode_from_string(assembler::to_string(read->get_code()));

  run(scope, nullptr);

  EXPECT_CODE_EQ(read->get_code(), expected.get());
}

// `make` creates a `T` and calls `Object`'s constructor on it, as left by
// inlining `T()` and then `M(boolean)` into it, so neither `T()` nor `M()` runs
// for that `T`.
TEST_F(FinalInlineTest,
       relaxedInitSkippingAnAncestorConstructorBlocksInference) {
  ClassCreator factory_creator(DexType::make_type("LFactory;"));
  factory_creator.set_super(type::java_lang_Object());
  factory_creator.add_method(assembler::method_from_string(R"(
    (method (public static) "LFactory;.make:()LT;"
     (
      (new-instance "LT;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-object v0)
     )
    )
  )"));
  auto [scope, read] = create_classes_with_skipped_constructor(
      R"(
    (method (public constructor) "LT;.<init>:()V"
     (
      (load-param-object v0)
      (invoke-direct (v0) "LM;.<init>:()V")
      (return-void)
     )
    )
  )",
      {factory_creator.create()});
  auto expected =
      assembler::ircode_from_string(assembler::to_string(read->get_code()));

  run(scope, nullptr);

  EXPECT_CODE_EQ(read->get_code(), expected.get());
}

namespace {

DexClass* create_class_with_methods(const char* type,
                                    DexType* super,
                                    const std::vector<const char*>& methods) {
  ClassCreator creator(DexType::make_type(type));
  creator.set_super(super);
  for (const auto* method : methods) {
    creator.add_method(assembler::method_from_string(method));
  }
  return creator.create();
}

} // namespace

// `B` extends `A`, and `C` and `D` extend `B`. `C()` calls `A`'s constructor
// on `this`, so no `B` constructor runs for a `C`. `make` calls `A`'s
// constructor on a new `D`, so neither `D`'s nor `B`'s constructors run for it.
// Every other constructor calls a constructor of its own class or of its
// direct superclass on `this`, and `make` also calls `A`'s constructor on a new
// `A`. These calls skip nothing.
TEST_F(FinalInlineTest, classesWithSkippedConstructors) {
  auto* a = create_class_with_methods("LA;", type::java_lang_Object(), {R"(
    (method (public constructor) "LA;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)))
  )"});
  auto* b = create_class_with_methods("LB;", a->get_type(),
                                      {R"(
    (method (public constructor) "LB;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )",
                                       R"(
    (method (public constructor) "LB;.<init>:(I)V"
     ((load-param-object v0)
      (load-param v1)
      (invoke-direct (v0) "LB;.<init>:()V")
      (return-void)))
  )"});
  auto* c = create_class_with_methods("LC;", b->get_type(), {R"(
    (method (public constructor) "LC;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )"});
  auto* d = create_class_with_methods("LD;", b->get_type(), {R"(
    (method (public constructor) "LD;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LB;.<init>:()V")
      (return-void)))
  )"});
  auto* factory =
      create_class_with_methods("LFactory;", type::java_lang_Object(), {R"(
    (method (public static) "LFactory;.make:()LD;"
     ((new-instance "LD;")
      (move-result-pseudo-object v0)
      (move-object v1 v0)
      (invoke-direct (v1) "LA;.<init>:()V")
      (new-instance "LA;")
      (move-result-pseudo-object v2)
      (invoke-direct (v2) "LA;.<init>:()V")
      (return-object v0)))
  )"});
  const Scope scope{a, b, c, d, factory};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  const auto skipped =
      constant_propagation::gather_classes_with_skipped_constructors(scope);

  EXPECT_EQ(skipped.size(), 2u);
  EXPECT_EQ(skipped.count(a->get_type()), 0u);
  EXPECT_EQ(skipped.count(b->get_type()), 1u);
  EXPECT_EQ(skipped.count(d->get_type()), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}

// A constructor call that resolves to no constructor of an ancestor skips the
// object's class and all its superclasses in scope, but never java.lang.Object,
// even when Object is defined.
TEST_F(FinalInlineTest, unresolvedConstructorCallSkipsEveryClass) {
  create_object_class();
  auto* a = create_class_with_methods("LA;", type::java_lang_Object(), {R"(
    (method (public constructor) "LA;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
      (return-void)))
  )"});
  auto* b = create_class_with_methods("LB;", a->get_type(), {R"(
    (method (public constructor) "LB;.<init>:()V"
     ((load-param-object v0)
      (invoke-direct (v0) "LA;.<init>:()V")
      (return-void)))
  )"});
  auto* factory =
      create_class_with_methods("LFactory;", type::java_lang_Object(), {R"(
    (method (public static) "LFactory;.make:()LB;"
     ((new-instance "LB;")
      (move-result-pseudo-object v0)
      (invoke-direct (v0) "LMissing;.<init>:()V")
      (return-object v0)))
  )"});
  const Scope scope{a, b, factory};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  const auto skipped =
      constant_propagation::gather_classes_with_skipped_constructors(scope);

  EXPECT_EQ(skipped.size(), 2u);
  EXPECT_EQ(skipped.count(a->get_type()), 1u);
  EXPECT_EQ(skipped.count(b->get_type()), 1u);
  walk::code(scope, [](DexMethod*, IRCode& code) { code.clear_cfg(); });
}
