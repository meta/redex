/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "BaselineProfile.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexClass.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "MethodProfiles.h"
#include "NoOptimizationsMatcher.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "ScopedCFG.h"
#include "SingleImpl.h"
#include "TypeUtil.h"

class SingleImplTest : public RedexIntegrationTest {
 public:
  void SetUp() override {
    // As in an app, `java.lang.Object` resolves to an external class.
    create_object_class();
    type_class(type::java_lang_Object())->set_external();

    DexType* m_helper = DexType::get_type("Lcom/facebook/redextest/Helper;");

    auto* create_intf = assembler::method_from_string(R"(
      (method (public static) "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;"
       (
        (new-instance "Lcom/facebook/redextest/Impl;")
        (move-result-pseudo-object v0)
        (invoke-direct (v0) "Lcom/facebook/redextest/Impl;.<init>:()V")
        (return-object v0)
       )
      )
    )");

    auto* ret_intf = assembler::method_from_string(R"(
      (method (public static) "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/facebook/redextest/Intf;"
       (
        (invoke-static () "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;")
        (move-result-object v0)
        (return-object v0)
       )
      )
    )");

    type_class(m_helper)->add_method(create_intf);
    type_class(m_helper)->add_method(ret_intf);
  }
};

/**
 * If we replace an interface declared as the return type of a method with a
 * class, we want to make sure the return-object does not introduce a type
 * error. If the return-object relies on the more relaxed to-interface type
 * checking, we make sure a desired check-cast is inserted as needed.
 */
TEST_F(SingleImplTest, RemoveReturnTypeInterfaceTest) {
  auto scope = build_class_scope(stores);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  auto expected_code = assembler::ircode_from_string(R"(
    (
     (invoke-static () "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;")
     (move-result-object v0)
     (check-cast v0 "Lcom/facebook/redextest/Impl;")
     (move-result-pseudo-object v1)
     (return-object v1)
    )
  )");

  auto* ret_impl = DexMethod::get_method(
      "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/"
      "facebook/redextest/Impl;");
  EXPECT_CODE_EQ(ret_impl->as_def()->get_code(), expected_code.get());
}

TEST_F(SingleImplTest, MovedDefaultMethodKeepsProfile) {
  auto* intf = type_class(DexType::get_type("Lcom/facebook/redextest/Intf;"));
  auto* impl = type_class(DexType::get_type("Lcom/facebook/redextest/Impl;"));
  ASSERT_NE(intf, nullptr);
  ASSERT_NE(impl, nullptr);
  impl->set_access(impl->get_access() | ACC_ABSTRACT);
  auto* old_override =
      DexMethod::get_method("Lcom/facebook/redextest/Impl;.get:()I")->as_def();
  auto stale_profiles = method_profiles::MethodProfiles::initialize(
      method_profiles::COLD_START, {{old_override, {0, 0, 100, 0}}});
  impl->remove_method(old_override);
  old_override->make_non_concrete();
  auto* source =
      DexMethod::get_method("Lcom/facebook/redextest/Intf;.get:()I")->as_def();
  ASSERT_NE(source, nullptr);
  source->set_access(ACC_PUBLIC);
  source->set_code(assembler::ircode_from_string(
      "((load-param-object v0) (const v1 42) (return v1))"));
  auto* create_intf =
      DexMethod::get_method(
          "Lcom/facebook/redextest/Helper;.createIntf:()Ljava/lang/Object;")
          ->as_def();
  create_intf->set_code(
      assembler::ircode_from_string("((const v0 0) (return-object v0))"));
  ClassCreator child(DexType::make_type("Lcom/facebook/redextest/ChildImpl;"));
  child.set_super(impl->get_type());
  child.set_access(ACC_PUBLIC);
  stores.front().get_dexen().front().push_back(child.create());
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "Lcom/facebook/redextest/Helper;.call:(Lcom/facebook/redextest/Intf;)I"
      ((load-param-object v0)
       (invoke-interface (v0) "Lcom/facebook/redextest/Intf;.get:()I")
       (move-result v1)
       (return v1))))");
  type_class(caller->get_class())->add_method(caller);
  Json::Value config_json;
  config_json["redex"]["passes"].append("SingleImplPass");
  ConfigFiles config(config_json);
  config.parse_global_config();
  config.get_method_profiles() = std::move(stale_profiles);
  config.get_method_profiles().set_method_stats(method_profiles::COLD_START,
                                                source, {100, 20, 50, 0});
  baseline_profiles::BaselineProfileConfig profile_config;
  profile_config.interaction_configs[method_profiles::COLD_START] = {};
  baseline_profiles::BaselineProfileConfigMap profile_configs{
      {"default", profile_config}};
  auto before = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), profile_configs, config.get_method_profiles(),
      /* coldstart_classes */ {},
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false));
  ASSERT_TRUE(baseline_profiles::dex2oat_compiles(
      before, source,
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false)));
  SingleImplPass pass;
  PassManager manager({&pass}, config);
  manager.run_passes(stores, config);
  auto* target_ref =
      DexMethod::get_method("Lcom/facebook/redextest/Impl;.get:()I");
  ASSERT_NE(target_ref, nullptr);
  ASSERT_TRUE(target_ref->is_def());
  auto* target = target_ref->as_def();
  ASSERT_NE(target, source);
  ASSERT_EQ(target, old_override);
  auto after = baseline_profiles::get_default_baseline_profile(
      build_class_scope(stores), profile_configs, config.get_method_profiles(),
      /* coldstart_classes */ {},
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false));
  EXPECT_TRUE(baseline_profiles::dex2oat_compiles(
      after, target,
      baseline_profiles::get_dex2oat_model(config,
                                           /* registers_allocated */ false)));
}

TEST_F(SingleImplTest, KeepsOverloadsOfDefaultMethods) {
  for (const auto* signature :
       {"Lcom/facebook/redextest/Printer;.print:(Lcom/facebook/redextest/"
        "GreetingImpl;)Ljava/lang/String;",
        "Lcom/facebook/redextest/Sender;.send:(Lcom/facebook/redextest/"
        "Message;)Ljava/lang/String;"}) {
    auto* default_method = assembler::method_from_string(
        std::string("(method (public) \"") + signature + R"(" (
          (load-param-object v1)
          (load-param-object v2)
          (const-string "default")
          (move-result-pseudo-object v0)
          (return-object v0)
        )))");
    type_class(default_method->get_class())->add_method(default_method);
  }

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  auto is_def = [](const char* signature) {
    auto* method = DexMethod::get_method(signature);
    return method != nullptr && method->is_def();
  };
  // `ConsolePrinter.print(GreetingImpl)` would override the default method
  // `Printer.print(GreetingImpl)`.
  EXPECT_TRUE(
      is_def("Lcom/facebook/redextest/ConsolePrinter;.print:(Lcom/facebook/"
             "redextest/Greeting;)Ljava/lang/String;"));
  // `EmailSender.send(MessageImpl)` would override the default method
  // `Sender.send(MessageImpl)`.
  EXPECT_TRUE(
      is_def("Lcom/facebook/redextest/Sender;.send:(Lcom/facebook/redextest/"
             "Message;)Ljava/lang/String;"));
}

namespace {

void attach_annotations(DexClass* cls,
                        std::vector<std::unique_ptr<DexAnnotation>> annos) {
  auto set = std::make_unique<DexAnnotationSet>();
  for (auto& anno : annos) {
    set->add_annotation(std::move(anno));
  }
  always_assert(cls->attach_annotation_set(std::move(set)));
}

std::unique_ptr<DexAnnotation> make_system_annotation(
    const char* type, std::unique_ptr<DexEncodedValue> value) {
  auto anno =
      std::make_unique<DexAnnotation>(DexType::make_type(type), DAV_SYSTEM);
  anno->add_element("value", std::move(value));
  return anno;
}

std::unique_ptr<DexAnnotation> make_enclosing_class(DexType* outer) {
  return make_system_annotation("Ldalvik/annotation/EnclosingClass;",
                                std::make_unique<DexEncodedValueType>(outer));
}

std::unique_ptr<DexAnnotation> make_inner_class(const char* name) {
  return make_system_annotation(
      "Ldalvik/annotation/InnerClass;",
      std::make_unique<DexEncodedValueString>(DexString::make_string(name)));
}

const DexAnnotation* find_annotation(const DexClass* cls, const char* type) {
  if (cls->get_anno_set() == nullptr) {
    return nullptr;
  }
  for (const auto& anno : cls->get_anno_set()->get_annotations()) {
    if (anno->type() == DexType::get_type(type)) {
      return anno.get();
    }
  }
  return nullptr;
}

std::vector<std::string> annotation_names(const DexClass* cls) {
  std::vector<std::string> names;
  if (cls->get_anno_set() != nullptr) {
    for (const auto& anno : cls->get_anno_set()->get_annotations()) {
      names.push_back(show(anno.get()));
    }
  }
  return names;
}

} // namespace

// Java: `interface Intf { class Impl implements Intf { ... } }`. `Impl` takes
// the place of the top-level `Intf`, so it becomes a top-level class instead
// of enclosing itself.
// Exercises L09: Impl loses its nesting annotations.
TEST_F(SingleImplTest, ImplDeclaredInTopLevelInterfaceBecomesTopLevel) {
  auto* intf = type_class(DexType::get_type("Lcom/facebook/redextest/Intf;"));
  auto* impl = type_class(DexType::get_type("Lcom/facebook/redextest/Impl;"));
  std::vector<std::unique_ptr<DexAnnotation>> impl_annos;
  impl_annos.push_back(make_enclosing_class(intf->get_type()));
  impl_annos.push_back(make_inner_class("Impl"));
  attach_annotations(impl, std::move(impl_annos));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(impl->get_interfaces()->empty());
  EXPECT_EQ(impl->get_anno_set(), nullptr);
}

// Java: `class Helper { interface Intf { class Impl implements Intf { ... } }
// }`. `Impl` takes the place of `Intf` as a member class of `Helper`.
TEST_F(SingleImplTest, ImplDeclaredInNestedInterfaceTakesItsPlace) {
  auto* intf = type_class(DexType::get_type("Lcom/facebook/redextest/Intf;"));
  auto* impl = type_class(DexType::get_type("Lcom/facebook/redextest/Impl;"));
  auto* helper = DexType::get_type("Lcom/facebook/redextest/Helper;");
  std::vector<std::unique_ptr<DexAnnotation>> intf_annos;
  intf_annos.push_back(make_enclosing_class(helper));
  intf_annos.push_back(make_inner_class("Intf"));
  attach_annotations(intf, std::move(intf_annos));
  std::vector<std::unique_ptr<DexAnnotation>> impl_annos;
  impl_annos.push_back(make_enclosing_class(intf->get_type()));
  impl_annos.push_back(make_inner_class("Impl"));
  attach_annotations(impl, std::move(impl_annos));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(impl->get_interfaces()->empty());
  auto names = annotation_names(impl);
  std::sort(names.begin(), names.end());
  std::vector<std::string> expected{show(make_enclosing_class(helper).get()),
                                    show(make_inner_class("Impl").get())};
  std::sort(expected.begin(), expected.end());
  EXPECT_EQ(names, expected);
}

// `R` takes the place of `P`, the outermost interface that declares it, so it
// becomes a top-level class.
TEST_F(SingleImplTest, ImplDeclaredInTwoOfItsInterfacesBecomesTopLevel) {
  auto* r = type_class(DexType::get_type("Lcom/facebook/redextest/P$Q$R;"));
  ASSERT_NE(r, nullptr);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(r->get_interfaces()->empty());
  EXPECT_EQ(find_annotation(r, "Ldalvik/annotation/EnclosingClass;"), nullptr);
  EXPECT_EQ(find_annotation(r, "Ldalvik/annotation/InnerClass;"), nullptr);
}

// As above, with the two interfaces removed in different rounds: `Impl` takes
// the place of `AOuter` in the first round and is no longer declared inside
// `ZInner` when the second round removes it.
TEST_F(SingleImplTest,
       ImplDeclaredInInterfacesRemovedInTwoRoundsBecomesTopLevel) {
  auto* impl = type_class(
      DexType::get_type("Lcom/facebook/redextest/AOuter$ZInner$Impl;"));
  ASSERT_NE(impl, nullptr);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(impl->get_interfaces()->empty());
  EXPECT_EQ(find_annotation(impl, "Ldalvik/annotation/EnclosingClass;"),
            nullptr);
  EXPECT_EQ(find_annotation(impl, "Ldalvik/annotation/InnerClass;"), nullptr);
}

// `Impl3` takes the place of `Deep` at the top level instead of being
// enclosed by `Middle`, which `Impl3` would enclose in turn.
TEST_F(SingleImplTest, ImplDeclaredInClassInsideInterfaceBecomesTopLevel) {
  auto* impl = type_class(
      DexType::get_type("Lcom/facebook/redextest/Deep$Middle$Impl3;"));
  ASSERT_NE(impl, nullptr);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(impl->get_interfaces()->empty());
  EXPECT_EQ(find_annotation(impl, "Ldalvik/annotation/EnclosingClass;"),
            nullptr);
}

// `Intf` stands for a local interface declared in `Helper.retIntf()`, which
// declares `Impl`. `Impl` takes the place of `Intf` in `retIntf()`.
TEST_F(SingleImplTest, ImplDeclaredInLocalInterfaceTakesItsPlace) {
  auto* intf = type_class(DexType::get_type("Lcom/facebook/redextest/Intf;"));
  auto* impl = type_class(DexType::get_type("Lcom/facebook/redextest/Impl;"));
  auto* ret_intf = DexMethod::get_method(
      "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/facebook/redextest/"
      "Intf;");
  ASSERT_NE(ret_intf, nullptr);
  std::vector<std::unique_ptr<DexAnnotation>> intf_annos;
  intf_annos.push_back(make_system_annotation(
      "Ldalvik/annotation/EnclosingMethod;",
      std::make_unique<DexEncodedValueMethod>(ret_intf)));
  intf_annos.push_back(make_inner_class("Intf"));
  attach_annotations(intf, std::move(intf_annos));
  std::vector<std::unique_ptr<DexAnnotation>> impl_annos;
  impl_annos.push_back(make_enclosing_class(intf->get_type()));
  impl_annos.push_back(make_inner_class("Impl"));
  attach_annotations(impl, std::move(impl_annos));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  ASSERT_TRUE(impl->get_interfaces()->empty());
  EXPECT_EQ(find_annotation(impl, "Ldalvik/annotation/EnclosingClass;"),
            nullptr);
  const auto* enclosing_method =
      find_annotation(impl, "Ldalvik/annotation/EnclosingMethod;");
  ASSERT_NE(enclosing_method, nullptr);
  EXPECT_EQ(show(enclosing_method->anno_elems().front().encoded_value.get()),
            show(std::make_unique<DexEncodedValueMethod>(
                     DexMethod::get_method(
                         "Lcom/facebook/redextest/Helper;.retIntf:()Lcom/"
                         "facebook/redextest/Impl;"))
                     .get()));
  EXPECT_NE(find_annotation(impl, "Ldalvik/annotation/InnerClass;"), nullptr);
}

/*
 * SingleImplPass removes casts with the analysis of
 * RemoveRedundantCheckCastsPass, which keeps a cast whose result ART's
 * verifier merges with other values where a merge can lose a bound
 * (type::merge_can_lose_array_bound), here for arrays of an interface Two
 * with two implementations:
 *
 *   static Two[] merge(Intf i, boolean b, Two[] x, Two[] y) {
 *     i.get();
 *     Two[] r = y;
 *     if (b) r = (Two[]) x;
 *     return r;
 *   }
 */
TEST_F(SingleImplTest, CastOfArrayMergedInRewrittenMethodStays) {
  auto* two = DexType::make_type("Lcom/facebook/redextest/Two;");
  ClassCreator two_creator(two);
  two_creator.set_super(type::java_lang_Object());
  two_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  std::vector<DexClass*> classes{two_creator.create()};
  for (const auto* name :
       {"Lcom/facebook/redextest/TwoA;", "Lcom/facebook/redextest/TwoB;"}) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    creator.add_interface(two);
    classes.push_back(creator.create());
  }
  for (auto* cls : classes) {
    stores.front().get_dexen().front().push_back(cls);
  }
  auto* merge = assembler::method_from_string(R"(
    (method (public static) "Lcom/facebook/redextest/Helper;.merge:(Lcom/facebook/redextest/Intf;Z[Lcom/facebook/redextest/Two;[Lcom/facebook/redextest/Two;)[Lcom/facebook/redextest/Two;"
     (
      (load-param-object v0)
      (load-param v1)
      (load-param-object v2)
      (load-param-object v3)
      (invoke-interface (v0) "Lcom/facebook/redextest/Intf;.get:()I")
      (move-object v4 v3)
      (if-eqz v1 :join)
      (check-cast v2 "[Lcom/facebook/redextest/Two;")
      (move-result-pseudo-object v4)
      (:join)
      (return-object v4)
     )
    )
  )");
  type_class(DexType::get_type("Lcom/facebook/redextest/Helper;"))
      ->add_method(merge);

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  auto* rewritten = DexMethod::get_method(
                        "Lcom/facebook/redextest/Helper;.merge:(Lcom/facebook/"
                        "redextest/Impl;Z[Lcom/facebook/redextest/Two;[Lcom/"
                        "facebook/redextest/Two;)[Lcom/facebook/redextest/Two;")
                        ->as_def();
  ASSERT_NE(rewritten, nullptr);
  size_t casts = 0;
  for (const auto& mie : InstructionIterable(*rewritten->get_code())) {
    casts += mie.insn->opcode() == OPCODE_CHECK_CAST ? 1 : 0;
  }
  EXPECT_EQ(casts, 1u);
}

namespace {

bool is_defined(const DexStoresVector& stores, std::string_view name) {
  const auto* type = DexType::get_type(name);
  auto scope = build_class_scope(stores);
  return std::any_of(scope.begin(), scope.end(), [&](const DexClass* cls) {
    return cls->get_type() == type;
  });
}

} // namespace

// Reflection on the annotations of `AnnotationUser` resolves the class
// literals they name, so SingleImpl must keep each named interface: in a
// class, field, method or parameter annotation, as an array type or array
// element, inside a nested annotation, or as an element's default value.
TEST_F(SingleImplTest, KeepsInterfacesThatAnnotationValuesName) {
  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  for (const auto* name : {
           "Lcom/facebook/redextest/ClassNamed;",
           "Lcom/facebook/redextest/FieldNamed;",
           "Lcom/facebook/redextest/MethodNamed;",
           "Lcom/facebook/redextest/ParamNamed;",
           "Lcom/facebook/redextest/DefaultNamed;",
       }) {
    EXPECT_TRUE(is_defined(stores, name)) << name;
  }
}

// A class value produced by an earlier pass can be the only reference to the
// interface.
TEST_F(SingleImplTest, KeepsInterfaceThatStaticValueNames) {
  auto* named_field =
      DexField::get_field(
          "Lcom/facebook/redextest/StaticUser;.NAMED:Ljava/lang/"
          "Class;")
          ->as_def();
  ASSERT_NE(named_field, nullptr);
  named_field->set_value(std::make_unique<DexEncodedValueType>(
      DexType::get_type("Lcom/facebook/redextest/StaticNamed;")));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  auto* named = DexField::get_field(
                    "Lcom/facebook/redextest/StaticUser;.NAMED:Ljava/lang/"
                    "Class;")
                    ->as_def();
  ASSERT_NE(named, nullptr);
  ASSERT_NE(named->get_static_value(), nullptr);
  EXPECT_EQ(show(named->get_static_value()),
            "Lcom/facebook/redextest/StaticNamed;");
  EXPECT_TRUE(is_defined(stores, "Lcom/facebook/redextest/StaticNamed;"));
}

// An annotation names `ComparedImpl`, so replacing `Compared.class` with
// `ComparedImpl.class` in `ComparedUser.same` would make the two equal.
TEST_F(SingleImplTest, KeepsInterfaceWhoseImplAnnotationValueNames) {
  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  EXPECT_TRUE(is_defined(stores, "Lcom/facebook/redextest/Compared;"));
}

namespace {

// Whether `caller` is defined and calls the interface method `callee`.
bool invokes_interface(const char* caller, const char* callee) {
  auto* method = DexMethod::get_method(caller);
  if (method == nullptr || !method->is_def()) {
    return false;
  }
  cfg::ScopedCFG cfg(method->as_def()->get_code());
  for (const auto& mie : cfg::InstructionIterable(*cfg)) {
    if (mie.insn->opcode() == OPCODE_INVOKE_INTERFACE &&
        mie.insn->get_method() == DexMethod::get_method(callee)) {
      return true;
    }
  }
  return false;
}

} // namespace

// The no_optimizations blocklist names `Runner`, so SingleImpl must leave its
// methods as they are and keep the interfaces they name: `Task` in a
// signature, `Job` only in code and `Shape` only in an annotation.
TEST_F(SingleImplTest, KeepsInterfacesThatNoOptimizationsMethodsName) {
  keep_rules::process_no_optimizations_rules(
      /* no_optimizations_annos */ {},
      /* no_optimizations_blocklist */ {"Lcom/facebook/redextest/Runner;"},
      build_class_scope(stores));

  auto si = std::make_unique<SingleImplPass>();
  std::vector<Pass*> passes{si.get()};
  run_passes(passes);

  EXPECT_TRUE(invokes_interface(
      "Lcom/facebook/redextest/Runner;.runTask:(Lcom/facebook/redextest/"
      "Task;)V",
      "Lcom/facebook/redextest/Task;.run:()V"));
  EXPECT_TRUE(invokes_interface("Lcom/facebook/redextest/Runner;.runJob:()V",
                                "Lcom/facebook/redextest/Job;.run:()V"));
  for (const auto* impl :
       {"Lcom/facebook/redextest/TaskImpl;", "Lcom/facebook/redextest/JobImpl;",
        "Lcom/facebook/redextest/ShapeImpl;"}) {
    EXPECT_FALSE(type_class(DexType::get_type(impl))->get_interfaces()->empty())
        << impl;
  }
}
