/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <json/value.h>

#include "Creators.h"
#include "Debug.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "JarLoader.h"
#include "NoResolvablePureRefsChecker.h"
#include "RedexOptions.h"
#include "RedexTest.h"
#include "ResolveRefsPass.h"
#include "ScopedCFG.h"
#include "Show.h"

class ResolveRefsTest : public RedexIntegrationTest {

 public:
  DexClass* m_base_cls;
  DexClass* m_sub_cls;
  DexClass* m_i_cls;
  DexClass* m_c_cls;
  DexMethod* m_i_getval;
  DexMethod* m_c_getval;

  void SetUp() override {
    create_object_class();
    m_base_cls = type_class(DexType::get_type("Lcom/facebook/redextest/Base;"));
    always_assert(m_base_cls);
    m_sub_cls = type_class(DexType::get_type("Lcom/facebook/redextest/Sub;"));
    always_assert(m_sub_cls);
    m_i_cls = type_class(DexType::get_type("Lcom/facebook/redextest/I;"));
    always_assert(m_i_cls);
    m_c_cls = type_class(DexType::get_type("Lcom/facebook/redextest/C;"));
    always_assert(m_c_cls);

    m_i_getval = DexMethod::get_method(
                     "Lcom/facebook/redextest/"
                     "I;.getVal:()Lcom/facebook/redextest/Base;")
                     ->as_def();
    always_assert(m_i_getval);
    m_c_getval = DexMethod::get_method(
                     "Lcom/facebook/redextest/"
                     "C;.getVal:()Lcom/facebook/redextest/Base;")
                     ->as_def();
    always_assert(m_c_getval);
  }

  void split_stores(std::vector<DexStore>& stores) {
    auto& root_store = stores.at(0);
    auto& root_dex_classes = root_store.get_dexen().at(0);

    DexMetadata second_dex_metadata;
    second_dex_metadata.set_id("Secondary");
    DexStore second_store(second_dex_metadata);

    second_store.add_classes(std::vector<DexClass*>{m_sub_cls});
    second_store.add_classes(std::vector<DexClass*>{m_c_cls});
    stores.emplace_back(second_store);

    root_dex_classes.erase(
        std::find(root_dex_classes.begin(), root_dex_classes.end(), m_sub_cls));
    root_dex_classes.erase(
        std::find(root_dex_classes.begin(), root_dex_classes.end(), m_c_cls));
  }
};

TEST_F(ResolveRefsTest, test_rtype_specialized_with_no_cross_dexstore_refs) {
  auto* rtype = m_i_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype);
  EXPECT_EQ(rtype, m_base_cls->get_type());

  rtype = m_c_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype);
  EXPECT_EQ(rtype, m_base_cls->get_type());

  std::vector<Pass*> passes = {
      new ResolveRefsPass(),
  };

  run_passes(passes);

  auto* rtype_after = m_i_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype_after);
  EXPECT_EQ(rtype_after, m_sub_cls->get_type());

  rtype_after = m_c_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype_after);
  EXPECT_EQ(rtype_after, m_sub_cls->get_type());
}

TEST_F(ResolveRefsTest, test_rtype_not_specialized_with_cross_dexstore_refs) {
  auto* rtype = m_i_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype);
  EXPECT_EQ(rtype, m_base_cls->get_type());

  rtype = m_c_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype);
  EXPECT_EQ(rtype, m_base_cls->get_type());

  split_stores(stores);

  std::vector<Pass*> passes = {
      new ResolveRefsPass(),
  };

  run_passes(passes);

  auto* rtype_after = m_i_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype_after);
  EXPECT_EQ(rtype_after, m_base_cls->get_type());

  rtype_after = m_c_getval->get_proto()->get_rtype();
  ASSERT_TRUE(rtype_after);
  EXPECT_EQ(rtype_after, m_base_cls->get_type());
}

TEST_F(ResolveRefsTest, test_invoke_virtual_specialization_to_interface) {
  // Ensure that invoke-virtual on Object.toString() results in a correct opcode
  // when an interface also defines a toString() method. This test relies on jdk
  // classes (as it mimics a real world scenario), so manually suck them in to
  // make the code resolvable.
  auto& root_store = stores.at(0);
  std::string sdk_jar = android_sdk_jar_path();
  ASSERT_TRUE(load_jar_file(DexLocation::make_location("", sdk_jar)));

  ClassCreator foo_creator(DexType::make_type("LFoo;"));
  foo_creator.set_super(type::java_lang_Object());

  auto* method =
      DexMethod::make_method("LFoo;.bar:()V")
          ->make_concrete(ACC_STATIC | ACC_PUBLIC, false /* is_virtual */);
  const auto* code_str = R"(
    (
      (sget-object "Landroid/os/Build;.BRAND:Ljava/lang/String;")
      (move-result-pseudo-object v0)
      (const v1 0)
      (const v2 1)
      (invoke-interface (v0 v1 v2) "Ljava/lang/CharSequence;.subSequence:(II)Ljava/lang/CharSequence;")
      (move-result-object v3)
      (invoke-virtual (v3) "Ljava/lang/Object;.toString:()Ljava/lang/String;")
      (move-result-object v4)
      (invoke-static (v4 v4) "Landroid/util/Log;.v:(Ljava/lang/String;Ljava/lang/String;)I")
      (return-void)
    )
  )";
  method->set_code(assembler::ircode_from_string(code_str));
  foo_creator.add_method(method);
  auto* cls = foo_creator.create();
  method->get_code()->build_cfg();

  root_store.add_classes(std::vector<DexClass*>{cls});

  std::vector<Pass*> passes = {
      new ResolveRefsPass(),
  };

  RedexOptions options{};
  // A sensible lower bound for most of our apps. Need to kick on the resolving
  // of external refs for the above ir code to be relevant.
  options.min_sdk = 21;

  Json::Value root;
  auto* val_cstr = std::getenv("api");
  redex_assert(val_cstr != nullptr);
  root["android_sdk_api_21_file"] = val_cstr;

  run_passes(passes, nullptr, root, options);

  cfg::ScopedCFG cfg(method->get_code());
  IRInstruction* invoke_to_string{nullptr};
  for (auto it = cfg::ConstInstructionIterator(*cfg, true); !it.is_end();
       ++it) {
    if (it->insn->has_method()) {
      const auto* method_name = it->insn->get_method()->get_name();
      if (method_name->str_copy() == "toString") {
        invoke_to_string = it->insn;
      }
    }
  }

  EXPECT_NE(invoke_to_string, nullptr)
      << "Relevant instruction to assert was not found!";
  EXPECT_EQ(invoke_to_string->opcode(), OPCODE_INVOKE_VIRTUAL)
      << "Incorrect invoke type!";
  EXPECT_EQ(invoke_to_string->get_method()->get_class(),
            type::java_lang_Object())
      << "Should not rebind toString! Got "
      << show(invoke_to_string->get_method()->get_class());
}

namespace {

const DexAccessFlags kInterface = ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT;
constexpr std::string_view kReturnVoid =
    "((load-param-object v0) (return-void))";

// A method `descriptor` with `access` and the code `code`, or no code if it is
// empty.
DexMethod* make_method(std::string_view descriptor,
                       DexAccessFlags access,
                       std::string_view code = "") {
  bool is_virtual =
      (access & (ACC_STATIC | ACC_PRIVATE | ACC_CONSTRUCTOR)) == 0;
  auto* method = DexMethod::make_method(descriptor);
  if (code.empty()) {
    return method->make_concrete(access, is_virtual);
  }
  return method->make_concrete(
      access, assembler::ircode_from_string(std::string(code)), is_virtual);
}

DexClass* make_class(std::string_view name,
                     std::string_view super,
                     DexAccessFlags access,
                     const std::vector<std::string_view>& interfaces = {},
                     const std::vector<DexMethod*>& methods = {}) {
  ClassCreator creator(DexType::make_type(name));
  creator.set_super(DexType::make_type(super));
  creator.set_access(access);
  for (auto interface : interfaces) {
    creator.add_interface(DexType::make_type(interface));
  }
  for (auto* method : methods) {
    creator.add_method(method);
  }
  return creator.create();
}

// Adds `classes` to the root store and runs ResolveRefsPass with min SDK 21.
// Pass `validate_invoke_super = false` for input with an invoke-super that
// names an interface method of the program (`I.super.m()`), which the type
// checker otherwise rejects. `pass_config` configures the pass.
void run_resolve_refs(RedexIntegrationTest& test,
                      std::vector<DexStore>& stores,
                      const std::vector<DexClass*>& classes,
                      bool validate_invoke_super = true,
                      const Json::Value& pass_config = Json::objectValue) {
  for (auto* cls : classes) {
    for (auto* m : cls->get_all_methods()) {
      if (m->get_code() != nullptr) {
        m->get_code()->build_cfg();
      }
    }
  }
  stores.at(0).add_classes(classes);

  std::vector<Pass*> passes = {
      new ResolveRefsPass(),
  };
  RedexOptions options{};
  options.min_sdk = 21;
  Json::Value root;
  auto* val_cstr = std::getenv("api");
  redex_assert(val_cstr != nullptr);
  root["android_sdk_api_21_file"] = val_cstr;
  root["ir_type_checker"]["validate_invoke_super"] = validate_invoke_super;
  root["ResolveRefsPass"] = pass_config;
  test.run_passes(passes, nullptr, root, options);
}

// The first instruction of `method` that invokes a method named `name`.
IRInstruction* find_invoke(DexMethod* method, std::string_view name) {
  cfg::ScopedCFG cfg(method->get_code());
  for (auto it = cfg::ConstInstructionIterator(*cfg, true); !it.is_end();
       ++it) {
    if (it->insn->has_method() &&
        it->insn->get_method()->get_name()->str() == name) {
      return it->insn;
    }
  }
  return nullptr;
}

// Like run_resolve_refs, with a new class LFoo; whose static method bar() has
// the code `code`; returns the instruction in bar() that invokes a method
// named `name`.
IRInstruction* resolve_refs_and_find_invoke(
    RedexIntegrationTest& test,
    std::vector<DexStore>& stores,
    const std::vector<DexClass*>& classes,
    std::string_view code,
    std::string_view name) {
  auto* bar = make_method("LFoo;.bar:()V", ACC_PUBLIC | ACC_STATIC, code);
  auto all_classes = classes;
  all_classes.push_back(
      make_class("LFoo;", "Ljava/lang/Object;", ACC_PUBLIC, {}, {bar}));
  run_resolve_refs(test, stores, all_classes);
  return find_invoke(bar, name);
}

DexMethod* make_init(std::string_view cls, std::string_view super) {
  return make_method(std::string(cls) + ".<init>:()V",
                     ACC_PUBLIC | ACC_CONSTRUCTOR,
                     "((load-param-object v0) (invoke-direct (v0) \"" +
                         std::string(super) + ".<init>:()V\") (return-void))");
}

// The interfaces of the tests below:
//   interface Shape { int sides(); }
//   interface Square extends Shape { default int sides() { return 4; } }
std::vector<DexClass*> make_shape_interfaces() {
  return {
      make_class("LShape;", "Ljava/lang/Object;", kInterface, {},
                 {make_method("LShape;.sides:()I", ACC_PUBLIC | ACC_ABSTRACT)}),
      make_class("LSquare;", "Ljava/lang/Object;", kInterface, {"LShape;"},
                 {make_method("LSquare;.sides:()I", ACC_PUBLIC, R"(
                       ((load-param-object v0) (const v1 4) (return v1))
                     )")})};
}

// `s.sides()` on a `new <cls>()`, the caller of the tests below.
std::string call_sides_on_new(std::string_view cls) {
  return R"(
    ((new-instance ")" +
         std::string(cls) + R"(")
     (move-result-pseudo-object v0)
     (invoke-direct (v0) ")" +
         std::string(cls) + R"(.<init>:()V")
     (invoke-interface (v0) "LShape;.sides:()I")
     (move-result v1)
     (return-void))
  )";
}

// Defines the external interface Ext, which the min SDK API lacks, with a
// default method m().
void define_external_interface_with_default_method() {
  auto* ext_m = DexMethod::make_method_downcast(
      DexType::make_type("LExt;"), DexString::make_string("m"),
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({})));
  ext_m->set_access(ACC_PUBLIC);
  ext_m->set_virtual(true);
  ext_m->set_external();
  ClassCreator creator(DexType::make_type("LExt;"));
  creator.set_super(type::java_lang_Object());
  creator.set_access(kInterface);
  creator.set_external();
  creator.add_method(ext_m);
  creator.create();
}

} // namespace

// An invoke-super of a final method becomes an invoke-virtual of it: no
// subclass can override it.
//   class Base { public final void m() {} }
//   class Sub extends Base { public void n() { super.m(); } }
TEST_F(ResolveRefsTest,
       test_invoke_super_of_final_method_becomes_invoke_virtual) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* base_m =
      make_method("LBase;.m:()V", ACC_PUBLIC | ACC_FINAL, kReturnVoid);
  auto* base_cls =
      make_class("LBase;", "Ljava/lang/Object;", ACC_PUBLIC, {}, {base_m});
  auto* sub_n = make_method("LSub;.n:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LBase;.m:()V")
     (return-void))
  )");
  auto* sub_cls = make_class("LSub;", "LBase;", ACC_PUBLIC, {}, {sub_n});

  run_resolve_refs(*this, stores, {base_cls, sub_cls});

  auto* invoke = find_invoke(sub_n, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(invoke->get_method(), base_m);
}

// AccessMarking makes final a default method that nothing overrides. The
// invoke-super of it stays an invoke-super: an invoke-virtual fails for a
// subclass that inherits a conflicting default method.
//   interface J { default void m() {} } // final after AccessMarking
//   class Base implements J {}
//   class Sub extends Base { public void n() { super.m(); } }
TEST_F(ResolveRefsTest, test_invoke_super_of_final_default_method_stays) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* j_cls = make_class(
      "LJ;", "Ljava/lang/Object;", kInterface, {},
      {make_method("LJ;.m:()V", ACC_PUBLIC | ACC_FINAL, kReturnVoid)});
  auto* base_cls =
      make_class("LBase;", "Ljava/lang/Object;", ACC_PUBLIC, {"LJ;"});
  auto* sub_n = make_method("LSub;.n:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LBase;.m:()V")
     (return-void))
  )");
  auto* sub_cls = make_class("LSub;", "LBase;", ACC_PUBLIC, {}, {sub_n});

  run_resolve_refs(*this, stores, {j_cls, base_cls, sub_cls});

  auto* invoke = find_invoke(sub_n, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_SUPER);
}

// `J.super.m()` of a default method that AccessMarking made final stays an
// invoke-super: an invoke-virtual cannot name an interface method.
//   interface J { default void m() {} } // final after AccessMarking
//   class C implements J { public void n() { J.super.m(); } }
TEST_F(ResolveRefsTest, test_interface_super_of_final_default_method_stays) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* j_m = make_method("LJ;.m:()V", ACC_PUBLIC | ACC_FINAL, kReturnVoid);
  auto* j_cls = make_class("LJ;", "Ljava/lang/Object;", kInterface, {}, {j_m});
  auto* c_n = make_method("LC;.n:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LJ;.m:()V")
     (return-void))
  )");
  auto* c_cls =
      make_class("LC;", "Ljava/lang/Object;", ACC_PUBLIC, {"LJ;"}, {c_n});

  run_resolve_refs(*this, stores, {j_cls, c_cls},
                   /* validate_invoke_super */ false);

  auto* invoke = find_invoke(c_n, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_SUPER);
  EXPECT_EQ(invoke->get_method(), j_m);
}

// `super.m()` in `Sub` runs the default method `J.m()`, but an invoke-super can
// name an interface method only as `I.super.m()` with `I` a direct
// superinterface, so the reference to `Base.m()` stays.
//   interface J { default void m() {} }
//   class Base implements J {}
//   class Sub extends Base { public void m() { super.m(); } }
TEST_F(ResolveRefsTest,
       test_invoke_super_of_inherited_default_method_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* j_cls = make_class("LJ;", "Ljava/lang/Object;", kInterface, {},
                           {make_method("LJ;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* base_cls =
      make_class("LBase;", "Ljava/lang/Object;", ACC_PUBLIC, {"LJ;"});
  auto* sub_m = make_method("LSub;.m:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LBase;.m:()V")
     (return-void))
  )");
  auto* sub_cls = make_class("LSub;", "LBase;", ACC_PUBLIC, {}, {sub_m});

  run_resolve_refs(*this, stores, {j_cls, base_cls, sub_cls});

  auto* invoke = find_invoke(sub_m, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_SUPER);
  EXPECT_EQ(invoke->get_method(), DexMethod::get_method("LBase;.m:()V"));
  // The checker accepts the reference that the pass keeps.
  EXPECT_NO_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// `Named.super.name()` in `Dog extends Animal implements Named` runs
// `Named.name()`, not the same-signature `Animal.name()`, so the reference
// stays. The reference is its own definition, so the checker skips it.
TEST_F(ResolveRefsTest, test_interface_super_call_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* named_name = make_method("LNamed;.name:()V", ACC_PUBLIC, kReturnVoid);
  auto* named_cls =
      make_class("LNamed;", "Ljava/lang/Object;", kInterface, {}, {named_name});
  auto* animal_cls =
      make_class("LAnimal;", "Ljava/lang/Object;", ACC_PUBLIC, {},
                 {make_method("LAnimal;.name:()V", ACC_PUBLIC, kReturnVoid)});
  auto* dog_name = make_method("LDog;.name:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LNamed;.name:()V")
     (return-void))
  )");
  auto* dog_cls =
      make_class("LDog;", "LAnimal;", ACC_PUBLIC, {"LNamed;"}, {dog_name});

  run_resolve_refs(*this, stores, {named_cls, animal_cls, dog_cls},
                   /* validate_invoke_super */ false);

  auto* invoke = find_invoke(dog_name, "name");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_SUPER);
  EXPECT_EQ(invoke->get_method(), named_name);
  EXPECT_NO_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// `I.super.m()` in `C extends S implements I` runs the default method `K.m()`
// that `I` inherits, not the same-signature `S.m()`. Rebinding it to `K.m()`
// would name an interface that `C` does not implement directly, so the
// reference to `I.m()` stays.
//   interface K { default void m() {} }
//   interface I extends K {}
//   class S { public void m() {} }
//   class C extends S implements I { public void m() { I.super.m(); } }
TEST_F(ResolveRefsTest,
       test_interface_super_of_inherited_default_method_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* k_cls = make_class("LK;", "Ljava/lang/Object;", kInterface, {},
                           {make_method("LK;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* i_cls = make_class("LI;", "Ljava/lang/Object;", kInterface, {"LK;"});
  auto* s_cls = make_class("LS;", "Ljava/lang/Object;", ACC_PUBLIC, {},
                           {make_method("LS;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* c_m = make_method("LC;.m:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LI;.m:()V")
     (return-void))
  )");
  auto* c_cls = make_class("LC;", "LS;", ACC_PUBLIC, {"LI;"}, {c_m});

  run_resolve_refs(*this, stores, {k_cls, i_cls, s_cls, c_cls},
                   /* validate_invoke_super */ false);

  auto* invoke = find_invoke(c_m, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_SUPER);
  EXPECT_EQ(invoke->get_method(), DexMethod::get_method("LI;.m:()V"));
  EXPECT_NO_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// The checker still rejects an invoke-super left unbound whose target is a
// class method: `super.m()` resolves to `GrandBase.m()`, which it must name.
//   class GrandBase { public void m() {} }
//   class Base extends GrandBase {}
//   class Sub extends Base { public void n() { super.m(); } }
TEST_F(ResolveRefsTest,
       test_checker_rejects_unbound_invoke_super_of_class_method) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* grand_base_m =
      make_method("LGrandBase;.m:()V", ACC_PUBLIC, kReturnVoid);
  auto* grand_base_cls = make_class("LGrandBase;", "Ljava/lang/Object;",
                                    ACC_PUBLIC, {}, {grand_base_m});
  auto* base_cls = make_class("LBase;", "LGrandBase;", ACC_PUBLIC);
  auto* sub_n = make_method("LSub;.n:()V", ACC_PUBLIC, R"(
    ((load-param-object v0)
     (invoke-super (v0) "LBase;.m:()V")
     (return-void))
  )");
  auto* sub_cls = make_class("LSub;", "LBase;", ACC_PUBLIC, {}, {sub_n});

  run_resolve_refs(*this, stores, {grand_base_cls, base_cls, sub_cls});

  auto* invoke = find_invoke(sub_n, "m");
  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->get_method(), grand_base_m);
  invoke->set_method(DexMethod::get_method("LBase;.m:()V"));
  EXPECT_ANY_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// `D`'s superclass has no definition and could declare `get()`, so the target
// of `d.get()` is unknown and the reference stays:
//   interface Getter { Object get(); }
//   abstract class D extends Missing implements Getter {}
TEST_F(ResolveRefsTest,
       test_call_through_missing_superclass_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* getter_cls =
      make_class("LGetter;", "Ljava/lang/Object;", kInterface, {},
                 {make_method("LGetter;.get:()Ljava/lang/Object;",
                              ACC_PUBLIC | ACC_ABSTRACT)});
  auto* d_cls =
      make_class("LD;", "LMissing;", ACC_PUBLIC | ACC_ABSTRACT, {"LGetter;"});

  auto* invoke =
      resolve_refs_and_find_invoke(*this, stores, {getter_cls, d_cls}, R"(
    ((const v0 0)
     (invoke-virtual (v0) "LD;.get:()Ljava/lang/Object;")
     (move-result-object v1)
     (return-void))
  )",
                                   "get");

  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(invoke->get_method(),
            DexMethod::get_method("LD;.get:()Ljava/lang/Object;"));
  // The checker accepts the reference that the pass keeps.
  EXPECT_NO_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// An invoke-virtual of a method that only an interface of the class declares
// becomes an invoke-interface of that method:
//   interface A { void something(); }
//   abstract class B implements A {}
TEST_F(ResolveRefsTest,
       test_invoke_virtual_of_interface_only_method_becomes_invoke_interface) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* a_something =
      make_method("LA;.something:()V", ACC_PUBLIC | ACC_ABSTRACT);
  auto* a_cls =
      make_class("LA;", "Ljava/lang/Object;", kInterface, {}, {a_something});
  auto* b_cls = make_class("LB;", "Ljava/lang/Object;",
                           ACC_PUBLIC | ACC_ABSTRACT, {"LA;"});

  auto* invoke = resolve_refs_and_find_invoke(*this, stores, {a_cls, b_cls}, R"(
    ((const v0 0)
     (invoke-virtual (v0) "LB;.something:()V")
     (return-void))
  )",
                                              "something");

  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(invoke->get_method(), a_something);
}

// An invoke-virtual whose class inherits two default methods of the same
// signature, neither more specific, has no single target, so the reference
// stays (JVMS 5.4.3.3):
//   interface I1 { default void m() {} }
//   interface I2 { default void m() {} }
//   abstract class B implements I1, I2 {}
TEST_F(ResolveRefsTest,
       test_invoke_virtual_of_conflicting_default_methods_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* i1_cls =
      make_class("LI1;", "Ljava/lang/Object;", kInterface, {},
                 {make_method("LI1;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* i2_cls =
      make_class("LI2;", "Ljava/lang/Object;", kInterface, {},
                 {make_method("LI2;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* b_cls = make_class("LB;", "Ljava/lang/Object;",
                           ACC_PUBLIC | ACC_ABSTRACT, {"LI1;", "LI2;"});

  auto* invoke =
      resolve_refs_and_find_invoke(*this, stores, {i1_cls, i2_cls, b_cls}, R"(
    ((const v0 0)
     (invoke-virtual (v0) "LB;.m:()V")
     (return-void))
  )",
                                   "m");

  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(invoke->get_method(), DexMethod::get_method("LB;.m:()V"));
  EXPECT_NO_THROW(redex_properties::NoResolvablePureRefsChecker().run_checker(
      stores, *conf, *pass_manager, /* established */ true));
}

// An invoke-virtual whose class inherits two default methods, one overriding
// the other, is rebound to the more specific one, even when the class lists
// the less specific interface first (JVMS 5.4.3.3):
//   interface I1 { default void m() {} }
//   interface I2 extends I1 { default void m() {} }
//   abstract class B implements I1, I2 {}
TEST_F(ResolveRefsTest,
       test_invoke_virtual_of_default_methods_names_the_most_specific) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto* i1_cls =
      make_class("LI1;", "Ljava/lang/Object;", kInterface, {},
                 {make_method("LI1;.m:()V", ACC_PUBLIC, kReturnVoid)});
  auto* i2_m = make_method("LI2;.m:()V", ACC_PUBLIC, kReturnVoid);
  auto* i2_cls =
      make_class("LI2;", "Ljava/lang/Object;", kInterface, {"LI1;"}, {i2_m});
  auto* b_cls = make_class("LB;", "Ljava/lang/Object;",
                           ACC_PUBLIC | ACC_ABSTRACT, {"LI1;", "LI2;"});

  auto* invoke =
      resolve_refs_and_find_invoke(*this, stores, {i1_cls, i2_cls, b_cls}, R"(
    ((const v0 0)
     (invoke-virtual (v0) "LB;.m:()V")
     (return-void))
  )",
                                   "m");

  ASSERT_NE(invoke, nullptr);
  EXPECT_EQ(invoke->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(invoke->get_method(), i2_m);
}

// `s.sides()` on a `new Tile()` runs the default method `Square.sides()` that
// `Tile` inherits, so the refinement by inferred receiver type names it:
//   class Tile implements Square {}
TEST_F(ResolveRefsTest, test_invoke_interface_refined_to_inherited_default) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto classes = make_shape_interfaces();
  classes.push_back(make_class("LTile;", "Ljava/lang/Object;", ACC_PUBLIC,
                               {"LSquare;"},
                               {make_init("LTile;", "Ljava/lang/Object;")}));

  auto* insn = resolve_refs_and_find_invoke(
      *this, stores, classes, call_sides_on_new("LTile;"), "sides");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(insn->get_method(), DexMethod::get_method("LSquare;.sides:()I"));
}

// The refinement names the method the receiver's class selects, the most
// specific one, even when the class lists the less specific interface first:
//   class Tile implements Shape, Square {}
TEST_F(ResolveRefsTest,
       test_invoke_interface_refined_to_the_most_specific_default) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto classes = make_shape_interfaces();
  classes.push_back(make_class("LTile;", "Ljava/lang/Object;", ACC_PUBLIC,
                               {"LShape;", "LSquare;"},
                               {make_init("LTile;", "Ljava/lang/Object;")}));

  auto* insn = resolve_refs_and_find_invoke(
      *this, stores, classes, call_sides_on_new("LTile;"), "sides");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(insn->get_method(), DexMethod::get_method("LSquare;.sides:()I"));
}

// A class method beats an inherited default method, and an invoke-interface
// refined to it becomes an invoke-virtual:
//   class P { public int sides() { return 0; } }
//   class Tile extends P implements Square {}
TEST_F(ResolveRefsTest,
       test_invoke_interface_refined_to_class_method_becomes_invoke_virtual) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto classes = make_shape_interfaces();
  auto* p_sides = make_method("LP;.sides:()I", ACC_PUBLIC,
                              "((load-param-object v0) (const v1 0) "
                              "(return v1))");
  classes.push_back(
      make_class("LP;", "Ljava/lang/Object;", ACC_PUBLIC, {},
                 {make_init("LP;", "Ljava/lang/Object;"), p_sides}));
  classes.push_back(make_class("LTile;", "LP;", ACC_PUBLIC, {"LSquare;"},
                               {make_init("LTile;", "LP;")}));

  auto* insn = resolve_refs_and_find_invoke(
      *this, stores, classes, call_sides_on_new("LTile;"), "sides");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(insn->get_method(), p_sides);
}

// A class that inherits two default methods of the same signature, neither
// more specific, selects none, so the reference stays:
//   interface Tri extends Shape { default int sides() { return 3; } }
//   class Bad implements Square, Tri {}
TEST_F(ResolveRefsTest,
       test_invoke_interface_with_conflicting_defaults_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto classes = make_shape_interfaces();
  classes.push_back(make_class("LTri;", "Ljava/lang/Object;", kInterface,
                               {"LShape;"},
                               {make_method("LTri;.sides:()I", ACC_PUBLIC, R"(
                                 ((load-param-object v0)
                                  (const v1 3)
                                  (return v1))
                               )")}));
  classes.push_back(make_class("LBad;", "Ljava/lang/Object;", ACC_PUBLIC,
                               {"LSquare;", "LTri;"},
                               {make_init("LBad;", "Ljava/lang/Object;")}));

  auto* insn = resolve_refs_and_find_invoke(
      *this, stores, classes, call_sides_on_new("LBad;"), "sides");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(insn->get_method(), DexMethod::get_method("LShape;.sides:()I"));
}

// `E`'s superclass has no definition and could declare `sides()`, so the
// method the receiver runs is unknown and the reference stays:
//   class E extends Missing implements Square {}
TEST_F(ResolveRefsTest,
       test_invoke_interface_through_missing_superclass_keeps_its_reference) {
  ASSERT_TRUE(
      load_jar_file(DexLocation::make_location("", android_sdk_jar_path())));
  auto classes = make_shape_interfaces();
  classes.push_back(make_class("LE;", "LMissing;", ACC_PUBLIC, {"LSquare;"},
                               {make_init("LE;", "LMissing;")}));

  auto* insn = resolve_refs_and_find_invoke(*this, stores, classes,
                                            call_sides_on_new("LE;"), "sides");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_INTERFACE);
  EXPECT_EQ(insn->get_method(), DexMethod::get_method("LShape;.sides:()I"));
}

// `App` inherits the default method of an external interface that is missing
// from the min SDK API, so resolve_method_refs leaves the invoke-virtual alone,
// and the refinement must not name the interface method:
//   class App implements Ext {}
TEST_F(ResolveRefsTest,
       test_invoke_virtual_of_external_default_keeps_its_reference) {
  define_external_interface_with_default_method();
  auto* app_cls =
      make_class("LApp;", "Ljava/lang/Object;", ACC_PUBLIC, {"LExt;"},
                 {make_init("LApp;", "Ljava/lang/Object;")});

  auto* insn = resolve_refs_and_find_invoke(*this, stores, {app_cls},
                                            R"(
    ((new-instance "LApp;")
     (move-result-pseudo-object v0)
     (invoke-direct (v0) "LApp;.<init>:()V")
     (invoke-virtual (v0) "LApp;.m:()V")
     (return-void))
  )",
                                            "m");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(insn->get_method(), DexMethod::get_method("LApp;.m:()V"));
}

// Such an invoke-virtual is still refined to a class method of the receiver's
// class: on a `new Sub()`, the call runs `Sub.m()`.
//   class App implements Ext {}
//   class Sub extends App { public void m() {} }
TEST_F(ResolveRefsTest,
       test_invoke_virtual_of_external_default_refined_to_class_method) {
  define_external_interface_with_default_method();
  auto* app_cls =
      make_class("LApp;", "Ljava/lang/Object;", ACC_PUBLIC, {"LExt;"},
                 {make_init("LApp;", "Ljava/lang/Object;")});
  auto* sub_m = make_method("LSub;.m:()V", ACC_PUBLIC, kReturnVoid);
  auto* sub_cls = make_class("LSub;", "LApp;", ACC_PUBLIC, {},
                             {make_init("LSub;", "LApp;"), sub_m});

  auto* insn =
      resolve_refs_and_find_invoke(*this, stores, {app_cls, sub_cls}, R"(
    ((new-instance "LSub;")
     (move-result-pseudo-object v0)
     (invoke-direct (v0) "LSub;.<init>:()V")
     (invoke-virtual (v0) "LApp;.m:()V")
     (return-void))
  )",
                                   "m");

  ASSERT_NE(insn, nullptr);
  EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_VIRTUAL);
  EXPECT_EQ(insn->get_method(), sub_m);
}

namespace {

constexpr auto kPackagePrivate = static_cast<DexAccessFlags>(0);

// Calls `hit()` on the `Widened` in v0.
constexpr std::string_view kCallHit = R"(
  ((load-param-object v0)
   (invoke-virtual (v0) "LWidened;.hit:()V")
   (return-void))
)";

// Runs ResolveRefsPass on a package-private class `Widened` whose methods
// `a()` and `b()` call its public `hit()`, and on 16 caller classes that call
// `hit()` too; returns `Widened`. With so many callers, several workers
// resolve calls into `Widened` at the same time, some on methods of
// `Widened` itself:
//   class Widened {
//     public void hit() {}
//     void a() { hit(); }
//     void b() { hit(); }
//   }
//   public class WidenedCaller0 {
//     static void call(Widened w) { w.hit(); }
//   }
DexClass* resolve_refs_with_callers_of_widened(RedexIntegrationTest& test,
                                               std::vector<DexStore>& stores,
                                               bool specialize_return_type) {
  auto* widened =
      make_class("LWidened;", "Ljava/lang/Object;", kPackagePrivate, {},
                 {make_init("LWidened;", "Ljava/lang/Object;"),
                  make_method("LWidened;.hit:()V", ACC_PUBLIC, kReturnVoid),
                  make_method("LWidened;.a:()V", kPackagePrivate, kCallHit),
                  make_method("LWidened;.b:()V", kPackagePrivate, kCallHit)});
  std::vector<DexClass*> classes = {widened};
  for (size_t i = 0; i < 16; i++) {
    std::string name = "LWidenedCaller" + std::to_string(i) + ";";
    classes.push_back(
        make_class(name, "Ljava/lang/Object;", ACC_PUBLIC, {},
                   {make_method(name + ".call:(LWidened;)V",
                                ACC_PUBLIC | ACC_STATIC, kCallHit)}));
  }
  Json::Value pass_config;
  pass_config["specialize_return_type"] = specialize_return_type;
  run_resolve_refs(test, stores, classes, /* validate_invoke_super */ true,
                   pass_config);
  return widened;
}

} // namespace

// A call into a class that is not public makes the class public, whether or
// not the pass specializes return types, which decides whether it makes a
// second pass over the code.
TEST_F(ResolveRefsTest,
       test_parallel_callers_make_their_receivers_class_public) {
  auto* widened = resolve_refs_with_callers_of_widened(
      *this, stores, /* specialize_return_type */ false);
  EXPECT_TRUE(is_public(widened));
}

TEST_F(ResolveRefsTest,
       test_parallel_callers_make_their_receivers_class_public_specializing) {
  auto* widened = resolve_refs_with_callers_of_widened(
      *this, stores, /* specialize_return_type */ true);
  EXPECT_TRUE(is_public(widened));
}

// A call that only return type specialization lets the second pass over the
// code refine makes the class of its new target public too:
//   public interface Hittable { void hit(); }
//   class Hit implements Hittable { public void hit() {} }
//   public class User {
//     private static Hittable make() { return new Hit(); }
//     static void p() { make().hit(); }
//     static void q() { make().hit(); }
//   }
// Once `make()` returns `Hit`, both calls become `Hit.hit()`.
TEST_F(ResolveRefsTest,
       test_call_refined_after_return_type_specialization_makes_class_public) {
  auto* hit =
      make_class("LHit;", "Ljava/lang/Object;", kPackagePrivate, {"LHittable;"},
                 {make_init("LHit;", "Ljava/lang/Object;"),
                  make_method("LHit;.hit:()V", ACC_PUBLIC, kReturnVoid)});
  constexpr std::string_view kCallMadeHit = R"(
    ((invoke-static () "LUser;.make:()LHittable;")
     (move-result-object v0)
     (invoke-interface (v0) "LHittable;.hit:()V")
     (return-void))
  )";
  auto* p = make_method("LUser;.p:()V", ACC_STATIC, kCallMadeHit);
  auto* q = make_method("LUser;.q:()V", ACC_STATIC, kCallMadeHit);
  std::vector<DexClass*> classes = {
      make_class(
          "LHittable;", "Ljava/lang/Object;", kInterface, {},
          {make_method("LHittable;.hit:()V", ACC_PUBLIC | ACC_ABSTRACT)}),
      hit,
      make_class(
          "LUser;", "Ljava/lang/Object;", ACC_PUBLIC, {},
          {make_method("LUser;.make:()LHittable;", ACC_PRIVATE | ACC_STATIC, R"(
                    ((new-instance "LHit;")
                     (move-result-pseudo-object v0)
                     (invoke-direct (v0) "LHit;.<init>:()V")
                     (return-object v0))
                  )"),
           p, q})};
  Json::Value pass_config;
  pass_config["specialize_return_type"] = true;
  run_resolve_refs(*this, stores, classes, /* validate_invoke_super */ true,
                   pass_config);

  for (auto* caller : {p, q}) {
    auto* insn = find_invoke(caller, "hit");
    ASSERT_NE(insn, nullptr);
    EXPECT_EQ(insn->opcode(), OPCODE_INVOKE_VIRTUAL);
    EXPECT_EQ(insn->get_method(), DexMethod::get_method("LHit;.hit:()V"));
  }
  EXPECT_TRUE(is_public(hit));
}

namespace {

// The first instruction of `method` that accesses a field named `name`.
IRInstruction* find_field_access(DexMethod* method, std::string_view name) {
  cfg::ScopedCFG cfg(method->get_code());
  for (auto it = cfg::ConstInstructionIterator(*cfg, true); !it.is_end();
       ++it) {
    if (it->insn->has_field() &&
        it->insn->get_field()->get_name()->str() == name) {
      return it->insn;
    }
  }
  return nullptr;
}

} // namespace

// References through a public subclass to members that a class which is not
// public declares, as javac emits them when the subclass inherits those
// members, come to name the members, and their class becomes public. The method
// and the fields have different owners, so that resolving the method and
// resolving the fields must each make their own owner public:
//   class MethodOwner {
//     public static void ping() {}
//   }
//   public class MethodSub extends MethodOwner {}
//   class FieldOwner {
//     public static int count;
//     public int value;
//   }
//   public class FieldSub extends FieldOwner {}
//   public class User {
//     static int use(FieldSub s) {
//       MethodSub.ping();
//       return FieldSub.count + s.value;
//     }
//   }
TEST_F(ResolveRefsTest, test_refs_through_public_subclass_make_owner_public) {
  auto* ping = make_method("LMethodOwner;.ping:()V", ACC_PUBLIC | ACC_STATIC,
                           "((return-void))");
  auto* method_owner =
      make_class("LMethodOwner;", "Ljava/lang/Object;", kPackagePrivate, {},
                 {make_init("LMethodOwner;", "Ljava/lang/Object;"), ping});
  auto* method_sub = make_class("LMethodSub;", "LMethodOwner;", ACC_PUBLIC, {},
                                {make_init("LMethodSub;", "LMethodOwner;")});

  auto* count_ref = DexField::make_field("LFieldOwner;.count:I");
  auto* count = count_ref->make_concrete(ACC_PUBLIC | ACC_STATIC);
  auto* value_ref = DexField::make_field("LFieldOwner;.value:I");
  auto* value = value_ref->make_concrete(ACC_PUBLIC);
  auto* field_owner_type = DexType::make_type("LFieldOwner;");
  ClassCreator field_owner_creator(field_owner_type);
  field_owner_creator.set_super(type::java_lang_Object());
  field_owner_creator.set_access(kPackagePrivate);
  field_owner_creator.add_field(count);
  field_owner_creator.add_field(value);
  field_owner_creator.add_method(
      make_init("LFieldOwner;", "Ljava/lang/Object;"));
  auto* field_owner = field_owner_creator.create();
  auto* field_sub = make_class("LFieldSub;", "LFieldOwner;", ACC_PUBLIC, {},
                               {make_init("LFieldSub;", "LFieldOwner;")});

  constexpr std::string_view kUse = R"(
    ((load-param-object v0)
     (invoke-static () "LMethodSub;.ping:()V")
     (sget "LFieldSub;.count:I")
     (move-result-pseudo v1)
     (iget v0 "LFieldSub;.value:I")
     (move-result-pseudo v2)
     (add-int v1 v1 v2)
     (return v1))
  )";
  auto* use = make_method("LUser;.use:(LFieldSub;)I", ACC_STATIC, kUse);
  auto* user =
      make_class("LUser;", "Ljava/lang/Object;", ACC_PUBLIC, {}, {use});
  run_resolve_refs(*this, stores,
                   {method_owner, method_sub, field_owner, field_sub, user});

  auto* call = find_invoke(use, "ping");
  ASSERT_NE(call, nullptr);
  EXPECT_EQ(call->get_method(), ping);
  auto* static_read = find_field_access(use, "count");
  ASSERT_NE(static_read, nullptr);
  EXPECT_EQ(static_read->get_field(), count);
  auto* instance_read = find_field_access(use, "value");
  ASSERT_NE(instance_read, nullptr);
  EXPECT_EQ(instance_read->get_field(), value);
  EXPECT_TRUE(is_public(method_owner));
  EXPECT_TRUE(is_public(field_owner));
}
