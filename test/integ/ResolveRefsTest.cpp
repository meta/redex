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
// checker otherwise rejects.
void run_resolve_refs(RedexIntegrationTest& test,
                      std::vector<DexStore>& stores,
                      const std::vector<DexClass*>& classes,
                      bool validate_invoke_super = true) {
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
