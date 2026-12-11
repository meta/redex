/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "DexLimitsChecker.h"

#include <algorithm>
#include <gtest/gtest.h>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexLimits.h"
#include "DexStore.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"

class DexLimitsCheckerTest : public RedexTest {};

namespace {

// One checker for the whole process, because a checker registers itself in
// the global checker registry for the life of the process. It keeps the refs
// of the last run it checked, so every test starts from an empty record.
redex_properties::DexLimitsChecker& dex_limits_checker() {
  static redex_properties::DexLimitsChecker checker;
  return checker;
}

// A class `name` with `num_methods` native static methods, each of which is
// a method ref of the dex that holds the class.
DexClass* make_class(const std::string& name, size_t num_methods) {
  auto* type = DexType::make_type(name);
  ClassCreator creator(type);
  creator.set_super(type::java_lang_Object());
  for (size_t i = 0; i < num_methods; ++i) {
    auto* method =
        DexMethod::make_method(name + ".m" + std::to_string(i) + ":()V")
            ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_NATIVE,
                            /* is_virtual */ false);
    creator.add_method(method);
  }
  return creator.create();
}

// Classes `<prefix>0` and so on, with `num_classes * methods_per_class`
// method refs in total.
DexClasses make_classes(const std::string& prefix,
                        size_t num_classes,
                        size_t methods_per_class) {
  DexClasses classes;
  for (size_t i = 0; i < num_classes; ++i) {
    classes.push_back(
        make_class("L" + prefix + std::to_string(i) + ";", methods_per_class));
  }
  return classes;
}

void check(DexStoresVector& stores) {
  ConfigFiles conf(Json::nullValue);
  PassManager mgr({}, conf);
  dex_limits_checker().run_checker(stores, conf, mgr, /* established */ true);
}

// The message of the failed check of `stores`, or "" when it passes.
std::string failure_message(DexStoresVector& stores) {
  try {
    check(stores);
  } catch (const RedexException& e) {
    return e.what();
  }
  return "";
}

bool has_method(const redex_properties::DexLimitsChecker::DexData& data,
                const std::string& name) {
  const auto* method = DexMethod::get_method(name);
  return std::find(data.methods.begin(), data.methods.end(), method) !=
         data.methods.end();
}

// More method refs than one dex can hold, in classes of 1,000 methods.
constexpr size_t kOverflowingClasses = kMaxMethodRefs / 1000 + 2;

} // namespace

TEST_F(DexLimitsCheckerTest, dexes_within_the_limits_pass) {
  dex_limits_checker().m_data.clear();
  DexStore root("classes");
  root.add_classes(make_classes("Root0_", 3, 100));
  root.add_classes(make_classes("Root1_", 3, 100));
  DexStore other("other");
  other.add_classes(make_classes("Other0_", 3, 100));
  DexStoresVector stores{root, other};

  EXPECT_EQ(failure_message(stores), "");

  // The record holds every ref of every dex of each store, in dex order.
  const auto& data = dex_limits_checker().m_data;
  ASSERT_EQ(data.size(), 2u);
  ASSERT_EQ(data.at("classes").size(), 2u);
  ASSERT_EQ(data.at("other").size(), 1u);
  EXPECT_EQ(data.at("classes")[0].methods.size(), 300u);
  EXPECT_EQ(data.at("classes")[1].methods.size(), 300u);
  EXPECT_EQ(data.at("other")[0].methods.size(), 300u);
  EXPECT_TRUE(has_method(data.at("classes")[0], "LRoot0_2;.m99:()V"));
  EXPECT_FALSE(has_method(data.at("classes")[0], "LRoot1_0;.m0:()V"));
  EXPECT_TRUE(has_method(data.at("classes")[1], "LRoot1_0;.m0:()V"));
  EXPECT_FALSE(has_method(data.at("classes")[1], "LRoot0_0;.m0:()V"));
  EXPECT_TRUE(has_method(data.at("other")[0], "LOther0_1;.m50:()V"));
}

// Before init-class lowering, an `init-class` of a class whose static
// initializer has side effects demands one of that class's static fields in
// the dex, unless the dex already refers to one; the record keeps that demand.
TEST_F(DexLimitsCheckerTest, pending_init_class_refs_are_recorded) {
  dex_limits_checker().m_data.clear();
  create_object_class();
  auto* demanded_type = DexType::make_type("LDemanded;");
  ClassCreator demanded_creator(demanded_type);
  demanded_creator.set_super(type::java_lang_Object());
  auto* clinit = DexMethod::make_method("LDemanded;.<clinit>:()V")
                     ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_CONSTRUCTOR,
                                     /* is_virtual */ false);
  clinit->set_code(assembler::ircode_from_string(R"((
    (invoke-static () "Lunknown;.unknown:()V")
    (return-void)
  ))"));
  demanded_creator.add_method(clinit);
  demanded_creator.add_field(DexField::make_field("LDemanded;.f:I")
                                 ->make_concrete(ACC_PUBLIC | ACC_STATIC));
  auto* demanded_cls = demanded_creator.create();

  ClassCreator user_creator(DexType::make_type("LUser;"));
  user_creator.set_super(type::java_lang_Object());
  auto* use = DexMethod::make_method("LUser;.use:()V")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                  /* is_virtual */ false);
  use->set_code(assembler::ircode_from_string(R"((
    (init-class "LDemanded;")
    (return-void)
  ))"));
  user_creator.add_method(use);
  auto* user_cls = user_creator.create();

  DexStore root("classes");
  root.add_classes({user_cls});
  root.add_classes({demanded_cls});
  DexStoresVector stores{root};
  ASSERT_EQ(failure_message(stores), "");

  const auto& data = dex_limits_checker().m_data.at("classes");
  ASSERT_EQ(data.size(), 2u);
  EXPECT_EQ(data[0].pending_init_class_fields.size(), 1u);
  EXPECT_EQ(data[0].pending_init_class_fields.count(demanded_type), 1u);
  EXPECT_TRUE(data[1].pending_init_class_fields.empty());
  EXPECT_TRUE(data[1].pending_init_class_types.empty());
}

TEST_F(DexLimitsCheckerTest, overflows_are_reported_in_store_and_dex_order) {
  dex_limits_checker().m_data.clear();
  DexStore root("classes");
  root.add_classes(make_classes("Fits0_", 3, 100));
  root.add_classes(make_classes("Fits1_", 3, 100));
  DexStore other("other");
  other.add_classes(make_classes("Fits2_", 3, 100));
  DexStoresVector stores{root, other};
  ASSERT_EQ(failure_message(stores), "");

  // Overflow the second dex of the root store and the only dex of the other
  // store; the first dex of the root store still fits.
  auto& second_dex = stores[0].get_dexen()[1];
  for (auto* cls : make_classes("Big1_", kOverflowingClasses, 1000)) {
    second_dex.push_back(cls);
  }
  auto& other_dex = stores[1].get_dexen()[0];
  for (auto* cls : make_classes("Big2_", kOverflowingClasses, 1000)) {
    other_dex.push_back(cls);
  }

  auto message = failure_message(stores);
  auto first = message.find(
      "initial state adds too many method refs in dex classes2.dex\n");
  auto second = message.find(
      "initial state adds too many method refs in dex other2.dex\n");
  ASSERT_NE(first, std::string::npos) << message;
  ASSERT_NE(second, std::string::npos) << message;
  EXPECT_LT(first, second) << message;
  EXPECT_EQ(message.find("in dex classes.dex"), std::string::npos) << message;
  EXPECT_EQ(message.find("field refs"), std::string::npos) << message;
  EXPECT_EQ(message.find("type refs"), std::string::npos) << message;

  // The message names the method refs that are new since the previous check,
  // including those of the classes that did not fit, and none of the old ones.
  EXPECT_NE(message.find("Methods: "), std::string::npos) << message;
  auto last_big =
      "LBig1_" + std::to_string(kOverflowingClasses - 1) + ";.m0:()V";
  EXPECT_NE(message.find(last_big), std::string::npos) << message;
  EXPECT_EQ(message.find("LFits1_0;.m0:()V"), std::string::npos) << message;

  // The record of the failed check holds every class of an overflowing dex,
  // also those that did not fit.
  const auto& data = dex_limits_checker().m_data;
  EXPECT_EQ(data.at("classes")[0].methods.size(), 300u);
  EXPECT_EQ(data.at("classes")[1].methods.size(),
            300u + kOverflowingClasses * 1000);
  EXPECT_EQ(data.at("other")[0].methods.size(),
            300u + kOverflowingClasses * 1000);
}
