/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "AccessMarking.h"
#include "Creators.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexTest.h"

namespace {

// An interface `LA;` with a default method `m()`, and a class `LD;` that
// implements it and extends `super_type`.
struct Classes {
  DexClass* a;
  DexMethod* a_m;
  DexClass* d;
};

Classes make_classes(const DexType* super_type) {
  create_object_class();
  ClassCreator a_creator(DexType::make_type("LA;"));
  a_creator.set_super(type::java_lang_Object());
  a_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* a_m = DexMethod::make_method("LA;.m:()V")
                  ->make_concrete(ACC_PUBLIC,
                                  assembler::ircode_from_string(R"((
                                    (load-param-object v0)
                                    (return-void)
                                  ))"),
                                  /* is_virtual */ true);
  a_creator.add_method(a_m);
  auto* a = a_creator.create();

  ClassCreator d_creator(DexType::make_type("LD;"));
  d_creator.set_super(const_cast<DexType*>(super_type));
  d_creator.set_access(ACC_PUBLIC);
  d_creator.add_interface(a->get_type());
  auto* d = d_creator.create();
  return {a, a_m, d};
}

void run_access_marking(const std::vector<DexClass*>& classes) {
  AccessMarkingPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  DexStore store("classes");
  store.add_classes(classes);
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  manager.run_passes(stores, config);
}

} // namespace

class AccessMarkingMissingInheritanceTest : public RedexTest {};

TEST_F(AccessMarkingMissingInheritanceTest, finalizes_default_method) {
  auto classes = make_classes(type::java_lang_Object());

  run_access_marking({classes.a, classes.d});

  EXPECT_TRUE(is_final(classes.a_m));
}

TEST_F(AccessMarkingMissingInheritanceTest,
       keeps_default_method_a_missing_superclass_may_override) {
  // `LMissing;` has no definition and may declare `m()`, which `D` then
  // inherits as its implementation of `A.m()`.
  auto classes = make_classes(DexType::make_type("LMissing;"));

  run_access_marking({classes.a, classes.d});

  EXPECT_FALSE(is_final(classes.a_m));
}
