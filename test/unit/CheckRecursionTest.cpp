/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "CheckRecursion.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexTest.h"

class CheckRecursionTest : public RedexTest {};

namespace {

// `LNode;.visit:(LNode;)V` calls itself once for each of four children, which
// is the default `bad_recursion_count`, and has no catch block.
constexpr const char* VISIT_CODE = R"((
  (load-param-object v0)
  (if-eqz v0 :end)
  (iget-object v0 "LNode;.a:LNode;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LNode;.visit:(LNode;)V")
  (iget-object v0 "LNode;.b:LNode;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LNode;.visit:(LNode;)V")
  (iget-object v0 "LNode;.c:LNode;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LNode;.visit:(LNode;)V")
  (iget-object v0 "LNode;.d:LNode;")
  (move-result-pseudo-object v1)
  (invoke-static (v1) "LNode;.visit:(LNode;)V")
  (:end)
  (return-void)
))";

// Runs the pass over `LNode;.visit:(LNode;)V` and returns it.
DexMethod* run_pass_on_visit(bool no_optimizations) {
  ClassCreator creator(DexType::make_type("LNode;"));
  creator.set_super(type::java_lang_Object());
  auto* visit = DexMethod::make_method("LNode;.visit:(LNode;)V")
                    ->make_concrete(ACC_PUBLIC | ACC_STATIC,
                                    assembler::ircode_from_string(VISIT_CODE),
                                    /* is_virtual */ false);
  if (no_optimizations) {
    visit->rstate.set_no_optimizations();
  }
  creator.add_method(visit);

  CheckRecursionPass pass;
  PassManager manager({&pass});
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  DexStore store("classes");
  store.add_classes({creator.create()});
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));
  manager.run_passes(stores, config);
  return visit;
}

} // namespace

TEST_F(CheckRecursionTest, pass_patches_bad_recursion) {
  auto* visit = run_pass_on_visit(/* no_optimizations */ false);
  EXPECT_NE(assembler::to_string(visit->get_code()).find("move-exception"),
            std::string::npos);
}

TEST_F(CheckRecursionTest, pass_keeps_no_optimizations_method) {
  auto* visit = run_pass_on_visit(/* no_optimizations */ true);
  auto expected = assembler::ircode_from_string(VISIT_CODE);
  EXPECT_EQ(assembler::to_string(visit->get_code()),
            assembler::to_string(expected.get()));
}
