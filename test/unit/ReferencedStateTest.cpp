/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <string>
#include <tuple>
#include <vector>

#include "Creators.h"
#include "DexClass.h"
#include "ReachableClasses.h"
#include "RedexTest.h"
#include "Show.h"

namespace {

class ReferencedStateTest : public RedexTest {};

} // namespace

// Whatever keep rule matched a member, or none, rooting it with set_root() or
// set_root_preserving_renamability() and then handing restore_keep() what
// save_keep() returned leaves its keep state exactly as it was. While rooted
// by set_root_preserving_renamability(), the member may be renamed exactly
// when it could be before.
TEST_F(ReferencedStateTest, restore_keep_undoes_set_root) {
  const std::vector<std::string> modifiers = {
      "", ",allowshrinking", ",allowobfuscation",
      ",allowshrinking,allowobfuscation"};
  Scope scope;
  std::string rules_text;
  // `LP0;` has no keep rule; `LP<i>;` for i > 0 has `-keep<modifiers[i - 1]>`.
  for (size_t i = 0; i <= modifiers.size(); ++i) {
    const auto name = "P" + std::to_string(i);
    ClassCreator cc(DexType::make_type("L" + name + ";"));
    cc.set_super(type::java_lang_Object());
    cc.add_field(
        DexField::make_field("L" + name + ";.x:I")->make_concrete(ACC_PUBLIC));
    scope.push_back(cc.create());
    if (i > 0) {
      rules_text +=
          "-keep" + modifiers[i - 1] + " class " + name + " { int x; }\n";
    }
  }
  apply_keep_rules(scope, rules_text);

  // {can_delete, can_rename, root} that each rule leaves, in the order above.
  const std::vector<std::tuple<bool, bool, bool>> expected = {
      {true, true, false},
      {false, false, true},
      {true, false, false},
      {false, true, true},
      {true, true, false}};

  auto check = [](auto* member, const std::tuple<bool, bool, bool>& before) {
    SCOPED_TRACE(show(member));
    ASSERT_EQ(keep_facts(member), before);
    const auto saved = member->rstate.save_keep();
    member->rstate.set_root();
    ASSERT_TRUE(root(member));
    ASSERT_FALSE(can_rename(member));
    member->rstate.restore_keep(saved);
    EXPECT_EQ(keep_facts(member), before);
  };
  auto check_preserving_renamability =
      [](auto* member, const std::tuple<bool, bool, bool>& before) {
        SCOPED_TRACE(show(member));
        ASSERT_EQ(keep_facts(member), before);
        const bool renamable_with_xml = can_rename_if_also_renaming_xml(member);
        const auto saved = member->rstate.save_keep();
        member->rstate.set_root_preserving_renamability();
        ASSERT_TRUE(root(member));
        ASSERT_EQ(can_rename(member), std::get<1>(before));
        ASSERT_EQ(can_rename_if_also_renaming_xml(member), renamable_with_xml);
        member->rstate.restore_keep(saved);
        EXPECT_EQ(keep_facts(member), before);
        EXPECT_EQ(can_rename_if_also_renaming_xml(member), renamable_with_xml);
      };
  for (size_t i = 0; i < scope.size(); ++i) {
    check(scope[i], expected[i]);
    check(scope[i]->get_ifields().front(), expected[i]);
    check_preserving_renamability(scope[i], expected[i]);
    check_preserving_renamability(scope[i]->get_ifields().front(), expected[i]);
  }
}
