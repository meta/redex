/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <boost/regex.hpp>

#include "verify/VerifyUtil.h"

TEST_F(PreVerify, MergeablesExist) {
  auto* cls_1 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$1;");
  auto* cls_2 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$2;");
  auto* cls_3 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$3;");
  auto* cls_4 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$4;");
  auto* cls_5 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$5;");
  ASSERT_NE(cls_1, nullptr);
  ASSERT_NE(cls_2, nullptr);
  ASSERT_NE(cls_3, nullptr);
  ASSERT_NE(cls_4, nullptr);
  ASSERT_NE(cls_5, nullptr);

  // External default case
  auto* cls_6 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$6;");
  auto* cls_7 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$7;");
  ASSERT_NE(cls_6, nullptr);
  ASSERT_NE(cls_7, nullptr);
}

TEST_F(PostVerify, MergeablesRemoval) {
  auto* cls_1 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$1;");
  auto* cls_2 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$2;");
  auto* cls_3 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$3;");
  auto* cls_4 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$4;");
  auto* cls_5 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$5;");
  verify_class_merged(cls_1);
  verify_class_merged(cls_2);
  verify_class_merged(cls_3);
  verify_class_merged(cls_4);
  verify_class_merged(cls_5);

  // External default case
  auto* cls_6 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$6;");
  auto* cls_7 = find_class_named(
      classes, "Lcom/facebook/redextest/AnonymousClassMergingTest$7;");
  verify_class_merged(cls_6);
  // $7 is the only comparator that overrides the library default method
  // Comparator.reversed(). The input is dex 035, where a merged class cannot
  // fall back to an interface default method, so class merging splits $7 from
  // the comparators that inherit reversed(). Its part is below
  // global_min_count, so $7 stays unmerged and keeps its override.
  // ClassMergingDefaultMethodTest covers the dex 037 fallback.
  ASSERT_NE(cls_7, nullptr);
  EXPECT_NE(find_vmethod_named(*cls_7, "reversed"), nullptr);
}

// The input is dex 035, where an invoke-super must not name an interface
// method (see DexVersion.h), so no class may invoke-super a method of an
// interface it implements, such as a merged comparator's Comparator.reversed().
TEST_F(PostVerify, NoInvokeSuperToAnInterfaceMethod) {
  for (const auto* cls : classes) {
    UnorderedSet<const DexType*> interfaces;
    for (const auto* c = cls; c != nullptr;
         c = c->get_super_class() == nullptr
                 ? nullptr
                 : type_class(c->get_super_class())) {
      for (const auto* intf : *c->get_interfaces()) {
        interfaces.insert(intf);
      }
    }
    for (auto* method : cls->get_all_methods()) {
      if (method->get_dex_code() == nullptr) {
        continue;
      }
      method->balloon();
      for (const auto& mie : InstructionIterable(method->get_code())) {
        if (mie.insn->opcode() == OPCODE_INVOKE_SUPER) {
          EXPECT_FALSE(interfaces.contains(mie.insn->get_method()->get_class()))
              << show(method) << ": " << show(mie.insn);
        }
      }
    }
  }
}

TEST_F(PostVerify, InterfaceMethodsOnShape) {
  boost::regex shape_name_pattern(
      "^Lcom/facebook/redex/AnonInterface1Shape_S0100000_\\w+;$");
  auto* shape =
      find_class_named(classes, [&shape_name_pattern](const char* name) {
        return boost::regex_match(name, shape_name_pattern);
      });
  ASSERT_NE(shape, nullptr) << "Not find merged shape for Interface1\n";
  auto* magic1 = find_vmethod_named(*shape, "magic1");
  ASSERT_NE(magic1, nullptr);
  auto* magic2 = find_vmethod_named(*shape, "magic2");
  ASSERT_NE(magic2, nullptr);

  boost::regex comparator_shape_name_pattern(
      "^Lcom/facebook/redex/AnonComparatorShape_S0100000_\\w+;$");
  shape = find_class_named(
      classes, [&comparator_shape_name_pattern](const char* name) {
        return boost::regex_match(name, comparator_shape_name_pattern);
      });
  ASSERT_NE(shape, nullptr) << "Not find merged shape for Comparator\n";
  // None of the comparators merged into the shape overrides reversed().
  EXPECT_EQ(find_vmethod_named(*shape, "reversed"), nullptr);
}
