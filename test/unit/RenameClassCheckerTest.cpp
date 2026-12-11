/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "RenameClassChecker.h"

#include <gtest/gtest.h>
#include <vector>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexStore.h"
#include "PassManager.h"
#include "RedexException.h"
#include "RedexTest.h"

class RenameClassCheckerTest : public RedexTest {};

namespace {

// One checker for the whole process, because a checker registers itself in
// the global checker registry for the life of the process.
redex_properties::RenameClassChecker& rename_class_checker() {
  static redex_properties::RenameClassChecker checker;
  return checker;
}

// Runs the established checker over one dex holding new classes with the
// given names, in that order.
void check_dex(const std::vector<const char*>& names) {
  std::vector<DexClass*> classes;
  for (const auto* name : names) {
    ClassCreator creator(DexType::make_type(name));
    creator.set_super(type::java_lang_Object());
    classes.push_back(creator.create());
  }
  DexStore store("classes");
  store.add_classes(classes);
  DexStoresVector stores{store};
  ConfigFiles conf(Json::nullValue);
  PassManager mgr({}, conf);
  rename_class_checker().run_checker(stores, conf, mgr,
                                     /* established */ true);
}

} // namespace

// Renamed classes of a dex must have increasing indices, whatever their
// package letter.
TEST_F(RenameClassCheckerTest, renamed_classes_of_any_letter_are_ordered) {
  EXPECT_NO_THROW(check_dex({"LT/0Aa;", "LT/0Ab;"}));
  EXPECT_THROW(check_dex({"LT/0Ad;", "LT/0Ac;"}), RedexException);
  EXPECT_THROW(check_dex({"LX/0Af;", "LX/0Ae;"}), RedexException);
}
