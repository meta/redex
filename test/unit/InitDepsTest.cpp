/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "IRAssembler.h"
#include "InitDeps.h"
#include "RedexTest.h"
#include "Show.h"
#include "Walkers.h"

namespace {

// A class with an int field `x` whose <clinit> copies the field `x` of each
// class in `reads`.
DexClass* make_class(const std::string& name,
                     const std::vector<std::string>& reads) {
  std::string clinit_body;
  for (const auto& read : reads) {
    clinit_body += "(sget \"" + read + ";.x:I\") (move-result-pseudo v0) ";
    clinit_body += "(sput v0 \"" + name + ";.x:I\") ";
  }
  auto* cls = assembler::class_from_string(
      "(class (public) \"" + name + ";\" (field (public static) \"" + name +
      ";.x:I\") (method (static "
      "constructor) \"" +
      name + ";.<clinit>:()V\" (" + clinit_body + "(return-void))))");
  walk::code(Scope{cls}, [](DexMethod*, IRCode& code) { code.build_cfg(); });
  return cls;
}

std::vector<std::string> names(const Scope& classes) {
  std::vector<std::string> result;
  result.reserve(classes.size());
  for (const auto* cls : classes) {
    result.emplace_back(show(cls));
  }
  return result;
}

} // namespace

class InitDepsTest : public RedexTest {};

// Synthetic example:
//   class A { static int x = B.x; }
//   class B { static int x = A.x; }
//   class C { static int x = A.x; }
//   class D { static int x; }
//   class E { static int x = D.x; }
// A and B form a cycle in which both have a dependency, so no class without
// dependencies leads to them. They and C, which depends on them, are left out.
TEST_F(InitDepsTest, rootlessCycleAndItsDependentAreLeftOut) {
  auto* a = make_class("LA", {"LB"});
  auto* b = make_class("LB", {"LA"});
  auto* c = make_class("LC", {"LA"});
  auto* d = make_class("LD", {});
  auto* e = make_class("LE", {"LD"});

  auto order = init_deps::reverse_tsort_by_clinit_deps({a, b, c, d, e});

  EXPECT_EQ(names(order.ordered), (std::vector<std::string>{"LD;", "LE;"}));
  EXPECT_EQ(names(order.left_out),
            (std::vector<std::string>{"LA;", "LB;", "LC;"}));
  EXPECT_EQ(order.init_cycles, 1);
}

// Synthetic example:
//   class R { static int x; }
//   class A { static int x = R.x + B.x; }
//   class B { static int x = R.x + A.x; }
//   class C { static int x = A.x; }
// The cycle is reachable from R through both of its classes. It and C, which
// depends on it, are left out.
TEST_F(InitDepsTest, reachableCycleAndItsDependentAreLeftOut) {
  auto* r = make_class("LR", {});
  auto* a = make_class("LA", {"LR", "LB"});
  auto* b = make_class("LB", {"LR", "LA"});
  auto* c = make_class("LC", {"LA"});

  auto order = init_deps::reverse_tsort_by_clinit_deps({c, b, a, r});

  EXPECT_EQ(names(order.ordered), (std::vector<std::string>{"LR;"}));
  EXPECT_EQ(names(order.left_out),
            (std::vector<std::string>{"LC;", "LB;", "LA;"}));
  EXPECT_EQ(order.init_cycles, 1);
}

// Synthetic example:
//   class A { static int x = B.x + C.x; }
//   class B { static int x = C.x; }
//   class C { static int x; }
TEST_F(InitDepsTest, acyclicClassesComeAfterTheirDependencies) {
  auto* a = make_class("LA", {"LB", "LC"});
  auto* b = make_class("LB", {"LC"});
  auto* c = make_class("LC", {});

  auto order = init_deps::reverse_tsort_by_clinit_deps({a, b, c});

  EXPECT_EQ(names(order.ordered),
            (std::vector<std::string>{"LC;", "LB;", "LA;"}));
  EXPECT_TRUE(order.left_out.empty());
  EXPECT_EQ(order.init_cycles, 0);
}
