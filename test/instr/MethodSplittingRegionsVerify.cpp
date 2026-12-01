/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Checks that region splitting actually ran, for the instrumentation test
// beside it.
//
// The JUnit half runs the split code and asserts the results are right. On its
// own that proves nothing. Region splitting may never have fired, because a
// profile failed to resolve, a floor refused the shape, or a flag did not reach
// the pass. The methods are then simply unsplit, they still compute the right
// answers, and every assertion passes. The test would be green and empty.
//
// So this asserts the transformation happened, in the same build the JUnit half
// runs against.

#include "DexUtil.h"
#include "VerifyUtil.h"
#include <cstring>
#include <gtest/gtest.h>
#include <sstream>

namespace {
constexpr const char* CLASS =
    "Lcom/facebook/redextest/MethodSplittingRegionsTest;";

// Region splits are named `<base>$split$<kind>$region$<iteration>$<n>`. The
// `$region` discriminator keeps them distinguishable from suffix splits.
size_t count_region_splits(const DexClasses& classes, const char* base) {
  auto* cls = find_class_named(classes, CLASS);
  if (cls == nullptr) {
    return 0;
  }
  size_t n = 0;
  for (auto* m : cls->get_dmethods()) {
    const auto name = m->get_name()->str();
    if (name.find(base) == 0 && name.find("$split$") != std::string::npos &&
        name.find("$region") != std::string::npos) {
      n++;
    }
  }
  return n;
}

// What actually exists, so a failure below names the splits rather than their
// absence.
std::string split_inventory(const DexClass* cls) {
  std::ostringstream inventory;
  for (auto* m : cls->get_dmethods()) {
    const auto name = m->get_name()->str();
    if (name.find("$split$") == std::string::npos) {
      continue;
    }
    auto* c = m->get_dex_code();
    inventory
        << "\n    " << name << "  rtype=" << m->get_proto()->get_rtype()->str()
        << " tries=" << ((c != nullptr) ? c->get_tries().size() : 0)
        << " insns=" << ((c != nullptr) ? c->get_instructions().size() : 0);
  }
  return "\n  splits on this class:" + inventory.str();
}
} // namespace

// Checks the detectors themselves. The post-Redex check passes only when a
// split carries a backward branch, a try/catch or a non-void return, so first
// prove that these detectors see them in the pre-Redex `relocatedCycle`,
// `throwingRegion` and `liveOuts`. A detector that always answers "no" would
// look exactly like a feature that never moves anything.
TEST_F(PreVerify, DetectorsSeeWhatIsThere) {
  auto* cls = find_class_named(classes, CLASS);
  ASSERT_NE(cls, nullptr);
  bool saw_backward = false, saw_try = false, saw_nonvoid = false;
  for (auto* m : cls->get_dmethods()) {
    const auto name = m->get_name()->str();
    auto* code = m->get_dex_code();
    if (code == nullptr) {
      continue;
    }
    if (name == "relocatedCycle") {
      for (auto* insn : code->get_instructions()) {
        if (insn->has_offset() && insn->offset() < 0) {
          saw_backward = true;
        }
      }
    }
    if (name == "throwingRegion" && !code->get_tries().empty()) {
      saw_try = true;
    }
    if (name == "liveOuts" &&
        strcmp(m->get_proto()->get_rtype()->c_str(), "V") != 0) {
      saw_nonvoid = true;
    }
  }
  EXPECT_TRUE(saw_backward) << "the backward-branch detector cannot see the "
                               "loop in the original relocatedCycle, so its "
                               "verdict on the split means nothing";
  EXPECT_TRUE(saw_try) << "the try/catch detector cannot see the try in the "
                          "original throwingRegion";
  EXPECT_TRUE(saw_nonvoid) << "the return-type detector is broken";
}

TEST_F(PreVerify, RegionsNotYetSplit) {
  EXPECT_EQ(count_region_splits(classes, "relocatedCycle"), 0u);
  EXPECT_EQ(count_region_splits(classes, "liveOuts"), 0u);
  EXPECT_EQ(count_region_splits(classes, "throwingRegion"), 0u);
}

// With `region_cyclic` and `region_try_with_handler` off, the cycle and the
// throwing region are not splittable and this test fails. `liveOuts` is
// deliberately not part of that: returning values is a feature with no flag of
// its own, so it splits either way, and asserting otherwise would test the
// wrong thing.
TEST_F(PostVerify, EachMechanismActuallySplit) {
  auto* cls = find_class_named(classes, CLASS);
  ASSERT_NE(cls, nullptr);

  // Counting "a split exists for this method" is not enough: with
  // `region_cyclic` and `region_try_with_handler` off the counts stay positive,
  // because the padding inside each cold region splits on its own. A check
  // that cannot tell the feature from its padding certifies nothing.
  //
  // So each feature is identified by its structure in the split that holds it:
  //   cycle     a backward branch -- the moved loop
  //   throws    a try/catch -- the handler moved with the region
  //   results   a non-void return -- values are returned to the host
  bool cycle_split = false, throw_split = false, liveout_split = false;
  for (auto* m : cls->get_dmethods()) {
    const auto name = m->get_name()->str();
    if (name.find("$split$") == std::string::npos ||
        name.find("$region") == std::string::npos) {
      continue;
    }
    auto* code = m->get_dex_code();
    if (code == nullptr) {
      continue;
    }
    if (name.find("throwingRegion") == 0 && !code->get_tries().empty()) {
      throw_split = true;
    }
    if (name.find("liveOuts") == 0 &&
        strcmp(m->get_proto()->get_rtype()->c_str(), "V") != 0) {
      liveout_split = true;
    }
    if (name.find("relocatedCycle") == 0) {
      // A backward branch is a loop that survived the move.
      for (auto* insn : code->get_instructions()) {
        if (insn->has_offset() && insn->offset() < 0) {
          cycle_split = true;
          break;
        }
      }
    }
  }

  const std::string inv = split_inventory(cls);
  EXPECT_TRUE(cycle_split)
      << inv
      << "no region split of relocatedCycle contains a backward branch, so the "
         "loop was not relocated -- the JUnit assertions prove nothing about "
         "relocating a cycle";
  EXPECT_TRUE(throw_split)
      << inv
      << "no region split of throwingRegion carries a try/catch, so the "
         "handler did not travel with the region";
  EXPECT_TRUE(liveout_split)
      << inv
      << "no region split of liveOuts returns a value, so nothing is being "
         "marshaled back";
}
