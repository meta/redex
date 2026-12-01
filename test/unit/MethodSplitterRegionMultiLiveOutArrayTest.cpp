/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Returning two or more values from a region in an `int[]` or `float[]`
// (`region_multi_primitive_array`), in an `Object[]` of references
// (`region_multi_object_array`), boxed into an `Object[]`
// (`region_multi_boxed_array`) or in a `long[]` or `double[]`
// (`region_multi_wide_array`), and how such a region ranks against a suffix
// taking the same cold code.

#include <gtest/gtest.h>

#include <algorithm>
#include <limits>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "ControlFlow.h"
#include "Creators.h"
#include "DexClass.h"
#include "IRInstruction.h"
#include "IROpcode.h"
#include "MethodSplitterTestFixture.h"
#include "MethodSplittingConfig.h"
#include "RedexTest.h"
#include "Show.h"
#include "SplitNetSaving.h"
#include "TypeUtil.h"

namespace mt = method_splitting_test;
namespace msi = method_splitting_impl;

class MethodSplitterRegionMultiLiveOutArrayTest : public RedexTest {};

namespace {

// The rest of the method after the region. The host keeps it for the path that
// skips the region, so a suffix taking the region's cold code has to copy it.
std::string rest() { return mt::hotContinuation(3 * mt::kRealisticCodeUnits); }

// The class of the reference results that the fixtures below return through an
// `Object[]`. The call block casts each one back, and it may not cast to a
// class Redex has no definition of (`type::can_name_type`). These tests load no
// Android framework, so `java.lang.String` has no definition here; an app class
// of the host's package does.
constexpr const char* kValue = "LValue;";
DexClass* valueClass() {
  auto* cls = type_class(DexType::make_type(kValue));
  return cls != nullptr ? cls : mt::defineInStoreClass(kValue);
}

// A hot prefix, a cold region and its continuation, with `n_lo` int results
// v1..v<n_lo>. Each is defined in the hot prefix, so it also has a value on the
// path that skips the region. The cold region redefines each one and the
// continuation reads it, which makes it a result. `producer` is the opcode of
// the cold redefinitions (default `add-int`).
std::string multiLiveOutFixture(size_t n_lo,
                                size_t body_instrs = 60,
                                std::string_view producer = "add-int",
                                bool with_rest = true) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (const v" << (1 + i) << " 0)\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
  oss << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (" << producer << " v" << (1 + i) << " v0 v0)\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (add-int v0 v0 v" << (1 + i) << ")\n";
  }
  if (with_rest) {
    oss << rest();
  }
  oss << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results: an int in v1 and a float in v2 (from
// `int-to-float`). No one primitive array holds both, so they must not be
// returned in one.
std::string mixedLiveOutFixture(size_t body_instrs = 20) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (int-to-float v2 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-float v2 v2 v2)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results, each the result of a call, so each has exactly
// the callee's return type `rtype`. After the region, each is passed to a call
// that takes that same type. With `I`, an `int[]` carries them; this is the
// control. With `Z`, the region must be refused: the array would hand the host
// an int where it needs a boolean.
std::string calledLiveOutFixture(std::string_view rtype,
                                 size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (invoke-static () \"LFoo;.make:()"
      << rtype << "\")\n"
      << "  (move-result v1)\n"
      << "  (invoke-static () \"LFoo;.make:()" << rtype << "\")\n"
      << "  (move-result v2)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (invoke-static (v1) \"LFoo;.take:(" << rtype << ")V\")\n"
      << "  (invoke-static (v2) \"LFoo;.take:(" << rtype << ")V\")\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// `multiLiveOutFixture(2)`, but once its int value is dead, the result register
// v1 is reused outside the region to hold an object: the reused-spill-slot
// shape. The two live ranges do not overlap, and register allocation renumbers
// them apart before it gives each one a class.
std::string intLiveOutReusedAsObjectFixture(size_t body_instrs = 60) {
  std::string code = multiLiveOutFixture(2, body_instrs);
  const std::string tail = rest() + "  (return-void)\n)\n";
  auto at = code.rfind(tail);
  always_assert(at != std::string::npos);
  return code.substr(0, at) +
         "  (sget-object \"LFoo;.s:Ljava/lang/String;\")\n"
         "  (move-result-pseudo-object v1)\n"
         "  (invoke-virtual (v1) \"Ljava/lang/Object;.hashCode:()I\")\n"
         "  (move-result v3)\n" +
         tail;
}

// TWO cold regions that share one entry block, and so share the one hot-cold
// suffix that starts there.
//
// A hot prefix branches on v0 into two separate cold bodies that both continue
// at the same label. Each cold body redefines the same two ints its
// continuation reads, so each is a region candidate of its own with two
// results.
std::string sameEntryTwoRegionFixture(size_t body_instrs = 60,
                                      size_t tail_instrs = 0) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v1 0)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :second)\n"
      // first cold region
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (goto :rejoin)\n"
      // second cold region, same two results, same continuation
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (add-int v1 v0 v0)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-int v0 v0 v2)\n"
      // A COLD tail after the regions, shared by both paths. Empty by default;
      // `tail_instrs` adds code only the suffix takes.
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n"
      << mt::sputChain(tail_instrs, "") << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has two results: v1 gets a `byte` from a call in the region and v2
// an `int`. On the path that skips the region, v1 holds what `host` returns, a
// value of type `host_rtype`. After the region, both are added as `int`s.
std::string narrowLiveOutFixture(std::string_view host_rtype) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (invoke-static () \"LFoo;.host:()" << host_rtype << "\")\n"
      << "  (move-result v1)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "") << "  (invoke-static () \"LFoo;.make:()B\")\n"
      << "  (move-result v1)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v1)\n"
      << "  (add-int v0 v0 v2)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// A hot-cold-hot method whose region has `n_lo` results of class `kValue`. Each
// vN (1..n_lo) is read with `sget-object` on the hot prefix, so it is defined
// on the path that bypasses the region. The cold region redefines it, and the
// continuation stores it with `sput-object`.
std::string objArrayFixture(size_t n_lo, size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto define_los = [&]() {
    for (size_t i = 0; i < n_lo; i++) {
      oss << "  (sget-object \"LFoo;.s:" << kValue << "\")\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  define_los();
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  define_los();
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (sput-object v" << (1 + i) << " \"LFoo;.f" << i << ":" << kValue
        << "\")\n";
  }
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has one `kValue` result and one int result: a mix of object and
// primitive, which neither a primitive array nor an `Object[]` may carry.
std::string objPrimMixedFixture(size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (sget-object \"LFoo;.s:" << kValue << "\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "") << "  (sget-object \"LFoo;.s:" << kValue
      << "\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (sput-object v1 \"LFoo;.f0:" << kValue << "\")\n"
      << "  (add-int v0 v0 v2)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has `n_lo` reference results whose producers give bare
// `java.lang.Object`: both the hot prefix and the cold region read them with
// `aget-object` from an `Object[]`. With `subtype_demand` the continuation uses
// them as String receivers; without it, it stores them as `Object`.
std::string objBareObjectSupplyFixture(size_t n_lo,
                                       bool subtype_demand,
                                       size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto define_los = [&]() {
    oss << "  (sget-object \"LFoo;.arr:[Ljava/lang/Object;\")\n"
        << "  (move-result-pseudo-object v20)\n";
    for (size_t i = 0; i < n_lo; i++) {
      oss << "  (const v21 " << i << ")\n"
          << "  (aget-object v20 v21)\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  define_los();
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  define_los();
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    if (subtype_demand) {
      oss << "  (invoke-virtual (v" << (1 + i)
          << ") \"Ljava/lang/String;.length:()I\")\n"
          << "  (move-result v0)\n";
    } else {
      oss << "  (sput-object v" << (1 + i)
          << " \"LFoo;.sink:Ljava/lang/Object;\")\n";
    }
  }
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region's reference results are produced as `kValue`, and the
// continuation only tests them with `if-eqz`. Those uses require no class, so
// nothing refuses the region, and the call block casts each element back to
// `kValue`.
std::string objNoDemandConcreteSupplyFixture(size_t n_lo,
                                             size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto define_los = [&]() {
    for (size_t i = 0; i < n_lo; i++) {
      oss << "  (sget-object \"LFoo;.s:" << kValue << "\")\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  define_los();
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  define_los();
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (if-eqz v" << (1 + i) << " :done)\n";
  }
  oss << "  (:done)\n" << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// `LIface;` and `LSubIface;` (which extends it) are interfaces; `LImpl;` is a
// class that implements `LIface;`. All are in the store.
struct InterfaceClasses {
  DexClass* iface;
  DexClass* sub_iface;
  DexClass* impl;
  std::vector<DexClass*> all() const { return {iface, sub_iface, impl}; }
};
InterfaceClasses makeInterfaceClasses() {
  auto make_interface = [](std::string_view name, DexType* super_iface) {
    ClassCreator cc(DexType::make_type(std::string(name)));
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
    if (super_iface != nullptr) {
      cc.add_interface(super_iface);
    }
    return cc.create();
  };
  auto* iface = make_interface("LIface;", nullptr);
  auto* sub_iface = make_interface("LSubIface;", iface->get_type());
  ClassCreator impl_creator(DexType::make_type("LImpl;"));
  impl_creator.set_super(type::java_lang_Object());
  impl_creator.add_interface(iface->get_type());
  return {iface, sub_iface, impl_creator.create()};
}

// The region has `n_lo` reference results read from static fields of type
// `supply`, on the hot prefix and again in the cold region. After the region
// each is used only as the receiver of the interface method `LIface;.m()`, or,
// given a `sink_type`, only stored to a static field of that type.
std::string interfaceDemandFixture(size_t n_lo,
                                   std::string_view supply,
                                   std::string_view sink_type = "",
                                   size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto define_los = [&]() {
    for (size_t i = 0; i < n_lo; i++) {
      oss << "  (sget-object \"LFoo;.p" << i << ":" << supply << "\")\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  define_los();
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  define_los();
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    if (sink_type.empty()) {
      oss << "  (invoke-interface (v" << (1 + i) << ") \"LIface;.m:()V\")\n";
    } else {
      oss << "  (sput-object v" << (1 + i) << " \"LFoo;.q" << i << ":"
          << sink_type << "\")\n";
    }
  }
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// The region has `n_lo` reference results read from static fields of type
// `supply`, on the hot prefix and again in the cold region, and each is passed
// after the region to the static method `take`.
std::string takeDemandFixture(size_t n_lo,
                              std::string_view supply,
                              std::string_view take,
                              size_t body_instrs = 60) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto define_los = [&]() {
    for (size_t i = 0; i < n_lo; i++) {
      oss << "  (sget-object \"LFoo;.p" << i << ":" << supply << "\")\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  define_los();
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  define_los();
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (invoke-static (v" << (1 + i) << ") \"" << take << "\")\n";
  }
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// A class or interface `name`, of package `p1`, which the host in the default
// package can name in a `check-cast` only when it is public.
DexClass* makeP1Type(std::string_view name, bool interface, bool is_public) {
  ClassCreator cc(DexType::make_type(std::string(name)));
  cc.set_super(type::java_lang_Object());
  cc.set_access(static_cast<DexAccessFlags>(
      (is_public ? ACC_PUBLIC : 0) |
      (interface ? (ACC_INTERFACE | ACC_ABSTRACT) : 0)));
  return cc.create();
}

std::vector<const DexType*> launchpadCastTargets(DexMethod* m) {
  std::vector<const DexType*> targets;
  for (auto* b : m->get_code()->cfg().blocks()) {
    bool is_launchpad = false;
    for (auto& mie : *b) {
      if (mie.type == MFLOW_OPCODE &&
          mie.insn->opcode() == OPCODE_AGET_OBJECT) {
        is_launchpad = true;
        break;
      }
    }
    if (!is_launchpad) {
      continue;
    }
    for (auto& mie : *b) {
      if (mie.type == MFLOW_OPCODE && mie.insn->opcode() == OPCODE_CHECK_CAST) {
        targets.push_back(mie.insn->get_type());
      }
    }
  }
  return targets;
}

} // namespace

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       FlagOffRejectsMultipleLiveOuts) {
  // Without the flag, a region with two results is refused (no split).
  auto off = mt::without({"region_multi_primitive_array"});
  auto res = mt::runSplitter("(I)V", multiLiveOutFixture(2), off);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, AdmitsTwoIntReturnsIntArray) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

// The region returning two values competes on net saving with the terminal
// suffix that takes the same cold body. The host keeps the code after the
// region for the path that skips it, so the suffix's split has to copy that
// code. With a large continuation, the copy costs more than the region's array
// packing and unpacking; with a cheap one, it costs less.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_RegionWinsOverASuffixCopyingALargeContinuation) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 1u) << mt::splitSignature(res);
  for (auto* split : res.suffix_splits) {
    EXPECT_EQ(split->str().find("$hot_cold"), std::string::npos)
        << mt::splitSignature(res);
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_SuffixWinsWhenTheContinuationIsCheap) {
  auto res = mt::runSplitter(
      "(I)V", multiLiveOutFixture(2, 60, "add-int", /*with_rest=*/false),
      mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::splitSignature(res);
  EXPECT_EQ(res.suffix_splits.size(), 1u) << mt::splitSignature(res);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ChargesOneArrayEpiloguePerReturnBlock) {
  // Every block that leaves the region gets its own return block that builds
  // and returns the array: `new-array`, one `aput` per element,
  // `return-object`. The model charges each such block as emitted. The passes
  // after this one may fold identical blocks; the charge does not predict them.
  // Here the two exiting blocks are both arms of a cold diamond, added after
  // the producers, each going to the continuation.
  const auto one_edge = multiLiveOutFixture(2);
  auto two_edges = one_edge;
  const std::string rejoin = "  (:rejoin)\n";
  const auto at = two_edges.find(rejoin);
  ASSERT_NE(at, std::string::npos);
  two_edges.insert(at,
                   "  (if-nez v0 :arm)\n"
                   "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n" +
                       mt::sputChain(5, "epiA") +
                       "  (goto :rejoin)\n"
                       "  (:arm)\n"
                       "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n" +
                       mt::sputChain(5, "epiB"));
  const auto cfg = mt::regionTestConfig();
  // The region's dex growth outside its return blocks: the split's metadata
  // and its one load-param; in the call block, `invoke; move-result-object`, an
  // `aget` of each element at its index, and the `goto` to the continuation.
  size_t call = cfg.net_cu_method_metadata + cfg.net_cu_load_param +
                msi::opcode_code_units(OPCODE_INVOKE_STATIC) +
                msi::opcode_code_units(OPCODE_MOVE_RESULT_OBJECT) +
                msi::opcode_code_units(OPCODE_GOTO);
  // Each return block: `new-array` of two, an `aput` of each element at its
  // index, and `return-object`.
  size_t epilogue = instruction_lowering::const_code_units(OPCODE_CONST, 2) +
                    msi::opcode_code_units(OPCODE_NEW_ARRAY) +
                    msi::opcode_code_units(OPCODE_RETURN_OBJECT);
  for (int64_t i = 0; i < 2; i++) {
    call += instruction_lowering::const_code_units(OPCODE_CONST, i) +
            msi::opcode_code_units(OPCODE_AGET);
    epilogue += instruction_lowering::const_code_units(OPCODE_CONST, i) +
                msi::opcode_code_units(OPCODE_APUT);
  }
  for (const auto& [code, blocks] : std::vector<std::pair<std::string, size_t>>{
           {one_edge, 1}, {two_edges, 2}}) {
    auto res = mt::runSplitter("(I)V", code, cfg, "LEpi");
    ASSERT_EQ(res.region_splits.size(), 1u) << code;
    EXPECT_EQ(mt::countReturns(res.region_splits.front()), blocks) << code;
    const auto terms = mt::firstNetSaving(mt::runSplitter("(I)V", code, cfg));
    ASSERT_TRUE(terms.has_value()) << "the region was never evaluated";
    EXPECT_EQ(terms->dex_added, static_cast<int64_t>(call + blocks * epilogue))
        << code;
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, AdmitsThreeInt) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(3), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, MixedCategoryRejected) {
  // An int and a float are in different array categories, so no primitive array
  // carries them. With boxing on, a boxed `Object[]` would.
  auto res = mt::runSplitter("(I)V", mixedLiveOutFixture(),
                             mt::without({"region_multi_boxed_array"}));
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       CallProducedIntLiveOutsAdmitted) {
  // Control for the case below: identical shape, results typed exactly `int`,
  // so the only difference there is the narrower type.
  auto res = mt::runSplitter("(I)V", calledLiveOutFixture("I"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NarrowIntFamilyLiveOutsRejected) {
  // `boolean` results share the int category, but the generic `aput`/`aget`
  // round-trip hands them back as ints. Returning them through an `int[]` would
  // fail verification at the host's first narrow use, so they are refused
  // instead. With boxing on, a boxed `Object[]` would carry them.
  auto res = mt::runSplitter("(I)V", calledLiveOutFixture("Z"),
                             mt::without({"region_multi_boxed_array"}));
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       MaxRegionOutputsCapsLiveOuts) {
  auto below = mt::regionTestConfig();
  below.max_region_outputs = 2;
  auto at = mt::regionTestConfig();
  at.max_region_outputs = 3;
  EXPECT_EQ(mt::runSplitter("(I)V", multiLiveOutFixture(3), below)
                .region_splits.size(),
            0u);
  EXPECT_EQ(
      mt::runSplitter("(I)V", multiLiveOutFixture(3), at).region_splits.size(),
      1u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, IsRegionSplitNeverHot) {
  auto res =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_FALSE(res.region_splits.empty());
  std::string name(res.region_splits.front()->str());
  EXPECT_NE(name.find("$region"), std::string::npos) << name;
  EXPECT_EQ(name.find("$hot$"), std::string::npos) << name;
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, DeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", multiLiveOutFixture(3),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

// Two regions sharing an entry with their terminal suffix: whatever wins,
// something splits, and the outcome does not depend on the run.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NetRanking_SameEntryCandidatesSplitDeterministically) {
  auto config = mt::regionTestConfig();
  auto a = mt::runSplitter("(I)V", sameEntryTwoRegionFixture(), config);
  auto b = mt::runSplitter("(I)V", sameEntryTwoRegionFixture(), config);
  EXPECT_GT(a.region_splits.size() + a.suffix_splits.size(), 0u);
  EXPECT_EQ(mt::splitSignature(a), mt::splitSignature(b));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjRejectedWithoutObjectFlag) {
  // The primitive-array flag alone does not admit reference results.
  auto res = mt::runSplitter("(I)V", objArrayFixture(2),
                             mt::without({"region_multi_object_array"}), "LFoo",
                             {valueClass()});
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjAdmitsTwoObjectsReturnsObjectArray) {
  auto res = mt::runSplitter("(I)V", objArrayFixture(2), mt::regionTestConfig(),
                             "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, ObjSplitUsesAputObject) {
  auto res = mt::runSplitter("(I)V", objArrayFixture(2), mt::regionTestConfig(),
                             "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countOpcode(split, OPCODE_NEW_ARRAY), 1u);
  EXPECT_EQ(mt::countOpcode(split, OPCODE_APUT_OBJECT), 2u);
  EXPECT_EQ(mt::countOpcode(split, OPCODE_RETURN_OBJECT), 1u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjLaunchpadAgetObjectAndCheckCasts) {
  auto res = mt::runSplitter("(I)V", objArrayFixture(2), mt::regionTestConfig(),
                             "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* main = res.main_method;
  EXPECT_EQ(mt::countOpcode(main, OPCODE_MOVE_RESULT_OBJECT), 1u);
  EXPECT_EQ(mt::countOpcode(main, OPCODE_AGET_OBJECT), 2u);
  // One check-cast per result, to the exact class.
  EXPECT_EQ(launchpadCastTargets(main),
            (std::vector<const DexType*>{valueClass()->get_type(),
                                         valueClass()->get_type()}));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, ObjThreeObjects) {
  auto res = mt::runSplitter("(I)V", objArrayFixture(3), mt::regionTestConfig(),
                             "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(mt::countOpcode(res.region_splits.front(), OPCODE_APUT_OBJECT), 3u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjMixedWithPrimitiveRejected) {
  // An object and an int are a mixed category, which neither a primitive array
  // nor a plain `Object[]` takes. Only a boxed `Object[]` would, so its flag is
  // off.
  auto both = mt::without({"region_multi_boxed_array"});
  auto res = mt::runSplitter("(I)V", objPrimMixedFixture(), both, "LFoo",
                             {valueClass()});
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, ObjDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", objArrayFixture(3), mt::regionTestConfig(),
                           prefix, {valueClass()});
  });
  EXPECT_TRUE(ok);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjBroadObjectDemandSkipsNoOpCasts) {
  auto res = mt::runSplitter(
      "(I)V", objBareObjectSupplyFixture(2, /* subtype_demand */ false),
      mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_GE(mt::countOpcode(res.main_method, OPCODE_AGET_OBJECT), 2u);
  EXPECT_EQ(mt::countOpcode(res.main_method, OPCODE_CHECK_CAST), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjNoDemandKeepsConcreteSupplyType) {
  auto res = mt::runSplitter("(I)V", objNoDemandConcreteSupplyFixture(2),
                             mt::regionTestConfig(), "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  EXPECT_EQ(launchpadCastTargets(res.main_method),
            (std::vector<const DexType*>{valueClass()->get_type(),
                                         valueClass()->get_type()}));
}

// When the code after the region uses a reference result as an interface, its
// type is decided the same way with one result (the split's return type) and
// with two (the call block's `check-cast` target): any producer type already
// satisfies the interface and is kept, whether a class or an interface.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       InterfaceDemandKeepsTheSupplyType) {
  // Any reference satisfies an interface use, so the result is returned as the
  // type its producers give, with one result (the split's return type) and with
  // two (the call block's `check-cast` target, none for `Object`).
  auto classes = makeInterfaceClasses();
  for (std::string_view supply :
       {"LImpl;", "Ljava/lang/Object;", "LSubIface;"}) {
    SCOPED_TRACE(std::string(supply));
    const auto* supply_type = DexType::make_type(std::string(supply));
    auto one = mt::runSplitter("(I)V", interfaceDemandFixture(1, supply),
                               mt::regionTestConfig(), "LFoo", classes.all());
    ASSERT_EQ(one.region_splits.size(), 1u) << mt::describeSelection(one);
    EXPECT_EQ(one.region_splits.front()->get_proto()->get_rtype(), supply_type);
    auto two = mt::runSplitter("(I)V", interfaceDemandFixture(2, supply),
                               mt::regionTestConfig(), "LFoo", classes.all());
    ASSERT_EQ(two.region_splits.size(), 1u) << mt::describeSelection(two);
    const std::vector<const DexType*> expected_casts =
        supply_type == type::java_lang_Object()
            ? std::vector<const DexType*>{}
            : std::vector<const DexType*>{supply_type, supply_type};
    EXPECT_EQ(launchpadCastTargets(two.main_method), expected_casts);
    for (const auto* res : {&one, &two}) {
      EXPECT_EQ(mt::typeCheckFailure(res->region_splits.front()), "");
      EXPECT_EQ(mt::typeCheckFailure(res->main_method), "");
    }
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       InterfaceDemandChargesTheCastsTheLaunchpadEmits) {
  // Two `LImpl;` results used as `LIface;` are cast back to `LImpl;`; two
  // bare-`Object` ones are not cast at all. The fixtures differ only in the
  // type of the fields the values come from, so the charged dex growth differs
  // by exactly the two casts.
  auto classes = makeInterfaceClasses();
  auto impl = mt::runSplitter("(I)V", interfaceDemandFixture(2, "LImpl;"),
                              mt::regionTestConfig(), "LFoo", classes.all());
  auto object =
      mt::runSplitter("(I)V", interfaceDemandFixture(2, "Ljava/lang/Object;"),
                      mt::regionTestConfig(), "LFoo", classes.all());
  ASSERT_EQ(impl.region_splits.size(), 1u);
  ASSERT_EQ(object.region_splits.size(), 1u);
  ASSERT_EQ(mt::countOpcode(impl.main_method, OPCODE_CHECK_CAST), 2u);
  ASSERT_EQ(mt::countOpcode(object.main_method, OPCODE_CHECK_CAST), 0u);
  const auto impl_terms = mt::firstNetSaving(impl);
  const auto object_terms = mt::firstNetSaving(object);
  ASSERT_TRUE(impl_terms && object_terms);
  EXPECT_EQ(
      impl_terms->dex_added - object_terms->dex_added,
      2 * static_cast<int64_t>(msi::opcode_code_units(OPCODE_CHECK_CAST)));
}

// An element's cast target is bounded by how the code after the region uses the
// region's own values, not by what the bypass arm writes and uses. `LB;` and
// `LC;` are siblings under `LA;`. The bypass writes `v1` as an `LC;` and calls
// it as one; the region writes `v1` from an `sget-object` of type `LA;`, which
// may hold an `LC;` but need not, and the code after the region uses it as an
// `LA;`. Bounding the element by the bypass arm's `LC;` use would refuse the
// region, and casting it to `LC;` would be unjustified.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       ObjCastTargetSeededFromRegionDefsNotSiblings) {
  auto* a = mt::defineInStoreClass("LA;");
  auto* b = mt::defineInStoreClass("LB;", a->get_type());
  auto* c = mt::defineInStoreClass("LC;", a->get_type());
  auto* value = valueClass();
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const v3 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :bypass)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "", "v3") << "  (sget-object \"LFoo;.a:LA;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (sget-object \"LFoo;.s:" << kValue << "\")\n"
      << "  (move-result-pseudo-object v2)\n"
      << "  (goto :rejoin)\n"
      << "  (:bypass)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (sget-object \"LFoo;.c:LC;\")\n"
      << "  (move-result-pseudo-object v1)\n"
      << "  (invoke-virtual (v1) \"LC;.m:()V\")\n"
      << "  (sget-object \"LFoo;.t:" << kValue << "\")\n"
      << "  (move-result-pseudo-object v2)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n"
      << "  (invoke-virtual (v1) \"LA;.m:()V\")\n"
      << "  (invoke-virtual (v2) \"" << kValue << ".length:()I\")\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig(), "LFoo",
                             {a, b, c, value});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  EXPECT_EQ(launchpadCastTargets(res.main_method),
            (std::vector<const DexType*>{a->get_type(), value->get_type()}));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       SupplyTheHostCannotNameIsNotCastTo) {
  // A `check-cast` to a class the host cannot access throws IllegalAccessError.
  // Two results of a package-private class from another package, used as an
  // interface that class implements, would each need such a cast, so the region
  // is refused. A single result is returned as that class with no cast, and a
  // public class is cast to as usual.
  auto* iface = makeP1Type("Lp1/Iface;", /* interface */ true, true);
  for (bool is_public : {false, true}) {
    SCOPED_TRACE(is_public ? "public" : "package-private");
    const std::string tag = is_public ? "Public" : "Private";
    ClassCreator impl(DexType::make_type("Lp1/" + tag + "Impl;"));
    impl.set_super(type::java_lang_Object());
    impl.set_access(is_public ? ACC_PUBLIC : static_cast<DexAccessFlags>(0));
    impl.add_interface(iface->get_type());
    auto* impl_cls = impl.create();
    const std::vector<DexClass*> classes{iface, impl_cls};
    const std::string supply = "Lp1/" + tag + "Impl;";
    const std::string take = "Lp1/Util;.take:(Lp1/Iface;)V";
    auto one = mt::runSplitter("(I)V", takeDemandFixture(1, supply, take),
                               mt::regionTestConfig(), "LFoo", classes);
    ASSERT_EQ(one.region_splits.size(), 1u) << mt::describeSelection(one);
    EXPECT_EQ(one.region_splits.front()->get_proto()->get_rtype(),
              impl_cls->get_type());
    auto two = mt::runSplitter("(I)V", takeDemandFixture(2, supply, take),
                               mt::regionTestConfig(), "LFoo", classes);
    if (is_public) {
      ASSERT_EQ(two.region_splits.size(), 1u) << mt::describeSelection(two);
      EXPECT_EQ(launchpadCastTargets(two.main_method),
                (std::vector<const DexType*>{impl_cls->get_type(),
                                             impl_cls->get_type()}));
    } else {
      EXPECT_EQ(two.region_splits.size(), 0u) << mt::describeSelection(two);
      EXPECT_EQ(two.stats.region_fates
                    [msi::CandidateFate::Evaluation_CastTargetInaccessible],
                1u)
          << mt::describeSelection(two);
      EXPECT_EQ(
          two.stats
              .region_fates[msi::CandidateFate::Evaluation_LiveOutUntypable],
          0u)
          << mt::describeSelection(two);
    }
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       SupplyOfAClassRedexCannotSeeIsNotCastTo) {
  // Nothing shows that the host may name a class Redex has no definition of,
  // so the call block does not cast to one (`type::can_name_type`).
  auto* iface = makeP1Type("Lp1/UnseenIface;", /* interface */ true, true);
  auto res = mt::runSplitter(
      "(I)V",
      takeDemandFixture(2, "Lp1/Unseen;", "Lp1/Util;.take:(Lp1/UnseenIface;)V"),
      mt::regionTestConfig(), "LFoo", {iface});
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats
          .region_fates[msi::CandidateFate::Evaluation_CastTargetInaccessible],
      1u)
      << mt::describeSelection(res);
}

namespace {

// Two cold arms one after the other. The first writes `k` registers with an
// `LImplW;`, and the code after it uses them only as `use`. The second writes
// them on one of its paths only, so it takes them as parameters typed as at
// its entry, `LImplW;`, and the code after it uses them as `use` too.
std::string twoRegionsFixture(size_t k, std::string_view use) {
  std::ostringstream oss;
  auto define = [&](std::string_view field) {
    for (size_t i = 0; i < k; i++) {
      oss << "  (sget-object \"LFoo;." << field << i << ":LImplW;\")\n"
          << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
    }
  };
  auto uses = [&]() {
    for (size_t i = 0; i < k; i++) {
      oss << "  "
          << std::string(use).replace(use.find("%r"), 2,
                                      "v" + std::to_string(1 + i))
          << "\n";
    }
  };
  oss << "(\n  (load-param v0)\n";
  define("p");
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :first)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "coldA");
  define("a");
  oss << "  (:first)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  uses();
  oss << mt::sputChain(30, "mid") << "  (if-eqz v0 :second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(60, "coldB") << "  (if-eqz v0 :skip)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
  define("b");
  oss << "  (:skip)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (0.0 0.0))\n"
      << "  (sput v0 \"LFoo;.skip:I\")\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n";
  uses();
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       WriteBackNeverWidensPastTheSupply) {
  // Both arms split in one round, each typed against the original method, so
  // the second takes the registers as `LImplW;` parameters. If the first arm's
  // results were returned as the interface or superclass that the code after it
  // uses, the second arm's call block would pass a wider value than its
  // parameters accept.
  ClassCreator iface_creator(DexType::make_type("LIfaceW;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* iface = iface_creator.create();
  auto* base = mt::defineInStoreClass("LBaseW;");
  ClassCreator impl_creator(DexType::make_type("LImplW;"));
  impl_creator.set_super(base->get_type());
  impl_creator.set_access(ACC_PUBLIC);
  impl_creator.add_interface(iface->get_type());
  const std::vector<DexClass*> classes{iface, base, impl_creator.create()};
  for (std::string_view use : {"(invoke-interface (%r) \"LIfaceW;.m:()V\")",
                               "(invoke-virtual (%r) \"LBaseW;.m:()V\")"}) {
    for (size_t k : {1u, 2u}) {
      SCOPED_TRACE(std::string(use) + " k=" + std::to_string(k));
      auto res = mt::runSplitter("(I)V", twoRegionsFixture(k, use),
                                 mt::regionTestConfig(), "LFoo", classes);
      ASSERT_EQ(res.region_splits.size(), 2u) << mt::describeSelection(res);
      EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
      for (auto* split : res.region_splits) {
        EXPECT_EQ(mt::typeCheckFailure(split), "");
      }
    }
  }
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       HandedInWriteBackNeverWidensPastTheValue) {
  // The first arm reads v2 as an `LBaseW;` and copies it into v1. Two
  // definitions of v2 reach it, both an `LImplW;`, so its parameter for v2 is
  // the `LImplW;` the host holds rather than the `LBaseW;` its use needs.
  // Returned as an `LBaseW;`, v1 would be wider than the `LImplW;` the second
  // arm's parameter takes, so the call block casts each result back to
  // `LImplW;`.
  ClassCreator iface_creator(DexType::make_type("LIfaceH;"));
  iface_creator.set_super(type::java_lang_Object());
  iface_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  auto* iface = iface_creator.create();
  auto* base = mt::defineInStoreClass("LBaseW;");
  ClassCreator impl_creator(DexType::make_type("LImplW;"));
  impl_creator.set_super(base->get_type());
  impl_creator.set_access(ACC_PUBLIC);
  impl_creator.add_interface(iface->get_type());
  auto* impl = impl_creator.create();
  const std::vector<DexClass*> classes{iface, base, impl};
  constexpr size_t k = 2;
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  for (size_t i = 0; i < 2 * k; i++) {
    oss << "  (sget-object \"LFoo;.p" << i << ":LImplW;\")\n"
        << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
  }
  // A hot redefinition, so two definitions of each argument register reach the
  // first arm.
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 7 (1.0 1.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (sget-object \"LFoo;.r" << i << ":LImplW;\")\n"
        << "  (move-result-pseudo-object v" << (1 + k + i) << ")\n";
  }
  oss << "  (:h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 8 (1.0 1.0))\n"
      << "  (if-eqz v0 :first)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "coldA");
  for (size_t i = 0; i < k; i++) {
    oss << "  (invoke-virtual (v" << (1 + k + i) << ") \"LBaseW;.m:()V\")\n"
        << "  (move-object v" << (1 + i) << " v" << (1 + k + i) << ")\n";
  }
  oss << "  (:first)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (invoke-interface (v" << (1 + i) << ") \"LIfaceH;.m:()V\")\n";
  }
  oss << mt::sputChain(30, "mid") << "  (if-eqz v0 :second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(60, "coldB") << "  (if-eqz v0 :skip)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (0.0 0.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (sget-object \"LFoo;.b" << i << ":LImplW;\")\n"
        << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
  }
  oss << "  (:skip)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 5 (0.0 0.0))\n"
      << "  (sput v0 \"LFoo;.skip:I\")\n"
      << "  (:second)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (invoke-interface (v" << (1 + i) << ") \"LIfaceH;.m:()V\")\n";
  }
  oss << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig(), "LFoo",
                             classes);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  for (auto* split : res.region_splits) {
    EXPECT_EQ(mt::typeCheckFailure(split), "");
  }
  ASSERT_EQ(res.region_splits.size(), 2u) << mt::describeSelection(res);
  // Each arm's call block casts its two elements back to `LImplW;`.
  EXPECT_EQ(launchpadCastTargets(res.main_method),
            std::vector<const DexType*>(4, impl->get_type()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       InterfaceOriginalBoundsNothing) {
  // v2 holds an `LIface;`. The arm stores it as an `Object`, so its parameter
  // is `Object`, and copies it into v1; the code after the arm stores v1 as an
  // `LIface;`. An interface type constrains a register no more than `Object`
  // does, so the region splits, and its two results need no cast.
  auto classes = makeInterfaceClasses();
  constexpr size_t k = 2;
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  for (size_t i = 0; i < 2 * k; i++) {
    oss << "  (sget-object \"LFoo;.p" << i << ":LIface;\")\n"
        << "  (move-result-pseudo-object v" << (1 + i) << ")\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (1.0 1.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (sget-object \"LFoo;.r" << i << ":LIface;\")\n"
        << "  (move-result-pseudo-object v" << (1 + k + i) << ")\n";
  }
  oss << "  (:h)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "");
  for (size_t i = 0; i < k; i++) {
    oss << "  (sput-object v" << (1 + k + i)
        << " \"LFoo;.o:Ljava/lang/Object;\")\n"
        << "  (move-object v" << (1 + i) << " v" << (1 + k + i) << ")\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  for (size_t i = 0; i < k; i++) {
    oss << "  (sput-object v" << (1 + i) << " \"LFoo;.sink:LIface;\")\n";
  }
  oss << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig(), "LFoo",
                             classes.all());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(launchpadCastTargets(res.main_method),
            std::vector<const DexType*>{});
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

// The `describe(Item it, Text name)` shape: `name` is an argument of the
// region, used there only as an `Object`, and replaced on one path, and `unit`
// is replaced on every path. The code after the region needs both as `LText;`.
// One definition of `name` reaches the region, so the split takes it as the
// `LText;` the host holds, and the call block casts both results back to
// `LText;`. (`LText;` stands in for `String`, whose ancestry this test
// environment does not know.)
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       PassThroughLiveInDeclaredAtTheHostsTypeIsCastBack) {
  const std::string sig = "(LItem;LText;)LText;";
  const std::string sb = "LFoo;.bar:" + sig;
  std::ostringstream oss;
  oss << "(\n  (load-param-object v0)\n"
      << "  (load-param-object v1)\n"
      << "  (.src_block \"" << sb << "\" 0 (1.0 1.0))\n"
      << "  (invoke-virtual (v0) \"LItem;.unit:()LText;\")\n"
      << "  (move-result-object v2)\n"
      << "  (invoke-virtual (v0) \"LItem;.rare:()Z\")\n"
      << "  (move-result v3)\n"
      << "  (if-eqz v3 :rejoin)\n"
      << "  (.src_block \"" << sb << "\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "", "v3")
      << "  (invoke-static (v1) \"LFoo;.log:(Ljava/lang/Object;)V\")\n"
      << "  (invoke-virtual (v0) \"LItem;.renamed:()Z\")\n"
      << "  (move-result v3)\n"
      << "  (if-eqz v3 :keep)\n"
      << "  (.src_block \"" << sb << "\" 3 (0.0 0.0))\n"
      << "  (invoke-static (v0) \"LFoo;.lookupName:(LItem;)LText;\")\n"
      << "  (move-result-object v1)\n"
      << "  (:keep)\n"
      << "  (.src_block \"" << sb
      << "\" 4 (0.0 0.0))\n"
      // Enough cold code after `:keep` that the region ending at the
      // continuation saves more than the one ending at `:keep`, which returns
      // `v1` alone.
      << mt::sputChain(20, "", "v3")
      << "  (invoke-static (v0) \"LFoo;.lookupUnit:(LItem;)LText;\")\n"
      << "  (move-result-object v2)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"" << sb << "\" 2 (1.0 1.0))\n"
      << "  (invoke-virtual (v1) \"LText;.trim:()LText;\")\n"
      << "  (move-result-object v4)\n"
      << "  (invoke-virtual (v4 v2) "
         "\"LText;.concat:(LText;)LText;\")\n"
      << "  (move-result-object v4)\n"
      << "  (const v5 0)\n"
      << mt::hotContinuation(3 * mt::kRealisticCodeUnits, "v5")
      << "  (return-object v4)\n)\n";
  auto* item = mt::defineInStoreClass("LItem;");
  auto* text = mt::defineInStoreClass("LText;");
  auto res = mt::runSplitter(sig, oss.str(), mt::regionTestConfig(), "LFoo",
                             {item, text});
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  const auto* proto = res.region_splits.front()->get_proto();
  EXPECT_EQ(proto->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  const auto* args = proto->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), text->get_type()),
            args->end())
      << show(res.region_splits.front());
  EXPECT_EQ(launchpadCastTargets(res.main_method),
            (std::vector<const DexType*>{text->get_type(), text->get_type()}));
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
  EXPECT_EQ(mt::typeCheckFailure(res.region_splits.front()), "");
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       BoxMixedRejectedWithoutBoxingFlag) {
  // int+float is mixed-category; the primitive- and object-array flags alone
  // can't take it, and the boxing flag is off.
  auto c = mt::without({"region_multi_boxed_array"});
  auto res = mt::runSplitter("(I)V", mixedLiveOutFixture(60), c);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, BoxMixedIntFloatAdmits) {
  // int + float -> boxed Object[] with Integer + Float.
  auto res =
      mt::runSplitter("(I)V", mixedLiveOutFixture(60), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  // Both primitives boxed -> two valueOf invoke-statics + two aput-object.
  EXPECT_EQ(mt::countOpcode(split, OPCODE_INVOKE_STATIC), 2u);
  EXPECT_EQ(mt::countOpcode(split, OPCODE_APUT_OBJECT), 2u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       BoxMixedObjectPrimitiveAdmits) {
  // An object and an int -> boxed Object[]: the object is stored as is, the
  // int boxed to Integer.
  auto res = mt::runSplitter("(I)V", objPrimMixedFixture(60),
                             mt::regionTestConfig(), "LFoo", {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(mt::countOpcode(split, OPCODE_INVOKE_STATIC), 1u); // valueOf(int)
  EXPECT_EQ(mt::countOpcode(split, OPCODE_APUT_OBJECT), 2u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       BoxLaunchpadUnboxesPrimitives) {
  // For int+float, the call block `aget-object`s each element, casts it to the
  // wrapper, and unboxes it (two invoke-virtual xxxValue calls).
  auto res =
      mt::runSplitter("(I)V", mixedLiveOutFixture(60), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* main = res.main_method;
  EXPECT_EQ(mt::countOpcode(main, OPCODE_AGET_OBJECT), 2u);
  EXPECT_EQ(mt::countOpcode(main, OPCODE_INVOKE_VIRTUAL),
            2u); // intValue/floatValue
}

// A boxed narrow result that the region may return unchanged. `v1` is a `char`
// parameter. The region reads it as an int (`add-int`), rewrites it on one path
// and leaves it alone on the other, and the continuation uses it as a `char`.
// The split boxes it with `Character.valueOf(C)`, so on the unchanged path the
// register it boxes is the split's PARAMETER. Typed by its use inside the
// region (`int`), that parameter would make the box call pass an `int` where
// ART requires a `char`, which ART's verifier rejects hard and Redex's type
// checker does not report. The parameter must carry the host's narrow type
// instead, which satisfies every use in the region because the original method
// verified with it.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       BoxNarrowPassThroughParamKeepsHostType) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (load-param v1)\n"
      << "  (sget-object \"LFoo;.str0:" << kValue << "\")\n"
      << "  (move-result-pseudo-object v2)\n"
      << "  (.src_block \"LFoo;.bar:(IC)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IC)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "") << "  (add-int v3 v1 v1)\n"
      << "  (sget-object \"LFoo;.str:" << kValue << "\")\n"
      << "  (move-result-pseudo-object v2)\n"
      << "  (if-eqz v3 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IC)V\" 2 (0.0 0.0))\n"
      << "  (int-to-char v1 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(IC)V\" 3 (1.0 1.0))\n"
      << "  (invoke-static (v1) \"Ljava/lang/Character;.valueOf:(C)"
         "Ljava/lang/Character;\")\n"
      << "  (invoke-static (v2) \"LFoo;.take:(" << kValue << ")V\")\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(IC)V", oss.str(), mt::regionTestConfig(), "LFoo",
                             {valueClass()});
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::java_lang_Object()));
  const auto* args = split->get_proto()->get_args();
  EXPECT_NE(std::find(args->begin(), args->end(), type::_char()), args->end())
      << "the pass-through char parameter must keep its host type: "
      << show(split->get_proto());
}

// The host's own type for an argument is a valid parameter type only if it is
// the type ART gives the value. `v5` is `and-int` of a `char` and a `boolean`,
// which ART types as int (a bitwise operation is boolean only when both
// operands are). The join of the operands is `char`. Declaring the parameter
// `char` makes the call block pass an int where `char` is required.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       NarrowParamFromMixedBitwiseHostValueIsInt) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (load-param v4)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 0 (1.0 1.0))\n"
      << "  (and-int v5 v0 v4)\n"
      << "  (const v1 0)\n"
      << "  (if-eqz v1 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(20, "", "v1") << "  (add-int v6 v5 v5)\n"
      << "  (sput v6 \"LFoo;.out:I\")\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(CZ)V\" 2 (1.0 1.0))\n"
      << "  (sput v1 \"LFoo;.r:I\")\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(CZ)V", oss.str(), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(show(res.region_splits.front()->get_proto()), "(I)V");
}

namespace {

// One primitive kind a split boxes: its field type and the suffix of its
// `sget`/`sput`.
struct BoxedKind {
  const char* field_type;
  const char* op_suffix;
};

constexpr BoxedKind kBoxedKinds[] = {
    {"Z", "-boolean"}, {"B", "-byte"}, {"C", "-char"},
    {"S", "-short"},   {"I", ""},      {"F", ""},
};

// A hot-cold-hot method whose cold region writes `v1` of `kind` and `v2`, an
// `Object`, which the continuation stores. Both also have a value on the path
// that skips the region. With `kind` null, `v1` is an `Object` too: the twin
// whose two elements need no boxing.
std::string boxedKindFixture(const BoxedKind* kind, size_t body_instrs) {
  const std::string t =
      kind != nullptr ? kind->field_type : "Ljava/lang/Object;";
  const std::string suffix = kind != nullptr ? kind->op_suffix : "-object";
  const std::string pseudo =
      kind != nullptr ? "move-result-pseudo" : "move-result-pseudo-object";
  std::ostringstream oss;
  auto define = [&](std::string_view tag) {
    oss << "  (sget" << suffix << " \"LFoo;.k" << tag << ":" << t << "\")\n"
        << "  (" << pseudo << " v1)\n"
        << "  (sget-object \"LFoo;.o" << tag << ":Ljava/lang/Object;\")\n"
        << "  (move-result-pseudo-object v2)\n";
  };
  oss << "(\n  (load-param v0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
  define("a");
  oss << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "", "v0");
  define("b");
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (sput" << suffix << " v1 \"LFoo;.kc:" << t << "\")\n"
      << "  (sput-object v2 \"LFoo;.oc:Ljava/lang/Object;\")\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

// No suffix competes with the region.
method_splitting_impl::Config boxedKindConfig() {
  auto cfg = mt::regionTestConfig();
  cfg.min_hot_cold_split_size = std::numeric_limits<size_t>::max();
  cfg.min_suffix_sub_floor_split_size = std::numeric_limits<size_t>::max();
  return cfg;
}

// The dex code units of the instructions entry-reachable in `m`.
size_t reachableDexCodeUnits(DexMethod* m) {
  auto& cfg = m->get_code()->cfg();
  UnorderedSet<cfg::Block*> seen{cfg.entry_block()};
  std::vector<cfg::Block*> work{cfg.entry_block()};
  size_t units = 0;
  while (!work.empty()) {
    auto* b = work.back();
    work.pop_back();
    units += msi::dex_code_units(b);
    for (auto* e : b->succs()) {
      if (seen.insert(e->target()).second) {
        work.push_back(e->target());
      }
    }
  }
  return units;
}

// The emitted region's net terms and the code units of the host and split.
struct EmittedBoxedRegion {
  msi::ClosureNetTerms terms;
  size_t units;
};

std::optional<EmittedBoxedRegion> emitBoxedKind(const BoxedKind* kind,
                                                size_t body_instrs) {
  auto res = mt::runSplitter("(I)V", boxedKindFixture(kind, body_instrs),
                             boxedKindConfig());
  auto emitted = mt::evaluationsOf(res, msi::SplitKind::Region,
                                   msi::CandidateFate::Emitted);
  if (res.region_splits.size() != 1 || emitted.size() != 1) {
    return std::nullopt;
  }
  return EmittedBoxedRegion{
      .terms = *emitted.front().terms,
      .units = reachableDexCodeUnits(res.main_method) +
               reachableDexCodeUnits(res.region_splits.front())};
}

} // namespace

// For each primitive kind, the dex the model charges for boxing one element is
// the dex boxing emits: in the split `invoke-static valueOf` and its
// `move-result-object`; in the call block, `check-cast`, the `xxxValue` invoke
// and its `move-result`. The twin returns two `Object`s, which need neither,
// and otherwise emits the same code.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       BoxChargesTheDexItEmitsForEachKind) {
  const auto plain = emitBoxedKind(nullptr, 30);
  ASSERT_TRUE(plain.has_value());
  for (const auto& kind : kBoxedKinds) {
    SCOPED_TRACE(kind.field_type);
    const auto boxed = emitBoxedKind(&kind, 30);
    ASSERT_TRUE(boxed.has_value());
    const auto emitted =
        static_cast<int64_t>(boxed->units) - static_cast<int64_t>(plain->units);
    EXPECT_EQ(boxed->terms.dex_added - plain->terms.dex_added, emitted);
    EXPECT_EQ(
        emitted,
        static_cast<int64_t>(msi::opcode_code_units(OPCODE_INVOKE_STATIC) +
                             msi::opcode_code_units(OPCODE_CHECK_CAST) +
                             msi::opcode_code_units(OPCODE_INVOKE_VIRTUAL) +
                             2 * msi::opcode_code_units(OPCODE_MOVE_RESULT)));
  }
}

// The net-saving check charges boxing. At 13 body `sput`s the int element's
// boxing, 10 dex code units and 6 compiled ones in the call block, is what
// keeps the region's net saving from being positive; one `sput` more pays for
// it.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, BoxNetGateRefusesBelowCost) {
  auto res = mt::runSplitter("(I)V", boxedKindFixture(&kBoxedKinds[4], 13),
                             boxedKindConfig());
  EXPECT_EQ(res.region_splits.size(), 0u) << mt::describeSelection(res);
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_NetNotPositive], 1u)
      << mt::describeSelection(res);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, BoxNetGateEmitsAboveCost) {
  const auto boxed = emitBoxedKind(&kBoxedKinds[4], 14);
  ASSERT_TRUE(boxed.has_value());
  EXPECT_GT(boxed->terms.net, 0);
  // It is admitted with boxing charged, not because boxing went uncharged.
  const auto plain = emitBoxedKind(nullptr, 14);
  ASSERT_TRUE(plain.has_value());
  EXPECT_EQ(
      boxed->terms.dex_added - plain->terms.dex_added,
      static_cast<int64_t>(msi::opcode_code_units(OPCODE_INVOKE_STATIC) +
                           msi::opcode_code_units(OPCODE_CHECK_CAST) +
                           msi::opcode_code_units(OPCODE_INVOKE_VIRTUAL) +
                           2 * msi::opcode_code_units(OPCODE_MOVE_RESULT)));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, BoxDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", mixedLiveOutFixture(60),
                           mt::regionTestConfig(), prefix);
  });
  EXPECT_TRUE(ok);
}

namespace {
// A hot-cold-hot method whose region has `n_lo` wide results of the type `op`
// produces, each in its own register pair (v1:v2, v3:v4, ...). Each is defined
// on the hot prefix, redefined in the cold region, and read in the
// continuation.
std::string wideArrayFixture(size_t n_lo,
                             size_t body_instrs = 60,
                             std::string_view op = "add-long") {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n";
  auto reg = [](size_t i) { return 1 + 2 * i; }; // v1, v3, v5, ...
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (const-wide v" << reg(i) << " 0)\n";
  }
  oss << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(body_instrs, "");
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (" << op << " v" << reg(i) << " v" << reg(i) << " v" << reg(i)
        << ")\n";
  }
  oss << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n";
  size_t sink = reg(n_lo); // fresh wide pair above the results
  for (size_t i = 0; i < n_lo; i++) {
    oss << "  (" << op << " v" << sink << " v" << reg(i) << " v" << reg(i)
        << ")\n";
  }
  oss << rest() << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, WideRejectedWithoutWideFlag) {
  auto c = mt::without({"region_multi_wide_array"});
  auto res = mt::runSplitter("(I)V", wideArrayFixture(2), c);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       WideAdmitsTwoLongReturnsLongArray) {
  auto res =
      mt::runSplitter("(I)V", wideArrayFixture(2), mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  auto* split = res.region_splits.front();
  EXPECT_EQ(split->get_proto()->get_rtype(),
            type::make_array_type(type::_long()));
  EXPECT_EQ(mt::countOpcode(split, OPCODE_APUT_WIDE), 2u);
  EXPECT_EQ(mt::countOpcode(res.main_method, OPCODE_AGET_WIDE), 2u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, WideAdmitsThreeDouble) {
  auto res = mt::runSplitter("(I)V", wideArrayFixture(3, 60, "add-double"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_double()));
  EXPECT_EQ(mt::countOpcode(res.region_splits.front(), OPCODE_APUT_WIDE), 3u);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest, WideDeterminismRunTwice) {
  bool ok = mt::runTwiceAndCompare([](std::string_view prefix) {
    return mt::runSplitter("(I)V", wideArrayFixture(2), mt::regionTestConfig(),
                           prefix);
  });
  EXPECT_TRUE(ok);
}

namespace {
// The same hot-cold-hot shape as `wideArrayFixture(2)`, with the second
// result's category chosen by the caller: a long (uniform), a double (wide
// mixture) or an int (wide/narrow mixture). Only a boxed `Object[]` takes mixed
// categories, and boxing has no wide path, so a mixture holding a wide value
// has to be turned down rather than boxed.
std::string secondCategoryFixture(std::string_view second_op,
                                  bool second_wide) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (const-wide v1 0)\n"
      << (second_wide ? "  (const-wide v3 0)\n" : "  (const v3 0)\n")
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "") << "  (add-long v1 v1 v1)\n"
      << "  (" << second_op << " v3 v3 v3)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-long v5 v1 v1)\n"
      << "  (" << second_op << " v7 v3 v3)\n"
      << rest() << "  (return-void)\n)\n";
  return oss.str();
}

} // namespace

// The control for the two tests below: the same shape with two longs is
// admitted, so their refusals come from the mixture.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       UniformLongPairOfTheMixtureShapeIsAdmitted) {
  auto res = mt::runSplitter(
      "(I)V", secondCategoryFixture("add-long", /*second_wide=*/true),
      mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_long()));
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       MixedLongDoubleRejectedWithEveryTierOn) {
  auto res = mt::runSplitter(
      "(I)V", secondCategoryFixture("add-double", /*second_wide=*/true),
      mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u)
      << "a long+double region reached a tier: neither wide array nor boxed "
         "Object[] can carry two different wide categories";
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
}

TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       MixedWideNarrowRejectedWithEveryTierOn) {
  auto res = mt::runSplitter(
      "(I)V", secondCategoryFixture("add-int", /*second_wide=*/false),
      mt::regionTestConfig());
  EXPECT_EQ(res.region_splits.size(), 0u)
      << "a long+int region reached the boxed tier, which has no "
         "Long.valueOf path for the wide live-out";
  EXPECT_EQ(res.stats.region_fates[msi::CandidateFate::Evaluation_NoReturnTier],
            1u)
      << mt::describeSelection(res);
}

// The register-class scan of a region returning several values must refuse a
// result register whose live range holds another class.
//
// This tests the `reg_class_sound` call on that path; the single-result path's
// call has its own tests. Both call the same scan, so a path no test checks is
// the one that can silently lose it.
//
// In `multiLiveOutFixture(2)`, the hot prefix's `const v1 0` reaches the
// continuation's `add-int` on the path that skips the region. Here another path
// from the prefix stores that zero as an object, which ART accepts. The int the
// call block copies out of the array reaches the `add-int` too, so the
// `sput-object` is in its live range.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RejectsALiveOutWhoseLiveRangeHoldsAnObject) {
  // Control first, so a refusal below cannot be blamed on the fixture being
  // unsplittable for some unrelated reason: the same shape without the object
  // use is admitted.
  auto admitted =
      mt::runSplitter("(I)V", multiLiveOutFixture(2), mt::regionTestConfig());
  ASSERT_EQ(admitted.region_splits.size(), 1u)
      << "the control fixture does not split, so the rejection below proves "
         "nothing";

  auto code = multiLiveOutFixture(2);
  const std::string prefix = "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n";
  const auto at = code.find(prefix);
  ASSERT_NE(at, std::string::npos);
  code.insert(at + prefix.size(),
              "  (if-gtz v0 :object)\n"
              "  (.src_block \"LFoo;.bar:(I)V\" 5 (1.0 1.0))\n");
  const std::string end = "  (return-void)\n)\n";
  ASSERT_EQ(code.rfind(end), code.size() - end.size());
  code.replace(code.size() - end.size(), end.size(),
               "  (return-void)\n"
               "  (:object)\n"
               "  (.src_block \"LFoo;.bar:(I)V\" 6 (1.0 1.0))\n"
               "  (sput-object v1 \"LFoo;.o:Ljava/lang/Object;\")\n"
               "  (return-void)\n)\n");
  auto res = mt::runSplitter("(I)V", code, mt::regionTestConfig());
  EXPECT_EQ(
      res.stats.region_fates[msi::CandidateFate::Evaluation_RegisterClass], 1u)
      << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.size(), 0u);
}

// An int result whose register holds an object once the int is dead is
// admitted: the object is another live range.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       AdmitsALiveOutRegisterReusedAfterItsValueDies) {
  auto res = mt::runSplitter("(I)V", intLiveOutReusedAsObjectFixture(),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(mt::allocatedTypeCheckFailure(res.main_method), "");
}

// The region's `byte` in v1 meets an `int` from the host at the continuation,
// so the host holds v1 as an `int` there, and the code that follows reads it as
// one. The `int[]`'s `aget` gives it back as an `int`, which takes its place as
// well as a `byte` would.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       AdmitsANarrowValueAnIntMayReplace) {
  auto res = mt::runSplitter("(I)V", narrowLiveOutFixture("I"),
                             mt::regionTestConfig());
  ASSERT_EQ(res.region_splits.size(), 1u) << mt::describeSelection(res);
  EXPECT_EQ(res.region_splits.front()->get_proto()->get_rtype(),
            type::make_array_type(type::_int()));
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// Here the host's own value is a `byte` too, so v1 is a `byte` at the
// continuation. Returning an `int` would make it wider than in the original
// method, where a later split may take it as a `byte` parameter, so no `int[]`
// carries it.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RefusesAnIntArrayThatWouldWidenANarrowRegister) {
  auto res = mt::runSplitter("(I)V", narrowLiveOutFixture("B"),
                             mt::regionTestConfig());
  for (auto* split : res.region_splits) {
    EXPECT_NE(split->get_proto()->get_rtype(),
              type::make_array_type(type::_int()))
        << mt::describeSelection(res);
  }
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}

// The first region only copies its `byte` argument in v3 into v1, so v1 is a
// `byte` at its continuation in the original method. The second region is typed
// against that method and takes v1 as a `byte` parameter. If an `int[]`
// returned v1 as an `int`, the second region's call block would pass that `int`
// to the `byte` parameter, which ART rejects.
TEST_F(MethodSplitterRegionMultiLiveOutArrayTest,
       RefusesAnIntArrayThatWouldWidenAHandedInValue) {
  std::ostringstream oss;
  oss << "(\n  (load-param v0)\n"
      << "  (invoke-static () \"LFoo;.b:()B\")\n"
      << "  (move-result v3)\n"
      << "  (move v1 v3)\n"
      << "  (const v2 0)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 0 (1.0 1.0))\n"
      << "  (if-eqz v0 :rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 1 (0.0 0.0))\n"
      << mt::sputChain(60, "ra") << "  (move v1 v3)\n"
      << "  (add-int v2 v0 v0)\n"
      << "  (:rejoin)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 2 (1.0 1.0))\n"
      << "  (add-int v0 v0 v2)\n"
      << "  (if-eqz v0 :end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 3 (0.0 0.0))\n"
      << mt::sputChain(60, "rb") << "  (add-int v4 v1 v1)\n"
      << "  (sput v4 \"LFoo;.x:I\")\n"
      << "  (:end)\n"
      << "  (.src_block \"LFoo;.bar:(I)V\" 4 (1.0 1.0))\n"
      << rest() << "  (return-void)\n)\n";
  auto res = mt::runSplitter("(I)V", oss.str(), mt::regionTestConfig());
  bool second_region_split = false;
  for (auto* split : res.region_splits) {
    for (const auto& name : mt::reachableFieldNames(split)) {
      second_region_split |= name.find("rb") != std::string::npos;
    }
    EXPECT_NE(split->get_proto()->get_rtype(),
              type::make_array_type(type::_int()))
        << mt::describeSelection(res);
  }
  ASSERT_TRUE(second_region_split) << mt::describeSelection(res);
  EXPECT_EQ(mt::typeCheckFailure(res.main_method), "");
}
