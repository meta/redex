/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexClass.h"
#include "FieldOpTracker.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RemoveUnusedFields.h"
#include "Walkers.h"

class FieldOpTrackerTest : public RedexTest {};

// With no TypeLifetimes, object types count as having a lifetime and primitive
// types do not; the int argument that `caller` passes to `set` is primitive.
//
//   class Foo {
//     static int sField;
//     static Object sObject;
//     static void set(int x) { sField = x; }
//     static void setObject(Object o) { sObject = o; }
//     static void caller() { set(1); }
//   }
TEST_F(FieldOpTrackerTest, analyzeWritesWithoutTypeLifetimes) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sField:I")
      (field (public static) "LFoo;.sObject:Ljava/lang/Object;")
      (method (public static) "LFoo;.set:(I)V"
        (
          (load-param v0)
          (sput v0 "LFoo;.sField:I")
          (return-void)
        )
      )
      (method (public static) "LFoo;.setObject:(Ljava/lang/Object;)V"
        (
          (load-param-object v0)
          (sput-object v0 "LFoo;.sObject:Ljava/lang/Object;")
          (return-void)
        )
      )
      (method (public static) "LFoo;.caller:()V"
        (
          (const v0 1)
          (invoke-static (v0) "LFoo;.set:(I)V")
          (return-void)
        )
      )
    )
  )");
  Scope scope{cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto field_stats = field_op_tracker::analyze(scope);
  field_op_tracker::FieldWrites field_writes;
  field_op_tracker::analyze_writes(scope, field_stats,
                                   /* type_lifetimes */ nullptr, &field_writes);

  auto* int_field = DexField::get_field("LFoo;.sField:I")->as_def();
  EXPECT_EQ(field_writes.non_zero_written_fields.count(int_field), 1u);
  EXPECT_EQ(field_writes.non_vestigial_objects_written_fields.count(int_field),
            0u);

  auto* object_field =
      DexField::get_field("LFoo;.sObject:Ljava/lang/Object;")->as_def();
  EXPECT_EQ(field_writes.non_zero_written_fields.count(object_field), 1u);
  EXPECT_EQ(
      field_writes.non_vestigial_objects_written_fields.count(object_field),
      1u);
}

namespace {

// Each test runs twice: once with the method it names marked
// `no_optimizations`, once without the mark. `Object`'s constructor is
// concrete, so a call of it resolves.
class FieldOpTrackerNoOptimizationsTest
    : public RedexTest,
      public ::testing::WithParamInterface<bool> {
 protected:
  void SetUp() override {
    DexMethod::make_method("Ljava/lang/Object;.<init>:()V")
        ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  }

  bool marked() const { return GetParam(); }

  void mark(const std::string& method) const {
    if (marked()) {
      DexMethod::get_method(method)->as_def()->rstate.set_no_optimizations();
    }
  }

  static void run_remove_unused_fields(const std::vector<DexClass*>& classes) {
    remove_unused_fields::PassImpl pass;
    PassManager manager({&pass});
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    DexStore store("classes");
    store.add_classes(classes);
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);
  }

  // PassManager leaves the code without a CFG.
  static bool has_field_insn(const std::string& method) {
    const auto* code = DexMethod::get_method(method)->as_def()->get_code();
    for (const auto& mie : InstructionIterable(*code)) {
      if (mie.insn->has_field()) {
        return true;
      }
    }
    return false;
  }
};

} // namespace

// The code that runs for a marked `clear` may store any value, so the read in
// `get` stays. Without the mark, `sField` only ever holds 0, and the read
// becomes a constant.
//
//   class Foo {
//     static int sField;
//     static void clear() { sField = 0; }
//     static int get() { return sField; }
//   }
TEST_P(FieldOpTrackerNoOptimizationsTest, zeroWriteInMarkedMethod) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sField:I")
      (method (public static) "LFoo;.clear:()V"
        (
          (const v0 0)
          (sput v0 "LFoo;.sField:I")
          (return-void)
        )
      )
      (method (public static) "LFoo;.get:()I"
        (
          (sget "LFoo;.sField:I")
          (move-result-pseudo v0)
          (return v0)
        )
      )
    )
  )");
  mark("LFoo;.clear:()V");

  run_remove_unused_fields({cls});

  EXPECT_EQ(has_field_insn("LFoo;.get:()I"), marked());
  EXPECT_EQ(has_field_insn("LFoo;.clear:()V"), marked());
}

// `sObject` is never read. The code that runs for a marked `storeMarked` may
// store an object whose lifetime matters, such as one a weak reference
// tracks, so the write in `store` stays. Without the mark, both writes store
// fresh objects that nothing else references, and both go.
//
//   class Foo {
//     static Object sObject;
//     static void store() { sObject = new Object(); }
//     static void storeMarked() { sObject = new Object(); }
//   }
TEST_P(FieldOpTrackerNoOptimizationsTest, objectWriteInMarkedMethod) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sObject:Ljava/lang/Object;")
      (method (public static) "LFoo;.store:()V"
        (
          (new-instance "Ljava/lang/Object;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (sput-object v0 "LFoo;.sObject:Ljava/lang/Object;")
          (return-void)
        )
      )
      (method (public static) "LFoo;.storeMarked:()V"
        (
          (new-instance "Ljava/lang/Object;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (sput-object v0 "LFoo;.sObject:Ljava/lang/Object;")
          (return-void)
        )
      )
    )
  )");
  mark("LFoo;.storeMarked:()V");

  run_remove_unused_fields({cls});

  EXPECT_EQ(has_field_insn("LFoo;.store:()V"), marked());
}

// `sBar` is never read. The code that runs for a marked constructor of `Bar`
// may hand the new object to code that observes its lifetime, for example
// through a weak reference, so the write in `store` stays. Without the mark,
// the constructor stores nothing, and the write goes.
//
//   class Bar { Bar() {} }
//   class Foo {
//     static Bar sBar;
//     static void store() { sBar = new Bar(); }
//   }
TEST_P(FieldOpTrackerNoOptimizationsTest, objectFromMarkedConstructor) {
  auto* bar = assembler::class_from_string(R"(
    (class (public) "LBar;"
      (method (public constructor) "LBar;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (return-void)
        )
      )
    )
  )");
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sBar:LBar;")
      (method (public static) "LFoo;.store:()V"
        (
          (new-instance "LBar;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "LBar;.<init>:()V")
          (sput-object v0 "LFoo;.sBar:LBar;")
          (return-void)
        )
      )
    )
  )");
  mark("LBar;.<init>:()V");

  run_remove_unused_fields({bar, foo});

  EXPECT_EQ(has_field_insn("LFoo;.store:()V"), marked());
}

// `sSub` is never read. `Sub`'s constructor is not marked, but it calls the
// constructor of `Bar`; the code that runs for a marked `Bar()` may hand the
// new object to code that observes its lifetime, for example through a weak
// reference, so the write in `store` stays. Without the mark, neither
// constructor stores anything, and the write goes.
//
//   class Bar { Bar() {} }
//   class Sub extends Bar { Sub() { super(); } }
//   class Foo {
//     static Sub sSub;
//     static void store() { sSub = new Sub(); }
//   }
TEST_P(FieldOpTrackerNoOptimizationsTest, objectFromMarkedBaseConstructor) {
  auto* bar = assembler::class_from_string(R"(
    (class (public) "LBar;"
      (method (public constructor) "LBar;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
          (return-void)
        )
      )
    )
  )");
  auto* sub = assembler::class_from_string(R"(
    (class (public) "LSub;" extends "LBar;"
      (method (public constructor) "LSub;.<init>:()V"
        (
          (load-param-object v0)
          (invoke-direct (v0) "LBar;.<init>:()V")
          (return-void)
        )
      )
    )
  )");
  auto* foo = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sSub:LSub;")
      (method (public static) "LFoo;.store:()V"
        (
          (new-instance "LSub;")
          (move-result-pseudo-object v0)
          (invoke-direct (v0) "LSub;.<init>:()V")
          (sput-object v0 "LFoo;.sSub:LSub;")
          (return-void)
        )
      )
    )
  )");
  mark("LBar;.<init>:()V");

  run_remove_unused_fields({bar, sub, foo});

  EXPECT_EQ(has_field_insn("LFoo;.store:()V"), marked());
}

// As in `zeroWriteInMarkedMethod`, but the marked `clear` also writes
// `LMissing;.f`, a field that does not resolve. That write must not change how
// the pass treats `sField`: the read in `get` still depends only on the mark.
TEST_P(FieldOpTrackerNoOptimizationsTest, unresolvedWriteInMarkedMethod) {
  auto* cls = assembler::class_from_string(R"(
    (class (public) "LFoo;"
      (field (public static) "LFoo;.sField:I")
      (method (public static) "LFoo;.clear:()V"
        (
          (const v0 0)
          (sput v0 "LMissing;.f:I")
          (sput v0 "LFoo;.sField:I")
          (return-void)
        )
      )
      (method (public static) "LFoo;.get:()I"
        (
          (sget "LFoo;.sField:I")
          (move-result-pseudo v0)
          (return v0)
        )
      )
    )
  )");
  mark("LFoo;.clear:()V");

  run_remove_unused_fields({cls});

  EXPECT_EQ(has_field_insn("LFoo;.get:()I"), marked());
}

INSTANTIATE_TEST_SUITE_P(NoOptimizations,
                         FieldOpTrackerNoOptimizationsTest,
                         ::testing::Bool(),
                         [](const ::testing::TestParamInfo<bool>& info) {
                           return info.param ? "Marked" : "Unmarked";
                         });
