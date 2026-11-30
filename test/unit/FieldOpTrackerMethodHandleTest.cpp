/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>

#include "Creators.h"
#include "DexAnnotation.h"
#include "FieldOpTracker.h"
#include "IRAssembler.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "RemoveUnusedFields.h"
#include "Show.h"
#include "Walkers.h"

// The method handles in these tests are tool-generated: a bytecode tool with
// an app-defined bootstrap method.

namespace {

constexpr const char* kInvokeExact =
    "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/"
    "lang/Object;";

class FieldOpTrackerMethodHandleTest : public RedexTest {
 protected:
  FieldOpTrackerMethodHandleTest() {
    ClassCreator cc(DexType::make_type("LFoo;"));
    cc.set_super(type::java_lang_Object());
    cc.set_access(ACC_PUBLIC);
    m_field = DexField::make_field("LFoo;.f:I")
                  ->make_concrete(ACC_PUBLIC | ACC_STATIC);
    cc.add_field(m_field);
    m_cls = cc.create();
  }

  DexMethod* add_method(const std::string& spec, const std::string& code) {
    auto* m = DexMethod::make_method(spec)->make_concrete(
        ACC_PUBLIC | ACC_STATIC, assembler::ircode_from_string(code),
        /* is_virtual */ false);
    m_cls->add_method(m);
    return m;
  }

  // f = x, through a static-put method handle.
  void add_handle_put() {
    add_method("LFoo;.handle_put:(I)V", std::string(R"((
      (load-param v1)
      (const-method-handle static-put "LFoo;.f:I")
      (move-result-pseudo-object v0)
      (invoke-polymorphic (v0 v1) ")") + kInvokeExact +
                                            R"(" "(I)V")
      (return-void)
    ))");
  }

  void run_remove_unused_fields(
      const std::vector<DexClass*>& other_classes = {}) {
    remove_unused_fields::PassImpl pass;
    PassManager manager({&pass});
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    DexStore store("classes");
    store.add_classes({m_cls});
    store.add_classes(other_classes);
    std::vector<DexStore> stores;
    stores.emplace_back(std::move(store));
    manager.run_passes(stores, config);
  }

  // Attaches to `LFoo;` an annotation whose element is `value`.
  void attach_annotation(std::unique_ptr<DexEncodedValue> value) {
    auto annotation = std::make_unique<DexAnnotation>(
        DexType::make_type("LAnno;"), DAV_RUNTIME);
    annotation->add_element("value", std::move(value));
    auto annotation_set = std::make_unique<DexAnnotationSet>();
    annotation_set->add_annotation(std::move(annotation));
    ASSERT_TRUE(m_cls->attach_annotation_set(std::move(annotation_set)));
  }

  // Puts a static-put method handle of `LFoo;.f` into an annotation of `LFoo;`.
  void add_annotation_handle_put() {
    attach_annotation(std::make_unique<DexEncodedValueMethodHandle>(
        redex::make_method_handle(METHOD_HANDLE_TYPE_STATIC_PUT, "LFoo;.f:I")));
  }

  // PassManager leaves the code without a CFG.
  static bool has_field_insn(DexMethod* method) {
    for (const auto& mie : InstructionIterable(*method->get_code())) {
      if (mie.insn->has_field()) {
        return true;
      }
    }
    return false;
  }

  DexClass* m_cls;
  DexField* m_field;
};

} // namespace

// A static-get method handle reads the field, so its writes stay.
TEST_F(FieldOpTrackerMethodHandleTest, read_only_through_handle) {
  auto* set = add_method("LFoo;.set:(I)V", R"((
    (load-param v0)
    (sput v0 "LFoo;.f:I")
    (return-void)
  ))");
  add_method("LFoo;.handle_get:()I", std::string(R"((
    (const-method-handle static-get "LFoo;.f:I")
    (move-result-pseudo-object v0)
    (invoke-polymorphic (v0) ")") + kInvokeExact +
                                         R"(" "()I")
    (move-result v1)
    (return v1)
  ))");

  run_remove_unused_fields();

  EXPECT_TRUE(has_field_insn(set));
}

// A static-put method handle writes the field, so its reads stay.
TEST_F(FieldOpTrackerMethodHandleTest, written_only_through_handle) {
  auto* get = add_method("LFoo;.get:()I", R"((
    (sget "LFoo;.f:I")
    (move-result-pseudo v0)
    (return v0)
  ))");
  add_handle_put();

  run_remove_unused_fields();

  EXPECT_TRUE(has_field_insn(get));
}

// A static-put method handle may write any value, not only the zero that the
// ordinary write stores, so the reads stay.
TEST_F(FieldOpTrackerMethodHandleTest, non_zero_written_only_through_handle) {
  add_method("LFoo;.clear:()V", R"((
    (const v0 0)
    (sput v0 "LFoo;.f:I")
    (return-void)
  ))");
  auto* get = add_method("LFoo;.get:()I", R"((
    (sget "LFoo;.f:I")
    (move-result-pseudo v0)
    (return v0)
  ))");
  add_handle_put();

  run_remove_unused_fields();

  EXPECT_TRUE(has_field_insn(get));
}

// A method handle can be called anywhere, so a write through one in the
// class initializer is not an initialization write.
TEST_F(FieldOpTrackerMethodHandleTest, handle_write_is_no_init_write) {
  m_cls->add_method(DexMethod::make_method("LFoo;.<clinit>:()V")
                        ->make_concrete(ACC_STATIC | ACC_CONSTRUCTOR,
                                        assembler::ircode_from_string(R"((
    (const-method-handle static-put "LFoo;.f:I")
    (move-result-pseudo-object v0)
    (sput-object v0 "LFoo;.h:Ljava/lang/invoke/MethodHandle;")
    (return-void)
  ))"),
                                        /* is_virtual */ false));
  Scope scope{m_cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto stats = field_op_tracker::analyze(scope);

  ASSERT_TRUE(stats.count(m_field));
  EXPECT_EQ(stats.at(m_field).writes, 1);
  EXPECT_EQ(stats.at(m_field).init_writes, 0);
}

// A static-get handle of `LChild;.f` reads the static `LFoo;.f`, as ART
// resolves it, not the instance field of that name that `LChild;` declares.
TEST_F(FieldOpTrackerMethodHandleTest, handle_read_counts_field_of_its_kind) {
  ClassCreator child(DexType::make_type("LChild;"));
  child.set_super(m_cls->get_type());
  auto* child_f =
      DexField::make_field("LChild;.f:I")->make_concrete(ACC_PUBLIC);
  child.add_field(child_f);
  auto* child_cls = child.create();
  add_method("LFoo;.handle_get:()V", R"((
    (const-method-handle static-get "LChild;.f:I")
    (move-result-pseudo-object v0)
    (return-void)
  ))");
  Scope scope{m_cls, child_cls};
  walk::code(scope, [](DexMethod*, IRCode& code) { code.build_cfg(); });

  auto stats = field_op_tracker::analyze(scope);

  ASSERT_TRUE(stats.count(m_field));
  EXPECT_EQ(stats.at(m_field).reads, 1);
  EXPECT_FALSE(stats.count(child_f));
}

// An object passed to a method handle call escapes there. The write that
// stores it into an unread field may be all that keeps it alive, so the write
// stays.
// In Java:
//
//   Listener l = new Listener();
//   keepAlive = l;  // never read
//   register.invokeExact(l);
TEST_F(FieldOpTrackerMethodHandleTest, argument_of_handle_call_escapes) {
  auto* keep_alive = DexField::make_field("LFoo;.keepAlive:LListener;")
                         ->make_concrete(ACC_PRIVATE | ACC_STATIC);
  m_cls->add_field(keep_alive);
  ClassCreator listener(DexType::make_type("LListener;"));
  listener.set_super(type::java_lang_Object());
  listener.add_method(DexMethod::make_method("LListener;.<init>:()V")
                          ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR,
                                          assembler::ircode_from_string(R"((
            (load-param-object v0)
            (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
            (return-void)
          ))"),
                                          /* is_virtual */ false));
  auto* listener_cls = listener.create();
  DexMethod::make_method("Ljava/lang/Object;.<init>:()V")
      ->make_concrete(ACC_PUBLIC | ACC_CONSTRUCTOR, /* is_virtual */ false);
  auto* init = add_method("LFoo;.init:(Ljava/lang/invoke/MethodHandle;)V",
                          std::string(R"((
    (load-param-object v0)
    (new-instance "LListener;")
    (move-result-pseudo-object v1)
    (invoke-direct (v1) "LListener;.<init>:()V")
    (sput-object v1 "LFoo;.keepAlive:LListener;")
    (invoke-polymorphic (v0 v1) ")") +
                              kInvokeExact +
                              R"(" "(LListener;)V")
    (return-void)
  ))");

  run_remove_unused_fields({listener_cls});

  EXPECT_TRUE(has_field_insn(init));
}

// A method handle outside code, here a static-put handle in an annotation,
// writes the field like one in code, and the write is not an initialization,
// so AccessMarking does not make the field final.
TEST_F(FieldOpTrackerMethodHandleTest, handle_outside_code_writes) {
  add_annotation_handle_put();
  Scope scope{m_cls};

  auto stats = field_op_tracker::analyze(scope);

  ASSERT_TRUE(stats.count(m_field));
  EXPECT_EQ(stats.at(m_field).reads, 0);
  EXPECT_EQ(stats.at(m_field).writes, 1);
  EXPECT_EQ(stats.at(m_field).init_writes, 0);
}

// An annotation that names a field as a plain value reads it, and a get handle
// in the same annotation reads its field once.
TEST_F(FieldOpTrackerMethodHandleTest, annotation_counts_each_value_once) {
  auto* g =
      DexField::make_field("LFoo;.g:I")->make_concrete(ACC_PUBLIC | ACC_STATIC);
  m_cls->add_field(g);
  auto* elements = new DexEncodedValueArray::Storage();
  elements->push_back(std::make_unique<DexEncodedValueField>(DEVT_FIELD, g));
  elements->push_back(std::make_unique<DexEncodedValueMethodHandle>(
      redex::make_method_handle(METHOD_HANDLE_TYPE_STATIC_GET, "LFoo;.f:I")));
  attach_annotation(std::make_unique<DexEncodedValueArray>(elements));
  Scope scope{m_cls};

  auto stats = field_op_tracker::analyze(scope);

  ASSERT_TRUE(stats.count(m_field));
  EXPECT_EQ(stats.at(m_field).reads, 1);
  EXPECT_EQ(stats.at(m_field).writes, 0);
  ASSERT_TRUE(stats.count(g));
  EXPECT_EQ(stats.at(g).reads, 1);
  EXPECT_EQ(stats.at(g).writes, 0);
}

// Two get handles of the same field in one annotation read it twice, and a
// plain field value of it in the same annotation once more.
TEST_F(FieldOpTrackerMethodHandleTest, annotation_counts_duplicate_handles) {
  auto* elements = new DexEncodedValueArray::Storage();
  for (int i = 0; i < 2; ++i) {
    elements->push_back(std::make_unique<DexEncodedValueMethodHandle>(
        redex::make_method_handle(METHOD_HANDLE_TYPE_STATIC_GET, "LFoo;.f:I")));
  }
  elements->push_back(
      std::make_unique<DexEncodedValueField>(DEVT_FIELD, m_field));
  attach_annotation(std::make_unique<DexEncodedValueArray>(elements));
  Scope scope{m_cls};

  auto stats = field_op_tracker::analyze(scope);

  ASSERT_TRUE(stats.count(m_field));
  EXPECT_EQ(stats.at(m_field).reads, 3);
  EXPECT_EQ(stats.at(m_field).writes, 0);
}

// A put handle outside code may put any object, which outlives the write.
TEST_F(FieldOpTrackerMethodHandleTest, object_put_through_handle_outside_code) {
  auto* o = DexField::make_field("LFoo;.o:Ljava/lang/Object;")
                ->make_concrete(ACC_PUBLIC | ACC_STATIC);
  m_cls->add_field(o);
  attach_annotation(
      std::make_unique<DexEncodedValueMethodHandle>(redex::make_method_handle(
          METHOD_HANDLE_TYPE_STATIC_PUT, "LFoo;.o:Ljava/lang/Object;")));
  Scope scope{m_cls};
  auto stats = field_op_tracker::analyze(scope);
  field_op_tracker::TypeLifetimes type_lifetimes;
  field_op_tracker::FieldWrites writes;

  field_op_tracker::analyze_writes(scope, stats, &type_lifetimes, &writes);

  EXPECT_EQ(writes.non_zero_written_fields.count_unsafe(o), 1);
  EXPECT_EQ(writes.non_vestigial_objects_written_fields.count_unsafe(o), 1);
}

// Without a lifetime policy, a put handle outside code still writes a value
// that may be non-zero, and an int field holds no object.
TEST_F(FieldOpTrackerMethodHandleTest,
       primitive_put_through_handle_outside_code_without_lifetimes) {
  add_annotation_handle_put();
  Scope scope{m_cls};
  auto stats = field_op_tracker::analyze(scope);
  field_op_tracker::FieldWrites writes;

  field_op_tracker::analyze_writes(scope, stats, /* type_lifetimes */ nullptr,
                                   &writes);

  EXPECT_EQ(writes.non_zero_written_fields.count_unsafe(m_field), 1);
  EXPECT_EQ(writes.non_vestigial_objects_written_fields.count_unsafe(m_field),
            0);
}

// A static-put handle outside code may write any value, not only the zero
// that the ordinary write stores, so the reads stay.
TEST_F(FieldOpTrackerMethodHandleTest,
       non_zero_written_only_through_handle_outside_code) {
  add_method("LFoo;.clear:()V", R"((
    (const v0 0)
    (sput v0 "LFoo;.f:I")
    (return-void)
  ))");
  auto* get = add_method("LFoo;.get:()I", R"((
    (sget "LFoo;.f:I")
    (move-result-pseudo v0)
    (return v0)
  ))");
  add_annotation_handle_put();

  run_remove_unused_fields();

  EXPECT_TRUE(has_field_insn(get));
}

// A static-get handle outside code, here the initial value of a static field,
// reads the field like one in code, so its writes stay.
TEST_F(FieldOpTrackerMethodHandleTest, read_only_through_handle_outside_code) {
  auto* set = add_method("LFoo;.set:(I)V", R"((
    (load-param v0)
    (sput v0 "LFoo;.f:I")
    (return-void)
  ))");
  m_cls->add_field(
      DexField::make_field("LFoo;.GET_F:Ljava/lang/invoke/MethodHandle;")
          ->make_concrete(
              ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
              std::make_unique<DexEncodedValueMethodHandle>(
                  redex::make_method_handle(METHOD_HANDLE_TYPE_STATIC_GET,
                                            "LFoo;.f:I"))));

  run_remove_unused_fields();

  EXPECT_TRUE(has_field_insn(set));
}
