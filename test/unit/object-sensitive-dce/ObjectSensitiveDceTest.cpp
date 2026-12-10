/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <functional>

#include <gtest/gtest.h>

#include <boost/algorithm/string/replace.hpp>

#include "ConfigFiles.h"
#include "Creators.h"
#include "DexUtil.h"
#include "IRAssembler.h"
#include "MethodUtil.h"
#include "ObjectSensitiveDcePass.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "Walkers.h"

class ObjectSensitiveDceTest : public RedexTest {
 public:
  ObjectSensitiveDceTest() {
    create_object_class();
    auto* object_ctor = method::java_lang_Object_ctor();
    object_ctor->set_access(ACC_PUBLIC | ACC_CONSTRUCTOR);
    object_ctor->set_external();
    type_class(type::java_lang_Object())->add_method(object_ctor);
  }
};

namespace {

// Runs ObjectSensitiveDcePass over this code, with `ADAPTER_SUPER`,
// `ADAPTER_SINK` and `ADAPTER_METHODS` replaced by `adapter_super`,
// `adapter_sink` (`LSink;` or `LSubSink;`) and `adapter_methods`, after `keep`
// marks the keep rules on Sink and SubSink, and returns `send`:
//
//   interface Sink { void consume(Object o); }
//   interface SubSink extends Sink {}
//   class Noop implements Sink { public void consume(Object o) {} }
//   class Adapter extends ADAPTER_SUPER implements ADAPTER_SINK {
//     ADAPTER_METHODS
//   }
//   class Box { int value; }
//   static void send(Sink sink) {
//     Box box = new Box();
//     box.value = 1;
//     sink.consume(box);
//   }
DexMethod* run_pass_on_send(
    const std::string& adapter_super,
    const std::string& adapter_methods,
    const std::string& adapter_sink = "LSink;",
    const std::function<void(DexClass* sink, DexClass* sub_sink)>& keep = {}) {
  ClassCreator sink_creator(DexType::make_type("LSink;"));
  sink_creator.set_super(type::java_lang_Object());
  sink_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  sink_creator.add_method(
      DexMethod::make_method("LSink;.consume:(Ljava/lang/Object;)V")
          ->make_concrete(ACC_PUBLIC | ACC_ABSTRACT, /* is_virtual */ true));
  auto* sink = sink_creator.create();
  ClassCreator sub_sink_creator(DexType::make_type("LSubSink;"));
  sub_sink_creator.set_super(type::java_lang_Object());
  sub_sink_creator.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  sub_sink_creator.add_interface(sink->get_type());
  auto* sub_sink = sub_sink_creator.create();
  if (keep) {
    keep(sink, sub_sink);
  }

  std::string adapter = R"(
    (class (public final) "LAdapter;" extends "ADAPTER_SUPER"
      ADAPTER_METHODS
    )
  )";
  boost::replace_all(adapter, "ADAPTER_SUPER", adapter_super);
  boost::replace_all(adapter, "ADAPTER_METHODS", adapter_methods);
  std::string user = R"(
    (class (public) "LUser;" extends "Ljava/lang/Object;"
      (method (public static) "LUser;.send:(LSink;)V"
        ((load-param-object v0)
         (new-instance "LBox;")
         (move-result-pseudo-object v1)
         (invoke-direct (v1) "LBox;.<init>:()V")
         (const v2 1)
         (iput v2 v1 "LBox;.value:I")
         (invoke-interface (v0 v1) "LSink;.consume:(Ljava/lang/Object;)V")
         (return-void)))
    )
  )";
  std::vector<DexClass*> classes{
      sink,
      sub_sink,
      assembler::class_from_string(R"(
        (class (public final) "LNoop;" extends "Ljava/lang/Object;"
          (method (public) "LNoop;.consume:(Ljava/lang/Object;)V"
            ((load-param-object v0)
             (load-param-object v1)
             (return-void)))
        )
      )"),
      assembler::class_from_string(adapter),
      assembler::class_from_string(R"(
        (class (public final) "LBox;" extends "Ljava/lang/Object;"
          (field (public) "LBox;.value:I")
          (method (public constructor) "LBox;.<init>:()V"
            ((load-param-object v0)
             (invoke-direct (v0) "Ljava/lang/Object;.<init>:()V")
             (return-void)))
        )
      )"),
      assembler::class_from_string(user),
  };
  classes[2]->set_interfaces(DexTypeList::make_type_list({sink->get_type()}));
  classes[3]->set_interfaces(
      DexTypeList::make_type_list({DexType::get_type(adapter_sink)}));
  DexStore store("classes");
  store.add_classes(classes);
  DexStoresVector stores({store});
  walk::code(build_class_scope(stores),
             [](DexMethod*, IRCode& code) { code.build_cfg(); });

  ObjectSensitiveDcePass pass;
  PassManager manager({&pass});
  ConfigFiles conf(Json::nullValue);
  conf.parse_global_config();
  manager.run_passes(stores, conf);
  return DexMethod::get_method("LUser;.send:(LSink;)V")->as_def();
}

size_t count_insns(const DexMethod* method) {
  const auto ii = InstructionIterable(method->get_code());
  return std::distance(ii.begin(), ii.end());
}

} // namespace

// An Adapter runs the `consume` it inherits from VendorRoot, which is missing
// from the input and may keep the box and read its value later, so `send`
// keeps the allocation, the store and the call.
TEST_F(ObjectSensitiveDceTest, callThatMayRunMethodOfMissingClassKeepsEffects) {
  auto* send = run_pass_on_send("LVendorRoot;", "");
  auto* code = send->get_code();
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_NEW_INSTANCE}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_IPUT}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_INVOKE_INTERFACE}), 1);
}

// An Adapter that is a Sink only through SubSink also runs the `consume` it
// inherits from VendorRoot, so `send` keeps its effects just the same.
TEST_F(ObjectSensitiveDceTest,
       callThatMayRunMethodOfMissingClassThroughSubinterfaceKeepsEffects) {
  auto* send = run_pass_on_send("LVendorRoot;", "", "LSubSink;");
  auto* code = send->get_code();
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_NEW_INSTANCE}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_IPUT}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_INVOKE_INTERFACE}), 1);
}

// With an Adapter whose own `consume` does nothing either, no implementation
// keeps the box, so `send` does nothing observable and only returns.
TEST_F(ObjectSensitiveDceTest, callWhoseImplementationsAreAllKnownIsRemoved) {
  auto* send = run_pass_on_send("Ljava/lang/Object;", R"(
    (method (public) "LAdapter;.consume:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (return-void)))
  )");
  EXPECT_EQ(count_insns(send), 2) << show(send->get_code());
}

namespace {

// `send` over an Adapter whose own `consume` does nothing either, with Sink,
// or SubSink with `kept_subinterface`, kept by a rule that keeps none of its
// methods.
DexMethod* run_pass_on_send_with_kept_interface(bool kept_subinterface) {
  return run_pass_on_send(
      "Ljava/lang/Object;", R"(
    (method (public) "LAdapter;.consume:(Ljava/lang/Object;)V"
      ((load-param-object v0)
       (load-param-object v1)
       (return-void)))
  )",
      "LSink;", [&](DexClass* sink, DexClass* sub_sink) {
        (kept_subinterface ? sub_sink : sink)->rstate.set_root();
      });
}

} // namespace

// A `java.lang.reflect.Proxy` created at run time may implement Sink, which a
// rule keeps without its methods, and its handler may keep the box. So `send`
// keeps the allocation, the store and the call, though every `consume` in the
// app does nothing.
TEST_F(ObjectSensitiveDceTest, callThatAProxyMayImplementKeepsEffects) {
  auto* code = run_pass_on_send_with_kept_interface(false)->get_code();
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_NEW_INSTANCE}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_IPUT}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_INVOKE_INTERFACE}), 1);
}

// The same when the rule keeps SubSink: a proxy for SubSink is a Sink too.
TEST_F(ObjectSensitiveDceTest,
       callThatAProxyOfASubinterfaceMayImplementKeepsEffects) {
  auto* code = run_pass_on_send_with_kept_interface(true)->get_code();
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_NEW_INSTANCE}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_IPUT}), 1);
  EXPECT_EQ(method::count_opcode_of_types(code, {OPCODE_INVOKE_INTERFACE}), 1);
}
