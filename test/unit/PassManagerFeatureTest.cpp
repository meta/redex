/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <gtest/gtest.h>
#include <string>
#include <utility>
#include <vector>

#include "ClassReorderingPass.h"
#include "ConfigFiles.h"
#include "Creators.h"
#include "DexAnnotation.h"
#include "IRAssembler.h"
#include "IRCode.h"
#include "PassManager.h"
#include "RedexTest.h"
#include "RedexTestUtils.h"
#include "TypeUtil.h"

namespace {

class FeatureCheckPass : public Pass {
 public:
  explicit FeatureCheckPass(const std::string& name,
                            int supported_dex_version = 35)
      : Pass(name), m_supported_dex_version(supported_dex_version) {}
  int pass_support_dex_version() override { return m_supported_dex_version; }
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {
    ++runs;
  }
  size_t runs{0};

 private:
  int m_supported_dex_version;
};

struct PassManagerFeatureTest : public RedexTest {
  static std::vector<DexStore> stores(DexMethod* method,
                                      bool is_interface = false) {
    ClassCreator creator(method->get_class());
    creator.set_super(type::java_lang_Object());
    creator.set_access(is_interface ? ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT
                                    : ACC_PUBLIC);
    creator.add_method(method);
    DexStore store("classes");
    store.add_classes({creator.create()});
    std::vector<DexStore> result;
    result.push_back(std::move(store));
    return result;
  }

  struct Outcome {
    size_t runs;
    std::string error;
  };

  // Runs PassManager on `input` so that a test can check whether it runs one
  // pass and refuses the next: FeatureCheckPass declares
  // `supported_dex_version`, and LaterFeatureCheckPass after it keeps the dex
  // 035 default. Returns how many times FeatureCheckPass ran and the abort
  // message, if any; the message names the refused pass. ClassReorderingPass is
  // in the pipeline because PassManager requires it for dex 037 and later
  // input.
  static Outcome run(std::vector<DexStore> input,
                     int version,
                     int supported_dex_version) {
    FeatureCheckPass pass("FeatureCheckPass", supported_dex_version);
    FeatureCheckPass later("LaterFeatureCheckPass");
    ClassReorderingPass reorder;
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    RedexOptions options;
    options.input_dex_version = version;
    PassManager manager({&pass, &later, &reorder}, config, options);
    try {
      manager.run_passes(input, config);
    } catch (const RedexException& error) {
      return {pass.runs, error.what()};
    }
    return {pass.runs, ""};
  }

  static Outcome run(DexMethod* method,
                     int version,
                     int supported_dex_version,
                     bool is_interface = false) {
    return run(stores(method, is_interface), version, supported_dex_version);
  }

  static void run_rejecting(DexMethod* method,
                            int version,
                            const std::string& expected,
                            bool is_interface = false) {
    run_rejecting(stores(method, is_interface), version, expected);
  }

  static void run_rejecting(std::vector<DexStore> input,
                            int version,
                            const std::string& expected) {
    auto [runs, error] = run(std::move(input), version, 35);
    EXPECT_NE(std::string::npos, error.find(expected)) << error;
    EXPECT_EQ(0, runs);
  }
};

TEST_F(PassManagerFeatureTest, featureless_versions_pass_cached_checks) {
  for (int version : {35, 37, 38, 39}) {
    auto* method = assembler::method_from_string(
        "(method (public static) \"LFeatureFree" + std::to_string(version) +
        ";.empty:()V\" ((return-void)))");
    auto input = stores(method);
    FeatureCheckPass first("FirstFeatureCheck");
    FeatureCheckPass second("SecondFeatureCheck");
    ClassReorderingPass reorder;
    ConfigFiles config(Json::nullValue);
    config.parse_global_config();
    RedexOptions options;
    options.input_dex_version = version;
    PassManager manager({&first, &second, &reorder}, config, options);
    EXPECT_NO_THROW(manager.run_passes(input, config));
    EXPECT_EQ(1, first.runs);
    EXPECT_EQ(1, second.runs);
    EXPECT_NO_THROW(manager.run_passes(input, config));
    EXPECT_EQ(2, first.runs);
    EXPECT_EQ(2, second.runs);
  }
}

TEST_F(PassManagerFeatureTest, default_interface_methods_still_reject) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFeatureInterface;.body:()V"
      ((load-param-object v0)(return-void))))");
  run_rejecting(method, 37,
                "Input APK has dex37 features that this pass FeatureCheckPass "
                "doesn't support",
                true);
}

// Static interface methods are dex 037 code too: before 037, an interface
// holds code only in its static initializer, and a call may not name an
// interface method except through invoke-interface.
TEST_F(PassManagerFeatureTest, static_interface_methods_reject) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFeatureStaticInterface;.body:()V"
      ((return-void))))");
  run_rejecting(method, 37,
                "Input APK has dex37 features that this pass FeatureCheckPass "
                "doesn't support",
                true);
}

// Dex 035 interfaces may have a static initializer.
TEST_F(PassManagerFeatureTest, interface_static_initializers_pass) {
  auto* clinit = assembler::method_from_string(R"(
    (method (static constructor) "LFeatureInterfaceClinit;.<clinit>:()V"
      ((return-void))))");
  auto input = stores(clinit, /* is_interface */ true);
  FeatureCheckPass pass("FeatureCheckPass");
  ClassReorderingPass reorder;
  ConfigFiles config(Json::nullValue);
  config.parse_global_config();
  RedexOptions options;
  options.input_dex_version = 37;
  PassManager manager({&pass, &reorder}, config, options);
  EXPECT_NO_THROW(manager.run_passes(input, config));
  EXPECT_EQ(1, pass.runs);
}

TEST_F(PassManagerFeatureTest, invoke_static_of_interface_methods_reject) {
  auto* caller = assembler::method_from_string(R"(
    (method (public static) "LFeatureStaticCaller;.call:()V"
      ((invoke-static () "LFeatureStaticCallee;.body:()V")
       (return-void))))");
  auto input = stores(caller);
  ClassCreator callee(DexType::make_type("LFeatureStaticCallee;"));
  callee.set_super(type::java_lang_Object());
  callee.set_access(ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
  input[0].get_dexen()[0].push_back(callee.create());
  run_rejecting(std::move(input), 37,
                "Input APK has dex37 features that this pass FeatureCheckPass "
                "doesn't support");
}

TEST_F(PassManagerFeatureTest,
       earlier_features_in_newer_versions_still_reject) {
  for (int version : {38, 39}) {
    auto* method = assembler::method_from_string(
        "(method (public) \"LFeatureInterface" + std::to_string(version) +
        ";.body:()V\" ((load-param-object v0)(return-void)))");
    run_rejecting(
        method, version,
        "Input APK has dex37 features that this pass FeatureCheckPass "
        "doesn't support",
        true);
  }
}

TEST_F(PassManagerFeatureTest, method_type_constants_still_reject) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFeatureMethodType;.constant:()V"
      ((return-void))))");
  method->get_code()->set_registers_size(1);
  method->get_code()->insert_after(
      nullptr,
      {(new IRInstruction(OPCODE_CONST_METHOD_TYPE))
           ->set_proto(DexProto::make_proto(type::_void(),
                                            DexTypeList::make_type_list({}))),
       (new IRInstruction(IOPCODE_MOVE_RESULT_PSEUDO_OBJECT))->set_dest(0)});
  run_rejecting(method, 39,
                "Input APK has dex39 features that this pass FeatureCheckPass "
                "doesn't support");
}

// The method handles and method types that static field values and
// annotations hold are dex 038 data, like those of call sites, so a pass
// that supports only dex 035 does not run on them.
TEST_F(PassManagerFeatureTest, encoded_method_handles_and_types_reject) {
  for (int version : {38, 39}) {
    auto suffix = std::to_string(version);
    auto* holder = assembler::method_from_string(
        "(method (public static) \"LFeatureStaticValue" + suffix +
        ";.empty:()V\" ((return-void)))");
    auto input = stores(holder);
    type_class(holder->get_class())
        ->add_field(
            DexField::make_field("LFeatureStaticValue" + suffix +
                                 ";.HANDLE:Ljava/lang/invoke/MethodHandle;")
                ->make_concrete(
                    ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                    std::make_unique<DexEncodedValueMethodHandle>(
                        redex::make_method_handle(
                            METHOD_HANDLE_TYPE_INVOKE_STATIC,
                            "LFeatureStaticValue" + suffix + ";.empty:()V"))));
    run_rejecting(std::move(input), version,
                  "Input APK has dex38 features that this pass "
                  "FeatureCheckPass doesn't support");

    auto* annotated = assembler::method_from_string(
        "(method (public static synthetic) \"LFeatureAnnotation" + suffix +
        ";.take:(I)V\" ((load-param v0) (return-void)))");
    auto annotation = std::make_unique<DexAnnotation>(
        DexType::make_type("LAnno;"), DAV_RUNTIME);
    auto* elements = new DexEncodedValueArray::Storage();
    elements->push_back(std::make_unique<DexEncodedValueMethodType>(
        DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}))));
    annotation->add_element("value",
                            std::make_unique<DexEncodedValueArray>(elements));
    auto annotation_set = std::make_unique<DexAnnotationSet>();
    annotation_set->add_annotation(std::move(annotation));
    annotated->attach_param_annotation_set(0, std::move(annotation_set));
    run_rejecting(annotated, version,
                  "Input APK has dex38 features that this pass "
                  "FeatureCheckPass doesn't support");
  }
}

TEST_F(PassManagerFeatureTest, dex38_pass_runs_on_dex39_invoke_polymorphic) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFeaturePolymorphic;.call:(Ljava/lang/invoke/MethodHandle;)V"
      ((load-param-object v0)
       (invoke-polymorphic (v0) "Ljava/lang/invoke/MethodHandle;.invokeExact:([Ljava/lang/Object;)Ljava/lang/Object;" "()V")
       (return-void))))");
  auto [runs, error] = run(method, 39, 38);
  EXPECT_EQ(1, runs);
  EXPECT_NE(std::string::npos,
            error.find("Input APK has dex38 features that this pass "
                       "LaterFeatureCheckPass doesn't support"))
      << error;
}

TEST_F(PassManagerFeatureTest, dex38_pass_rejects_dex39_method_type_constants) {
  auto* method = assembler::method_from_string(R"(
    (method (public static) "LFeatureMethodType38;.constant:()V"
      ((const-method-type "()V")
       (move-result-pseudo-object v0)
       (return-void))))");
  auto [runs, error] = run(method, 39, 38);
  EXPECT_EQ(0, runs);
  EXPECT_NE(std::string::npos,
            error.find("Input APK has dex39 features that this pass "
                       "FeatureCheckPass doesn't support"))
      << error;
}

TEST_F(PassManagerFeatureTest, dex37_pass_runs_on_dex38_default_methods) {
  auto* method = assembler::method_from_string(R"(
    (method (public) "LFeatureDefault;.body:()V"
      ((load-param-object v0)(return-void))))");
  auto [runs, error] = run(method, 38, 37, true);
  EXPECT_EQ(1, runs);
  EXPECT_NE(std::string::npos,
            error.find("Input APK has dex37 features that this pass "
                       "LaterFeatureCheckPass doesn't support"))
      << error;
}

} // namespace
