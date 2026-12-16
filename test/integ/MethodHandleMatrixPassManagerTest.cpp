/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

// Runs each pass that declares dex 038 or 039 support on every program of the
// generated method handle matrix (MethodHandleMatrixTestHelper.h) whose dex
// version is not newer than the one the pass declares, and checks the program
// Redex writes.

#include <gmock/gmock.h>
#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <vector>

#include "ConfigFiles.h"
#include "DexClass.h"
#include "DexFileTestHelper.h"
#include "DexMethodHandle.h"
#include "DexStore.h"
#include "IRCode.h"
#include "IRInstruction.h"
#include "MethodHandleMatrixTestHelper.h"
#include "Pass.h"
#include "PassManager.h"
#include "PassRegistry.h"
#include "RedexException.h"
#include "RedexOptions.h"
#include "RedexTestUtils.h"
#include "RegAllocLoweringTestHelper.h"
#include "Resolver.h"
#include "Walkers.h"

namespace {

class MethodHandleMatrixPassManagerTest : public MethodHandleMatrixFixture {};

// A pass that keeps the dex 035 default of `pass_support_dex_version`, as
// every pass does until it declares more.
class UndeclaredPass : public Pass {
 public:
  UndeclaredPass() : Pass("MethodHandleMatrixUndeclaredPass") {}
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override {
    ++runs;
  }
  size_t runs{0};
};

UndeclaredPass s_undeclared_pass;

// Runs `pass_names` on the case's program through PassManager the way
// redex-all does: activated by name from a config, given the input's real dex
// version, with `Main` and `Main.main` kept as roots. Returns the program after
// the passes.
DexClasses run_passes_on_case(const MatrixCase& c,
                              const std::vector<std::string>& pass_names) {
  DexMetadata dm;
  dm.set_id("classes");
  DexStore store(dm);
  store.add_classes(load_dex_file(matrix_path(c, ".dex"), c.version));
  // As `-keep class fixture.Main { static void main(java.lang.String[]); }`
  // would.
  auto* main =
      DexMethod::get_method("Lfixture/Main;.main:([Ljava/lang/String;)V");
  always_assert(main != nullptr && main->is_def());
  main->as_def()->rstate.set_root();
  type_class(main->get_class())->rstate.set_root();
  std::vector<DexStore> stores;
  stores.emplace_back(std::move(store));

  Json::Value json;
  for (const auto& name : pass_names) {
    json["redex"]["passes"].append(name);
  }
  ConfigFiles conf(json);
  conf.parse_global_config();
  auto outdir = redex::make_tmp_dir("method_handle_matrix_%%%%%%%%");
  conf.set_outdir(outdir.path);
  RedexOptions options;
  options.input_dex_version = c.version;
  PassManager manager(PassRegistry::get().get_passes(), conf, options);
  manager.run_passes(stores, conf);
  return stores.front().get_dexen().front();
}

// `pass` followed by the two passes every pipeline runs: the
// ClassReorderingPass that dex 037+ input requires and the RegAllocPass that
// allocates the registers of the output; just those two when `pass` is one of
// them.
std::vector<std::string> pipeline_ending_with_required_passes(
    const Pass& pass) {
  std::vector<std::string> pipeline{"ClassReorderingPass", "RegAllocPass"};
  if (std::find(pipeline.begin(), pipeline.end(), pass.name()) ==
      pipeline.end()) {
    pipeline.insert(pipeline.begin(), pass.name());
  }
  return pipeline;
}

// Every method and field that a method handle of `classes` names is defined
// in `classes`. A handle may name an abstract method, such as
// `Face.interfaceValue`. Calls through it run on a `Main` object, so `Main`
// must still implement it, or the call would throw `AbstractMethodError`.
void expect_method_handle_targets_defined(const DexClasses& classes) {
  const auto* main_cls = type_class(DexType::get_type("Lfixture/Main;"));
  ASSERT_NE(main_cls, nullptr);
  walk::opcodes(classes, [&](DexMethod*, IRInstruction* insn) {
    for_each_method_handle(insn, [&](const DexMethodHandle* handle) {
      if (!DexMethodHandle::isInvokeType(handle->type())) {
        EXPECT_TRUE(handle->fieldref()->is_def()) << describe_handle(handle);
        return;
      }
      const auto* ref = handle->methodref();
      ASSERT_TRUE(ref->is_def()) << describe_handle(handle);
      if (is_abstract(ref->as_def())) {
        const auto* impl =
            resolve_virtual(main_cls, ref->get_name(), ref->get_proto());
        EXPECT_TRUE(impl != nullptr && impl->get_code() != nullptr)
            << describe_handle(handle) << " has no implementation in Main";
      }
    });
  });
}

// PassManager refuses a pass on input whose dex version is newer than the one
// the pass declares in `pass_support_dex_version`, when its feature scan finds
// a feature the pass's version lacks. Each program uses features of its own dex
// version. Each pass registered in this binary that declares support for the
// case's version runs on the case's program, before the passes every pipeline
// ends with. The program written and read back keeps its call sites, method
// handles and method types and the definitions they name, and must pass the
// type checker. A pass that keeps the dex 035 default is refused before it
// runs.
TEST_P(MethodHandleMatrixPassManagerTest,
       PassManagerRunsExactlyThePassesWithDexSupport) {
  const auto& c = GetParam();
  const auto expected = read_lines(matrix_path(c, ".expected"));
  std::vector<std::vector<std::string>> pipelines;
  for (Pass* pass : PassRegistry::get().get_passes()) {
    if (pass->pass_support_dex_version() < c.version) {
      continue;
    }
    // ClassReorderingPass and RegAllocPass both get the pipeline of just the
    // two; run it once.
    auto pipeline = pipeline_ending_with_required_passes(*pass);
    if (std::find(pipelines.begin(), pipelines.end(), pipeline) ==
        pipelines.end()) {
      pipelines.push_back(std::move(pipeline));
    }
  }
  for (const auto& pipeline : pipelines) {
    SCOPED_TRACE(pipeline.front());
    reset_context();
    auto result = run_passes_on_case(c, pipeline);
    auto tmpdir = redex::make_tmp_dir("method_handle_matrix_%%%%%%%%");
    const auto output =
        write_dex_file(std::move(result), tmpdir.path, c.version);
    reset_context();
    const auto reloaded = load_dex_file(output, c.version);
    EXPECT_EQ(describe_dynamic_invokes(reloaded), expected);
    expect_method_handle_targets_defined(reloaded);
    walk::code(reloaded,
               [](DexMethod* method, IRCode&) { expect_type_correct(method); });
  }

  reset_context();
  s_undeclared_pass.runs = 0;
  EXPECT_THAT(
      [&] {
        run_passes_on_case(c,
                           {s_undeclared_pass.name(), "ClassReorderingPass"});
      },
      testing::ThrowsMessage<RedexException>(
          testing::HasSubstr("Input APK has dex" + std::to_string(c.version) +
                             " features that this pass " +
                             s_undeclared_pass.name() + " doesn't support")));
  EXPECT_EQ(s_undeclared_pass.runs, 0u);
}

INSTANTIATE_TEST_SUITE_P(Matrix,
                         MethodHandleMatrixPassManagerTest,
                         testing::ValuesIn(all_cases()),
                         matrix_case_test_name);

} // namespace
