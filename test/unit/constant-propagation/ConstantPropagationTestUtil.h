/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <utility>

#include "ConstantPropagationAnalysis.h"
#include "ConstantPropagationTransform.h"
#include "DexUtil.h"
#include "RedexTest.h"

namespace cp = constant_propagation;

namespace constant_propagation {
// Runs the steps of `Transform::apply` on their own.
struct TransformTestHelper {
  static void apply_forward_targets(Transform& tf,
                                    const intraprocedural::FixpointIterator& fp,
                                    cfg::ControlFlowGraph& cfg,
                                    DexType* declaring_type,
                                    const XStoreRefs* xstores) {
    tf.apply_forward_targets(fp, cfg, /* is_static */ false, declaring_type,
                             /* proto */ nullptr, xstores);
  }
};
} // namespace constant_propagation

enum class ConstPropMode {
  OnlyForwardTargets,
  DontForwardTargets,
  All,
};

struct ConstantPropagationTest : public RedexTest {
  // Runs the transform on `code` as code of no method. The
  // `Intrinsics.areEqual` swap needs a method prototype, so it is off.
  // `mode`, not `transform_config.forward_targets`, decides whether branches
  // are forwarded; `OnlyForwardTargets` runs branch forwarding alone.
  static void do_const_prop(
      IRCode* code,
      const std::function<void(const IRInstruction*, ConstantEnvironment*)>&
          insn_analyzer = cp::ConstantPrimitiveAnalyzer(),
      const cp::Transform::Config& transform_config = cp::Transform::Config(),
      ConstPropMode mode = ConstPropMode::DontForwardTargets,
      const XStoreRefs* xstores = nullptr,
      DexType* declaring_type = nullptr) {
    code->build_cfg();
    cp::NullCheckMethods state;
    cp::intraprocedural::FixpointIterator intra_cp(
        code->cfg(), insn_analyzer,
        cp::intraprocedural::make_default_no_throw_analyzer(&state));
    intra_cp.run(ConstantEnvironment());
    auto config = transform_config;
    config.swap_kotlin_areequal = false;
    config.forward_targets = mode == ConstPropMode::All;
    cp::Transform tf(config, state);
    if (mode == ConstPropMode::OnlyForwardTargets) {
      cp::TransformTestHelper::apply_forward_targets(tf, intra_cp, code->cfg(),
                                                     declaring_type, xstores);
    } else {
      tf.apply(intra_cp, cp::WholeProgramState(), code->cfg(), xstores,
               /* is_static */ false, declaring_type, /* proto */ nullptr);
    }
    code->clear_cfg();
  }

  // Overload that takes a DexMethod* and calls apply(), running all
  // transform phases including those that require method info.
  static void do_const_prop(
      DexMethod* method,
      const std::function<void(const IRInstruction*, ConstantEnvironment*)>&
          insn_analyzer = cp::ConstantPrimitiveAnalyzer(),
      const cp::Transform::Config& transform_config = cp::Transform::Config()) {
    auto* code = method->get_code();
    code->build_cfg();
    cp::NullCheckMethods state;
    cp::intraprocedural::FixpointIterator intra_cp(
        code->cfg(), insn_analyzer,
        cp::intraprocedural::make_default_no_throw_analyzer(&state));
    intra_cp.run(ConstantEnvironment());
    cp::Transform tf(transform_config, state);
    tf.apply(intra_cp, cp::WholeProgramState(), code->cfg(), nullptr,
             is_static(method), method->get_class(), method->get_proto());
    code->clear_cfg();
  }
};

// Scoped MinimizeSubdomainsBase instance.
template <class T>
class ScopedMinimizeSubdomains
    : public signed_constant_domain_internal::MinimizeSubdomainsSingleton {
  static_assert(
      std::is_base_of_v<signed_constant_domain_internal::MinimizeSubdomainsBase,
                        T>);

 public:
  explicit ScopedMinimizeSubdomains(const T* scoped_have_no_intersection) {
    scoped_instance = scoped_have_no_intersection;
    old_instance = std::move(instance);
    instance.reset(scoped_have_no_intersection);
  }
  ~ScopedMinimizeSubdomains() { instance = std::move(old_instance); }
  const T& get() { return *scoped_instance; }

 private:
  std::unique_ptr<const signed_constant_domain_internal::MinimizeSubdomainsBase>
      old_instance;
  const T* scoped_instance;
};
