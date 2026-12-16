/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>

#include "Configurable.h"
#include "DeterministicContainers.h"
#include "DexStore.h"
#include "DexVersion.h"
#include "RedexProperties.h"
#include "Traits.h"

class AnalysisUsage;
struct ConfigFiles;
class PassManager;

class Pass : public Configurable {
 public:
  enum Kind {
    TRANSFORMATION,
    ANALYSIS,
  };

  explicit Pass(std::string name, Kind kind = TRANSFORMATION);

  const std::string& name() const { return m_name; }

  std::string get_config_name() override { return name(); }

  bool is_analysis_pass() const { return m_kind == ANALYSIS; }

  // The highest dex version whose input features this pass handles correctly:
  // the features that DexVersion.h lists for each version up to it.
  // PassManager aborts before calling `run_pass` on input of a later version in
  // which its feature scan finds a feature that this pass's version lacks and
  // the input's version has; the known gaps in DexVersion.h say what the scan
  // misses and what else it counts. Raising it to dex_version::kMethodHandles
  // or more takes on the contract in DexMethodHandle.h: each decision to delete
  // a member, change a prototype, make a method static or merge a class asks
  // `method::MethodHandlePins`. A pass that returns
  // dex_version::kConstMethodHandles claims the input features through dex 039.
  // Raise it to dex 039 only together with adding the pass to
  // test/instr/MethodHandleExecTest.config, whose test runs a dex 039 app on
  // ART after the listed passes optimize it together. Declaring dex 038 or 039
  // also enrolls the pass in test/integ/MethodHandleMatrixPassManagerTest.cpp,
  // with no edit to that test: it runs every registered pass on each generated
  // program whose dex version is not newer than the one the pass declares.
  virtual int pass_support_dex_version() { return dex_version::kBaseline; }

  bool need_dex_version_support(int input_dex_version,
                                int check_against_version) {
    return input_dex_version >= check_against_version &&
           pass_support_dex_version() < check_against_version;
  }

  virtual void destroy_analysis_result() {
    always_assert_log(m_kind != ANALYSIS,
                      "destroy_analysis_result not implemented for %s",
                      m_name.c_str());
  }

  virtual redex_properties::PropertyInteractions get_property_interactions()
      const {
    return {};
  }

  /**
   * All passes' eval_pass are run, and then all passes' run_pass are run. This
   * allows each pass to evaluate its rules in terms of the original input,
   * without other passes changing the identity of classes. You should NOT
   * change anything in the dex stores in eval_pass. There is no protection
   * against doing so, this is merely a convention.
   *
   * eval_pass runs before PassManager builds CFGs for run_pass: code is
   * normally linear then, but an earlier pass's eval_pass can leave methods
   * with built CFGs.
   * run_pass receives every method that has code with its CFG built
   * (PassManager calls ensure_cfg() right before it) and must leave every
   * such method with its CFG built, methods it creates included;
   * PassManager asserts this after the pass. Use code->cfg() directly there.
   */

  virtual void eval_pass(DexStoresVector& /* stores */,
                         ConfigFiles& /* conf */,
                         PassManager& /* mgr */) {}
  virtual void run_pass(DexStoresVector& stores,
                        ConfigFiles& conf,
                        PassManager& mgr) = 0;

  virtual void set_analysis_usage(AnalysisUsage& analysis_usage) const;

  Configurable::Reflection reflect() override;

  virtual std::unique_ptr<Pass> clone(const std::string& /*new_name*/) const {
    return nullptr;
  }

 private:
  const std::string m_name;
  Kind m_kind;
};

/**
 * In certain cases, a pass will need to operate on a fragment of code (e.g. a
 * package or a class prefix), either without requiring knowledge from the other
 * packages or not committing any changes. PartialPasses will be added a
 * `run_on_packages` config option automatically and this base class takes care
 * of building class scopes based on known DexStore names. If the
 * `run_on_packages` config is an empty set of class prefixes, the pass will
 * operate on the entire program.
 */

class PartialPass : public Pass {
 public:
  explicit PartialPass(const ::std::string& name) : Pass(name) {}
  void bind_config() final {
    bind("run_on_packages", {}, m_select_packages);
    bind_partial_pass_config();
  }
  virtual void bind_partial_pass_config() {}

  void run_pass(DexStoresVector& whole_program_stores,
                ConfigFiles& conf,
                PassManager& mgr) final;

  virtual void run_partial_pass(DexStoresVector& whole_program_stores,
                                Scope current_scope,
                                ConfigFiles& conf,
                                PassManager& mgr) = 0;

 protected:
  Scope build_class_scope_with_packages_config(const DexStoresVector& stores);

 private:
  UnorderedSet<std::string> m_select_packages;
};
