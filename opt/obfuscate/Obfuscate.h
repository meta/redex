/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

// Relies on L07: renames members no rule keeps by name.
class ObfuscatePass : public Pass {
 public:
  ObfuscatePass() : Pass("ObfuscatePass") {}

  std::string get_config_doc() override {
    return "Renames fields and methods (classes are renamed by "
           "`RenameClassesPassV2`) to short generated identifiers of three "
           "or more characters, avoiding names that would collide with "
           "members that keep their names, and giving a virtual method and "
           "all its overrides the same new name. Members kept by a `-keep` "
           "rule without `allowobfuscation`, constructors and static "
           "initializers, members of library classes, and virtual methods "
           "that override or implement library methods keep their names. "
           "References are retargeted to the renamed definitions, which can "
           "make a class public when such a reference comes from another "
           "package.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NoResolvablePureRefs, Preserves},
        {InitialRenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

  void bind_config() final { trait(Traits::Pass::unique, true); }

  struct Config {
    bool avoid_colliding_debug_name{false};
  };

 private:
  Config m_config;
};

struct RenameStats {
  size_t fields_total = 0;
  size_t fields_renamed = 0;
  size_t dmethods_total = 0;
  size_t dmethods_renamed = 0;
  size_t vmethods_total = 0;
  size_t vmethods_renamed = 0;
  size_t classes_made_public{0};
};

void obfuscate(Scope& classes,
               RenameStats& stats,
               const ObfuscatePass::Config& config);
