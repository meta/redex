/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"
#include "PassManager.h"

/**
 * This pass unmarks some over-strict proguard keep rule so that we can still
 * remove or optimize them.
 * To unmark keep rule like "-keep class * extend xxx" put the superclass
 * in "supercls_list".
 * To unmark keep for a certain class or a certain package, put the class path
 * in "package_list".
 * This pass should be put at beginning of passes list.
 */
class UnmarkProguardKeepPass : Pass {
 public:
  UnmarkProguardKeepPass() : Pass("UnmarkProguardKeepPass") {}

  std::string get_config_doc() override {
    return "Lets later passes shrink selected classes even if a ProGuard "
           "rule keeps them. It leaves member and name protection unchanged, "
           "and resources can still keep a class alive. Run it before the "
           "passes that should see the relaxed rules, such as "
           "`RemoveUnreachablePass`.";
  }

  void bind_config() override {
    bind("supercls_list", {}, m_supercls_list,
         "List superclass or interface descriptors such as "
         "`Lcom/example/Plugin;` to let Redex shrink their descendants, "
         "even when a keep rule matched them. This matches indirect "
         "subclasses and implementors as well, but listing "
         "`Ljava/lang/Object;` matches nothing.");
    bind("package_list", {}, m_package_list,
         "Substrings matched against class descriptors, such as "
         "`Lcom/example/legacy/`; every class whose descriptor contains "
         "one loses its class-level keep protection.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  std::vector<std::string> m_supercls_list;
  std::vector<std::string> m_package_list;
};
