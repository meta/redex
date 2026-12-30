/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <string>
#include <vector>

#include "ControlFlow.h"
#include "Pass.h"
#include "PassManager.h"

/*
 * Some libraries look a class up by name to find out whether the app contains
 * it, although that is settled when the app is built. For example, when
 * kotlinx.coroutines creates `Dispatchers.Main` on Android, it calls
 *
 *   Class.forName("kotlinx.coroutines.test.internal.TestMainDispatcherFactory",
 *                 true, MainDispatcherFactory.class.getClassLoader())
 *
 * and catches the ClassNotFoundException when the app does not contain
 * kotlinx-coroutines-test. A failed lookup through an app's class loader can
 * search the boot class path, the shared libraries, every dex file of the app
 * and further class loaders, and create and throw a ClassNotFoundException on
 * the way.
 *
 * `closed_world_prefixes` names class descriptor prefixes, such as
 * `Lkotlinx/coroutines/test/`, under which the configuration promises that a
 * class the app does not define cannot be loaded at run time either, through
 * any class loader: not from the boot class path, a shared library, code the
 * app loads from elsewhere, or an instrumentation APK. Relies on L31: Redex
 * assumes this promise; it cannot check it.
 *
 * Two kinds of lookup of a class under such a prefix that no class in the
 * scope defines, an app class or a library class Redex loaded, then always
 * fail:
 *
 * - A call of `Class.forName(String)` or `Class.forName(String, boolean,
 *   ClassLoader)` whose name argument is always one string constant that names
 *   the class throws ClassNotFoundException.
 * - A `const-class` of the class throws NoClassDefFoundError: ART resolves the
 *   type through the same class loaders and turns their ClassNotFoundException
 *   into a NoClassDefFoundError. It does not record the failure, so every
 *   execution looks the class up again.
 *
 * The pass replaces the lookup:
 *
 * - With a jump to the first handler that catches the exception the lookup
 *   throws, when that handler does not read the exception. A handler that
 *   starts with a `move-exception` whose value nothing uses loses that
 *   instruction. For example,
 *
 *     try { c = Class.forName("kotlinx.coroutines.test.X"); ... }
 *     catch (ClassNotFoundException e) { c = null; }
 *
 *   becomes `c = null`, with no lookup and no exception.
 *
 * - Otherwise, with code that throws a new exception of that type, whose
 *   message is the class name (`Class.forName`) or "Failed resolution of: "
 *   and the descriptor (`const-class`), as ART's are.
 *
 * The call's arguments are still computed. Blocks that only the lookup's
 * normal successor reached become unreachable, and the pass removes them;
 * later passes fold what the removed code computed.
 *
 * Left alone are names that are not binary class names (an array name, or one
 * with a '/'), `const-class` of array types, other instructions that resolve
 * a type, and methods with `no_optimizations`. The pass may run at any point:
 * a class that no longer exists in the scope when it runs, because an earlier
 * pass removed it, is not in the output either.
 */
class ResolveAbsentClassLookupsPass : public Pass {
 public:
  struct Stats {
    size_t lookups_resolved_to_handler{0};
    size_t lookups_resolved_to_throw{0};

    Stats& operator+=(const Stats& that) {
      lookups_resolved_to_handler += that.lookups_resolved_to_handler;
      lookups_resolved_to_throw += that.lookups_resolved_to_throw;
      return *this;
    }
    void report(PassManager& mgr) const {
      mgr.incr_metric("lookups_resolved_to_handler",
                      lookups_resolved_to_handler);
      mgr.incr_metric("lookups_resolved_to_throw", lookups_resolved_to_throw);
    }
  };

  ResolveAbsentClassLookupsPass() : Pass("ResolveAbsentClassLookupsPass") {}

  std::string get_config_doc() override {
    return "Replaces lookups of a class under one of the "
           "`closed_world_prefixes` that the app does not define with what "
           "they do: a `Class.forName` call with a constant name throws a "
           "ClassNotFoundException, a `const-class` a NoClassDefFoundError. "
           "When the handler that catches it does not read the exception, the "
           "lookup becomes a jump to that handler.";
  }

  void bind_config() override;

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoInitClassInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {NoSpuriousGetClassCalls, Preserves},
        {NoUnreachableInstructions, Preserves},
        {RenameClass, Preserves},
    };
  }

  /*
   * Rewrites the lookups in `cfg` as the comment on the class describes, for
   * the given descriptor prefixes. Empty `closed_world_prefixes` change
   * nothing.
   */
  static Stats process_for_code(
      cfg::ControlFlowGraph& cfg,
      const std::vector<std::string>& closed_world_prefixes);

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

 private:
  std::vector<std::string> m_closed_world_prefixes;
};
