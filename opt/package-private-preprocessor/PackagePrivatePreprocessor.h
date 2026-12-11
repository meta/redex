/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "ConcurrentContainers.h"
#include "ControlFlow.h"
#include "Pass.h"
#include "TypeInference.h"

// Relies on L07: renames the methods that only appear to override a
// package-private method of another package, if no rule keeps their names.
// Relies on L13: classes and members reached through
// package-private access become public.
class PackagePrivatePreprocessorPass : public Pass {
 public:
  PackagePrivatePreprocessorPass() : Pass("PackagePrivatePreprocessorPass") {}

  std::string get_config_doc() override {
    return "Prepares the app for passes that make everything public or "
           "rename packages: classes and members reached through "
           "package-private access are made public, and a method that only "
           "appears to override an inaccessible package-private method of "
           "another package is renamed, together with its overrides, so "
           "later widening cannot join the two. Run it before "
           "`MakePublicPass` and other passes that erase package-private "
           "distinctions.";
  }

  struct Stats {
    int unresolved_types{0};
    int external_inaccessible_types{0};
    int internal_inaccessible_types{0};

    int unresolved_fields{0};
    int external_inaccessible_private_fields{0};
    int external_inaccessible_fields{0};
    int internal_inaccessible_fields{0};

    int unresolved_methods{0};
    int external_inaccessible_private_methods{0};
    int external_inaccessible_methods{0};
    int internal_inaccessible_methods{0};

    int apparent_override_inaccessible_methods{0};
    int override_package_private_methods{0};

    int package_private_accessed_classes{0};
    int package_private_accessed_methods{0};
    int package_private_accessed_fields{0};
    int new_virtual_scope_roots{0};

    int renamed_methods{0};
    int updated_method_refs{0};
    int publicized_classes{0};
    int publicized_methods{0};
    int publicized_fields{0};
    int unsupported_unrenamable_methods{0};
    int unsupported_interface_implementations{0};
    int unsupported_multiple_package_private_overrides{0};
    int unsupported_non_public_interface_implementations{0};

    void report(PassManager& mgr);

    Stats& operator+=(const Stats& that);
  };

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {{DexLimitsObeyed, Preserves},
            {UltralightCodePatterns, Preserves},
            {NoInitClassInstructions, Preserves},
            {RenameClass, Preserves}};
  }

  void bind_config() override {
    bind("fail_if_illegal_internal_refs",
         false,
         m_fail_if_illegal_internal_refs,
         "Stops Redex with an \"Illegal input program\" error listing the "
         "accesses the pass finds in the app to app classes, fields or "
         "methods that Java rules forbid, such as a package-private member "
         "used from another package. When off, they are only traced and "
         "counted, and processing continues.");
    bind("fail_if_unsupported_refs", false, m_fail_if_unsupported_refs,
         "Stops Redex with a \"Redex limitation\" error when the pass meets "
         "a package-private override it cannot repair: a method with "
         "several distinct package-private override roots, or an apparent "
         "override whose methods are not renamable or may implement an "
         "interface method. When off, it reports these cases and "
         "continues, which may change dispatch behavior.");
  }

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;

  const Stats& get_stats() const { return m_stats; }

 private:
  bool m_fail_if_illegal_internal_refs;
  bool m_fail_if_unsupported_refs;
  Stats m_stats;
};
