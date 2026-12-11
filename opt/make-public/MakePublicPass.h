/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

/**
 * Makes every class, field, static method, constructor and virtual method
 * public, and sets the visibility bits of @InnerClass access flags to public.
 * Other direct methods keep their access, since invoke-direct calls them.
 * Virtual methods also keep it when they are a final method with children in
 * the method override graph (it is then package-private, and the subclass
 * methods with its signature do not override it) or that method's ancestors in
 * the graph: making those public would create overrides.
 * Relies on L13: reflection sees the wider access.
 */
class MakePublicPass : public Pass {
 public:
  MakePublicPass() : Pass("MakePublicPass") {}

  std::string get_config_doc() override {
    return "Makes app classes, fields, constructors and static methods "
           "public, and also virtual methods, except a final method that has "
           "overrides and the methods it overrides; it also updates the "
           "access flags in `InnerClass` annotations. Private instance "
           "methods keep their access. Run `PackagePrivatePreprocessorPass` "
           "earlier so widening does not turn apparent package-private "
           "overrides into real ones, and keep a `MakePublicPass` after "
           "every pass that establishes `NeedsEverythingPublic`, such as "
           "`VerticalMergingPass`.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {DexLimitsObeyed, Preserves},
        {NeedsEverythingPublic, Destroys},
        {NoInitClassInstructions, Preserves},
        {NoResolvablePureRefs, Preserves},
        {NoUnreachableInstructions, Preserves},
        {RenameClass, Preserves},
    };
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
};
