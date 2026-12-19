/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Model.h"

namespace class_merging {

void load_roots_subtypes_as_merging_targets(const TypeSystem& type_system,
                                            ModelSpec* spec);

ModelStats merge_model(const TypeSystem&,
                       const virtual_scope::VirtualScopes& vscopes,
                       Scope& scope,
                       ConfigFiles& conf,
                       PassManager& mgr,
                       DexStoresVector& stores,
                       ModelSpec& spec,
                       const bool is_intra_dex);

/**
 * Builds the model of `spec` without merging, and leaves `scope` as it was. A
 * merging target whose constructors relaxed init inlining deleted has no
 * constructor among the direct methods of its merger (see
 * RelaxedInitForwarding).
 */
Model construct_model(const TypeSystem& type_system,
                      const virtual_scope::VirtualScopes& vscopes,
                      Scope& scope,
                      ConfigFiles& conf,
                      PassManager& mgr,
                      DexStoresVector& stores,
                      ModelSpec& spec);
} // namespace class_merging
