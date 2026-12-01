/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "Pass.h"

#include "Model.h"

namespace class_merging {

class ModelMerger;

class ClassMergingPass : public Pass {
 public:
  ClassMergingPass() : Pass("ClassMergingPass") {}

  std::string get_config_doc() override {
    return "Merges families of similar classes selected by `models` into "
           "fewer generated classes, sharing field storage and method bodies "
           "where possible; each model picks the subclasses of its root "
           "classes, qualifying implementors of its root interfaces, or "
           "annotated leaf classes directly below a class root. Meant for "
           "large families of similar generated code; with no models the "
           "pass does nothing.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
    };
  }

  explicit ClassMergingPass(const char* name) : Pass(name) {}

  void bind_config() override;

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  std::string m_merged_type_mapping_file;
  std::vector<ModelSpec> m_model_specs;
  std::optional<size_t> m_max_num_dispatch_target = std::nullopt;
};

} // namespace class_merging
