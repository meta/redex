/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <cstddef>
#include <string_view>

#include "Pass.h"

class DexMethod;
class IRCode;

namespace rearrange_enum_clinit {

struct MethodStats {
  size_t values_without_code{0};
  size_t values_without_return{0};
  size_t unsupported_uses{0};
  size_t failed_preflight{0};
  size_t retained_field_stores{0};
  size_t aliases{0};
  size_t post_publication_uses{0};
};

enum class FailureReason {
  None,
  ClinitWithoutCode,
  NotOneBlock,
  CyclicInitializer,
  NoMovableElements,
  NoValuesStore,
  AmbiguousArray,
  ValuesNotNewArray,
  UnsupportedArraySizeOrType,
  NoArrayUses,
  ArrayEscapes,
  UnsupportedElementOrIndex,
  UnsupportedElementProducer,
  UninitializedElement,
  AmbiguousConstructor,
  UnsupportedConstructor,
  IncompleteArray,
  InitializationAfterPublication,
};

std::string_view describe(FailureReason reason);

enum class MethodResult {
  kUnknown,
  kNotOneBlock,
  kFailed,
  kChanged,
};

class RearrangeEnumClinitPass : public Pass {
 public:
  RearrangeEnumClinitPass() : Pass("RearrangeEnumClinitPass") {}

  std::string get_config_doc() override {
    return "Moves eligible writes to the array behind `values()` closer to "
           "where the enum constants are created. This lets registers be "
           "reused sooner during allocation. Only straight-line initializers "
           "with at least `threshold` instructions are considered.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    return redex_properties::simple::preserves_all();
  }

  void bind_config() override {
    bind("threshold", m_threshold, m_threshold,
         "Only enum static initializers with at least this many "
         "instructions are considered. The default of 10000000 skips "
         "almost all initializers; lower it to let Redex shorten register "
         "lifetimes in smaller ones.");
  }

  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;

 private:
  // "Exposed" for testing purposes.
  static MethodResult run(DexMethod* m,
                          IRCode* code,
                          MethodStats* method_stats = nullptr,
                          FailureReason* failure_reason = nullptr);

  size_t m_threshold{10000000};

  friend class RearrangeEnumClinitTest;
};

} // namespace rearrange_enum_clinit
