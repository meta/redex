/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexVersion.h"
#include "IRCode.h"
#include "Trace.h"

namespace copy_propagation_impl {

struct Config {
  bool eliminate_const_literals{false};
  bool eliminate_const_literals_with_same_type_demands{true};
  bool eliminate_const_strings{true};
  bool eliminate_const_classes{true};
  bool replace_with_representative{true};
  bool wide_registers{true};
  bool static_finals{true};
  bool canonicalize_locks{true};
  bool debug{false};

  // this is set by PassManager, not by JsonWrapper
  bool regalloc_has_run{false};
  // The input's dex version, which the `debug` type check needs; set by the
  // pass from RedexOptions::input_dex_version, not by JsonWrapper.
  int32_t input_dex_version{dex_version::kBaseline};
};

struct Stats {
  size_t moves_eliminated{0};
  size_t replaced_sources{0};
  size_t type_inferences{0};
  size_t lock_fixups{0};
  size_t non_singleton_lock_rdefs{0};

  Stats() = default;
  Stats(size_t elim, size_t replaced)
      : moves_eliminated(elim), replaced_sources(replaced) {}

  Stats& operator+=(const Stats&);
};

class CopyPropagation final {
 public:
  explicit CopyPropagation(const Config& config) : m_config(config) {}

  Stats run(const Scope& scope);

  Stats run(IRCode*, DexMethod* = nullptr);

  Stats run(IRCode*,
            bool is_static,
            DexType* declaring_type,
            DexType* rtype,
            DexTypeList* args,
            std::function<std::string()> method_describer);

 private:
  const Config& m_config;
};

} // namespace copy_propagation_impl
