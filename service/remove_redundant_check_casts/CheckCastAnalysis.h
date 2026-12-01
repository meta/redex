/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>
#include <vector>

#include "CheckCastConfig.h"
#include "ControlFlow.h"
#include "DeterministicContainers.h"
#include "LiveRange.h"
#include "TypeInference.h"

namespace api {
class AndroidSDK;
} // namespace api

namespace check_casts {

namespace impl {

struct CheckCastReplacementItem {
  cfg::Block* block;
  IRInstruction* insn;
  std::optional<IRInstruction*> replacement_insn;
  std::optional<const DexType*> replacement_type;

  CheckCastReplacementItem(cfg::Block* block,
                           IRInstruction* insn,
                           std::optional<IRInstruction*> replacement_insn,
                           std::optional<const DexType*> replacement_type)
      : block(block),
        insn(insn),
        replacement_insn(replacement_insn),
        replacement_type(replacement_type) {
    always_assert(!replacement_insn || !replacement_type);
  }
};

using CheckCastReplacements = std::vector<CheckCastReplacementItem>;

class CheckCastAnalysis {

 public:
  CheckCastAnalysis(const CheckCastConfig& config,
                    cfg::ControlFlowGraph& cfg,
                    bool is_static,
                    DexType* declaring_type,
                    DexTypeList* args,
                    DexType* rtype,
                    const ParamAnnotations* param_anno,
                    const api::AndroidSDK& api);
  static CheckCastAnalysis forMethod(const CheckCastConfig& config,
                                     DexMethod* method,
                                     const api::AndroidSDK& api);
  CheckCastReplacements collect_redundant_checks_replacement() const;

 private:
  const DexType* get_type_demand(IRInstruction* insn, size_t src_index) const;
  const DexType* weaken_to_demand(IRInstruction* insn,
                                  const DexType* type,
                                  bool weaken_to_not_interfacy) const;
  bool is_check_cast_redundant(IRInstruction* insn,
                               const DexType* check_type) const;
  type_inference::TypeInference* get_type_inference() const;
  bool can_catch_class_cast_exception(cfg::Block* block) const;
  const live_range::MoveAwareChains& get_chains() const;

  const DexType* m_class_cast_exception_type;
  cfg::ControlFlowGraph& m_cfg;
  bool m_is_static;
  const DexType* m_declaring_type;
  DexTypeList* m_args;
  const DexType* m_rtype;
  const ParamAnnotations* m_param_anno;
  using InstructionTypeDemands =
      UnorderedMap<IRInstruction*, UnorderedSet<const DexType*>>;
  std::unique_ptr<InstructionTypeDemands> m_insn_demands;
  std::vector<cfg::InstructionIterator> m_check_cast_its;
  mutable std::unique_ptr<type_inference::TypeInference> m_type_inference;
  mutable std::unique_ptr<live_range::MoveAwareChains> m_chains;
  const api::AndroidSDK& m_api;
};

} // namespace impl

} // namespace check_casts
