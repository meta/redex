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

// Relies on L20: a returned narrow parameter or call result needs no conversion
// when its declared type fits the method's return type.
// Keeps L23: converts a returned value whose inferred type does not fit the
// method's narrow return type.
class IntTypePatcherPass : public Pass {
 public:
  IntTypePatcherPass() : Pass("IntTypePatcherPass") {}

  std::string get_config_doc() override {
    return "Normalizes return values when Redex cannot show that the "
           "returned `int` fits the declared type. For `boolean` it returns "
           "0 for zero and 1 otherwise; for `byte`, `char`, and `short` it "
           "inserts the corresponding narrowing conversion.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {{DexLimitsObeyed, Preserves},
            {UltralightCodePatterns, Preserves},
            {NoInitClassInstructions, Preserves},
            {RenameClass, Preserves}};
  }

  void run_pass(DexStoresVector& stores,
                ConfigFiles& conf,
                PassManager& mgr) override;
  void run(DexMethod* m);

  void convert_to_boolean(cfg::ControlFlowGraph& cfg,
                          cfg::Block* exit_block,
                          IRInstruction* insn);

  void convert_int_to(IROpcode opcode,
                      cfg::ControlFlowGraph& cfg,
                      cfg::Block* exit_block,
                      IRInstruction* insn);

  bool return_type_mismatch(const type_inference::IntTypeDomain& int_type,
                            const type_inference::IntTypeDomain& return_type);

 private:
  ConcurrentSet<DexMethod*> changed_methods;
  std::atomic<size_t> added_insns{0};
  std::atomic<size_t> mismatched_bool{0};
  std::atomic<size_t> mismatched_byte{0};
  std::atomic<size_t> mismatched_char{0};
  std::atomic<size_t> mismatched_short{0};
};
