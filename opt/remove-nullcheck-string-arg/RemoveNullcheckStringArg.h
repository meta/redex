/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "KotlinNullCheckMethods.h"
#include "Pass.h"

namespace cfg {
class ControlFlowGraph;
} // namespace cfg

/**
 * Kotlin has null safety checks which adds runtime assertions. These assertions
 * takes the object and the identifier name which is holding the object
 * (parameter or field) as parameters.
 *
 * This pass rewrites calls to these assertions, both the Kotlin 1.3 builtins
 * (checkParameterIsNotNull, checkExpressionValueIsNotNull) and the 1.4 ones
 * (checkNotNullParameter, checkNotNullExpressionValue), into calls of wrapper
 * methods it adds to the builtins' class, kotlin.jvm.internal.Intrinsics, so
 * that the rewritten calls no longer pass a name string; the instruction that
 * loads the string stays. On a null value, the wrapper calls the builtin with
 * a generated name:
 * - A parameter check is rewritten only when exactly one parameter load
 *   reaches the checked value. It calls $WrCheckParameter_V1_3 (or _V1_4)
 *   with the parameter's index; the wrapper passes
 *   "param at index = <index>" to the builtin. A check that is the only use of
 *   its parameter is removed. Relies on L34: a null argument no longer throws
 *   there. The pass treats `this`, which is never null, as a parameter too,
 *   but leaves its check unchanged if `this` has another use.
 * - An expression check calls one wrapper per kind of source of the checked
 *   value (`NullErrSrc`), $WrCheckExpression_V1_3_<SRC> (or _V1_4_<SRC>),
 *   which passes "<SRC>" to the builtin, e.g. "INVOKE_RETURN". A value with
 *   several definitions uses the UNKNOWN wrapper.
 * A call whose wrapper already existed before the pass stays.
 * Relies on L19: on its failure path, a wrapper loads a new literal:
 * "param at index = " or the "<SRC>" name.
 *
 * For example, a check of parameter index 1 changes as follows; each method
 * descriptor string is wrapped after its `:` to fit, but has no line break:
 *
 * (invoke-static (v0 v1)
 *  "Lkotlin/jvm/internal/Intrinsics;.checkParameterIsNotNull:
 *   (Ljava/lang/Object;Ljava/lang/String;)V")
 * to:
 * (const v2 1)
 * (invoke-static (v0 v2)
 *  "Lkotlin/jvm/internal/Intrinsics;.$WrCheckParameter_V1_3:
 *   (Ljava/lang/Object;I)V")
 *
 * Relies on L14: a failing check calls the builtin one frame deeper, from its
 * wrapper, which may also build the message.
 */
class RemoveNullcheckStringArg : public Pass {
 public:
  // Records the wrapper method for assertions if the
  // wrapper method takes the index of the parameter as an argument. In this
  // case, we will construct a string from the index with additional information
  // as part of the wrapper method and print that as part of the trace.
  using TransferMapForParam = UnorderedMap<DexMethodRef*, DexMethod*>;

  // Records the wrapper method for assertions with a simple message to indicate
  // where the error comes from. In this case, we will construct a string based
  // on error src as part of the wrapper method and print that as part of the
  // trace.
  using TransferMapForExpr =
      UnorderedMap<DexMethodRef*,
                   UnorderedMap<const kotlin_nullcheck_wrapper::NullErrSrc,
                                DexMethod*,
                                std::hash<int>>>;
  using NewMethodSet = UnorderedSet<DexMethod*>;
  struct Stats {
    // The number of null-check which are optmized by this pass.
    size_t null_check_insns_changed{0};
    // The number of null-check which are not optmized by this pass.
    size_t null_check_insns_unchanged{0};
    // The number of null-check which are opitmized, but the object src is not
    // analyzed.
    size_t null_check_src_unknown{0};
    Stats& operator+=(const Stats& that) {
      null_check_insns_changed += that.null_check_insns_changed;
      null_check_insns_unchanged += that.null_check_insns_unchanged;
      null_check_src_unknown += that.null_check_src_unknown;
      return *this;
    }
    /// Updates metrics tracked by \p mgr corresponding to these statistics.
    /// Simultaneously prints the statistics via TRACE.
    void report(PassManager& mgr) const;
  };

  RemoveNullcheckStringArg() : Pass("RemoveNullcheckStringArgPass") {}

  std::string get_config_doc() override {
    return "Cuts the size of Kotlin null checks by moving their messages "
           "into shared `Intrinsics` helpers: failures report a parameter "
           "index or a generic description instead of the original text. It "
           "can also remove a parameter check when the check is the "
           "parameter's only use.";
  }

  redex_properties::PropertyInteractions get_property_interactions()
      const override {
    using namespace redex_properties::interactions;
    using namespace redex_properties::names;
    return {
        {NoResolvablePureRefs, Preserves},
        {UltralightCodePatterns, Preserves},
    };
  }

  bool setup(TransferMapForParam& transfer_map_param,
             TransferMapForExpr& transfer_map_expr,
             NewMethodSet& new_methods);
  void run_pass(DexStoresVector&, ConfigFiles&, PassManager&) override;
  RemoveNullcheckStringArg::Stats change_in_cfg(
      cfg::ControlFlowGraph& cfg,
      const TransferMapForParam& transfer_map_param,
      const TransferMapForExpr& transfer_map_expr,
      bool is_static);

 private:
  /* If the \p wrapper_signature is already present or if the function being
   * wrapped does not exist or if creation of new method fails, return nullptr.
   * Otherwise create a method in the same class as in \p
   * builtin_signature with a new name \p wrapper_name. In this method, \p
   * builtin methoded is called with the given throw exception message \p msg.*/
  DexMethod* get_wrapper_method_with_msg(const char* signature,
                                         const char* name,
                                         const std::string& msg,
                                         DexMethodRef* builtin);
  /* If the \p wrapper_signature, that also takes int index, is already present
   * or if the function being wrapped does not exist or if creation of new
   * method fails, return nullptr. Otherwise create a method in the same class
   * as in \p builtin_signature with a new name \p wrapper_name. */
  DexMethod* get_wrapper_method_with_int_index(const char* wrapper_signature,
                                               const char* wrapper_name,
                                               DexMethodRef* builtin);
};
