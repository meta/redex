/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "EnumConfig.h"

#include "CallGraph.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "IRCode.h"
#include "LocalPointersAnalysis.h"
#include "MethodUtil.h"
#include "Show.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "Walkers.h"
#include <algorithm>

namespace ptrs = local_pointers;

namespace {

// Whether `instance-of type` may tell a value of some enum, or an array of
// them, apart from the Integer, or Integer array, that OptimizeEnumsPass boxes
// it to. Both are instances of `Object`, `Comparable` and `Serializable`, and
// neither of a class like `String`, but an enum may implement any interface.
// For an array type, the same holds of its element type.
bool may_tell_boxed_enum_apart(const DexType* type) {
  type = type::make_element_type_if_array(type);
  if (type::is_primitive(type)) {
    return false;
  }
  auto integer = type::is_instance_of_if_known(type::java_lang_Integer(), type);
  if (integer == std::optional<bool>(true) &&
      type::is_instance_of_if_known(type::java_lang_Enum(), type) ==
          std::optional<bool>(true)) {
    return false;
  }
  const auto* cls = type_class(type);
  return cls == nullptr || is_interface(cls) ||
         integer != std::optional<bool>(false) ||
         type::is_instance_of_if_known(type, type::java_lang_Enum()) !=
             std::optional<bool>(false);
}

// The uses of a value that can tell an enum constant apart from its boxed
// Integer.
const ptrs::TypeAndIdentityUses BOXED_ENUM_USES{may_tell_boxed_enum_apart};
} // namespace

namespace optimize_enums {
void ParamSummary::print(const DexMethodRef* method) const {
  if (!traceEnabled(ENUM, 9)) {
    return;
  }
  TRACE(ENUM, 9, "summary of %s", SHOW(method));
  TRACE_NO_LINE(ENUM, 9, "safe_params: ");
  for (auto param : UnorderedIterable(safe_params)) {
    TRACE_NO_LINE(ENUM, 9, "%d ", param);
  }
  if (returned_param) {
    TRACE(ENUM, 9, "returned: %d", *returned_param);
  } else {
    TRACE(ENUM, 9, "returned: none");
  }
}

const ParamSummary* find_static_callee_summary(const IRInstruction* insn,
                                               const SummaryMap& summaries) {
  return summaries.get(insn->get_method());
}

namespace {
/**
 * Return true if a method signature contains java.lang.Object type.
 */
bool params_contain_object_type(const DexMethod* method,
                                const DexType* object_type) {
  auto* args = method->get_proto()->get_args();
  for (const auto* arg : *args) {
    if (arg == object_type) {
      return true;
    }
  }
  return false;
}

/**
 * The summary of `method`'s `Object` parameters, from its escape summary.
 */
ParamSummary get_param_summary(const DexMethod* method,
                               ptrs::EscapeSummary escape_summary,
                               const DexType* object_type) {
  ParamSummary summary;
  auto* args = method->get_proto()->get_args();
  auto& escaping_params = escape_summary.escaping_parameters;
  // The parameters the method may return. A returned null hands the caller
  // no object it did not pass in; any other object does.
  auto& returned_elements = escape_summary.returned_parameters;
  returned_elements.erase(ptrs::NULL_RETURN);
  const bool returns_other_object =
      returned_elements.erase(ptrs::FRESH_RETURN) +
          returned_elements.erase(ptrs::ESCAPED_FRESH_RETURN) >
      0;
  if (returned_elements.size() == 1 && !returns_other_object) {
    auto returned = only(returned_elements);
    if (!escaping_params.contains(returned)) {
      const DexType* cmp = is_static(method) ? *(args->begin() + returned)
                           : returned == 0
                               ? method->get_class() // Implicit `this`
                               : *(args->begin() + returned - 1);
      if (method->get_proto()->get_rtype() == cmp) {
        // Set returned_param to the only one returned parameter index.
        summary.returned_param = returned;
      } else {
        escaping_params.insert(returned);
      }
    }
  } else {
    // The caller cannot tell which value it got, so a parameter returned
    // beside another parameter or beside some other object escapes.
    insert_unordered_iterable(escaping_params, returned_elements);
  }
  // Non-escaping java.lang.Object params are stored in safe_params.
  auto arg_it = args->begin();
  uint32_t index = 0;
  if (!is_static(method)) {
    index = 1;
  }
  for (; arg_it != args->end(); ++arg_it, ++index) {
    if ((escaping_params.count(index) == 0u) && (*arg_it == object_type)) {
      summary.safe_params.insert(index);
    }
  }
  return summary;
}
} // namespace

/**
 * Summarize how the methods in `scope` use their `Object` parameters. Escape
 * analysis follows each call into the methods it can reach, so a helper that
 * only passes its argument to another helper that tests it against null keeps
 * it as safe as that helper does. A cast, lock or comparison of the argument
 * with a value that is not provably null counts as an escape, as does a type
 * check that the enum and its boxed Integer may answer differently.
 */
void calculate_param_summaries(
    const Scope& scope,
    const method_override_graph::Graph& override_graph,
    SummaryMap* param_summary_map) {
  auto* object_type = type::java_lang_Object();
  auto is_summarized = [object_type, &override_graph](const DexMethod* method) {
    // The code of a method marked `no_optimizations` may not be what runs, so
    // its body says nothing about what it does.
    return method::is_optimizable(method) &&
           !method_override_graph::is_true_virtual(override_graph, method) &&
           params_contain_object_type(method, object_type);
  };
  // Only the summarized methods and what they may call need analyzing.
  call_graph::Graph call_graph(ptrs::EscapeCallGraphStrategy(
      override_graph, scope,
      ptrs::EscapeCallGraphStrategy::DEFAULT_BIG_OVERRIDE_THRESHOLD,
      is_summarized));
  ptrs::SummaryMap escape_summaries;
  // Only the escape summaries are needed, not the fixpoint iterators.
  ptrs::analyze_scope(
      scope, call_graph, &escape_summaries,
      /* excluded_classes */ nullptr, &BOXED_ENUM_USES,
      /* keep_fixpoint_iterator */
      [](const DexMethod*) { return false; },
      /* only_methods_in_call_graph */ true);
  auto add_param_summary = [&](const DexMethod* method,
                               const ptrs::EscapeSummary& escape_summary) {
    auto summary = get_param_summary(method, escape_summary, object_type);
    if (!summary.returned_param && summary.safe_params.empty()) {
      return;
    }
    summary.print(method);
    param_summary_map->emplace(method, std::move(summary));
  };
  walk::parallel::code(scope, is_summarized, [&](DexMethod* method, IRCode&) {
    add_param_summary(method, escape_summaries.at(method));
  });
  // `analyze_scope` also summarizes some external methods by their contracts,
  // like Kotlin's null assertions.
  for (auto&& [ref, escape_summary] : UnorderedIterable(escape_summaries)) {
    const auto* method = ref->as_def();
    if (method != nullptr && method->is_external() &&
        params_contain_object_type(method, object_type)) {
      add_param_summary(method, escape_summary);
    }
  }
}
} // namespace optimize_enums
