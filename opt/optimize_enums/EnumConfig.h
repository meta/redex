/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <optional>

#include "ConcurrentContainers.h"
#include "EnumClinitAnalysis.h"
#include "MethodOverrideGraph.h"

class XStoreRefs;

namespace api {
class AndroidSDK;
} // namespace api

namespace optimize_enums {
/**
 * A summary of how the parameters are used in a method.
 */
struct ParamSummary {
  // Indices of Object parameters that do not escape, except as returned_param.
  UnorderedSet<uint16_t> safe_params;
  // Index of the only parameter the return value may be; it may also be null.
  std::optional<uint16_t> returned_param;

  ParamSummary() : returned_param(std::nullopt) {}

  ParamSummary(UnorderedSet<uint16_t>&& safe_params,
               std::optional<uint16_t> returned_param)
      : safe_params(std::move(safe_params)), returned_param(returned_param) {}

  void print(const DexMethodRef* method) const;
};

using SummaryMap = InsertOnlyConcurrentMap<const DexMethodRef*, ParamSummary>;

struct Config {
  /**
   * We create helper classes `EnumUtils` in primary dex with all the boxed
   * integer fields for representing enum values. The maximum number of the
   * fields is equal to largest number of values of candidate enum classes. To
   * limit the size of the classes, exclude the enum classes that contain more
   * than max_enum_size values before the transformation.
   */
  uint32_t max_enum_size;
  /**
   * When positive, put each block of this many boxed values into its own
   * holder class, which the runtime initializes, and so boxes, only when code
   * first reads one of its fields. Otherwise `EnumUtils` holds every value.
   */
  uint32_t enum_utils_split_size{0};
  bool skip_sanity_check{false};
  bool support_kt_19_enum_entries{false};
  /**
   * Whether an enum that implements interfaces may be boxed. The usage
   * analysis keeps an enum that code uses as one of its interfaces.
   */
  bool box_enums_with_interfaces{false};
  /**
   * Whether an enum whose primitive or String instance field gets a value that
   * the analysis of `<clinit>` cannot tell, like a computed one, may be boxed.
   * The values of such a field are kept in an array.
   */
  bool box_enums_with_computed_fields{false};
  /**
   * Whether an enum with instance fields of types other than primitives and
   * `String` may be boxed. The values of such a field are kept in an array.
   */
  bool box_enums_with_object_fields{false};
  /**
   * Whether an enum with more than one constructor that calls `Enum.<init>`
   * may be boxed.
   */
  bool box_enums_with_several_ctors{false};
  /**
   * Whether an enum with constructors that delegate to another constructor of
   * their class without side effects, like the one Kotlin generates for
   * default arguments, may be boxed. An enum with several constructors that
   * call `Enum.<init>` also needs `box_enums_with_several_ctors`.
   */
  bool box_enums_with_delegating_ctors{false};
  /**
   * Whether an enum whose values array was deleted, as RemoveUnusedFieldsPass
   * does once nothing reads it, may be boxed. A Kotlin enum with `$ENTRIES`
   * still needs one.
   */
  bool box_enums_without_values_array{false};
  /**
   * The API of the minimum SDK, which decides whether a class may reference an
   * external type it does not reference yet (see RefChecker), or null when its
   * file is missing, which makes every external type unavailable.
   */
  const api::AndroidSDK* min_sdk_api{nullptr};
  /**
   * The stores, which decide whether a class may reference a type of another
   * store (see XStoreRefs), or null to allow references between any of them.
   */
  const XStoreRefs* xstores{nullptr};
  /**
   * Will try to optimize the enums in the allowlist without considering
   * reference equality of the enum objects.
   */
  UnorderedSet<const DexType*> breaking_reference_equality_allowlist;
  SummaryMap param_summary_map;
  /**
   * The override graph of the scope, which the analysis of `<clinit>` needs
   * to know which methods a virtual call may run.
   */
  const method_override_graph::Graph* override_graph{nullptr};
  /**
   * Whether the transformation may create `init-class` instructions (the
   * global `create_init_class_insns` option). A rewritten read of a boxed
   * constant, or call of `values()`, no longer initializes its enum; with this
   * set, it keeps that initialization with an `init-class` when the enum's
   * initializer may have effects outside its class
   * (InitClassesWithSideEffects).
   */
  bool create_init_class_insns{true};
  ConcurrentSet<const DexType*> candidate_enums;
  /**
   * What `check_transformable` found in the `<clinit>` of each enum it
   * admitted, recorded before the usage analysis and before the transformation
   * changes any code.
   */
  InsertOnlyConcurrentMap<const DexType*, EnumAttributes> enum_attributes;

  explicit Config(uint32_t max_size) : max_enum_size(max_size) {}
};

/**
 * The summary of the method that the static call `insn` invokes, if it has
 * one. Only methods with `Object` parameters that are not true virtuals have
 * summaries, and they describe only those parameters.
 */
const ParamSummary* find_static_callee_summary(const IRInstruction* insn,
                                               const SummaryMap& summaries);

/**
 * Summarize the `Object` parameters of the methods in `scope` that are not
 * true virtuals and not marked `no_optimizations`, following calls into the
 * methods they can reach.
 */
void calculate_param_summaries(
    const Scope& scope,
    const method_override_graph::Graph& override_graph,
    SummaryMap* param_summary_map);
} // namespace optimize_enums
