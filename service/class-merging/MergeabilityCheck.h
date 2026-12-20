/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <map>
#include <vector>

#include "ConcurrentContainers.h"
#include "DexClass.h"
#include "MethodUtil.h"
#include "RelaxedInits.h"

class DexMethodHandle;
class RefChecker;
class TypeSystem;

namespace class_merging {

using TypeSet = std::set<const DexType*, dextypes_comparator>;

struct ModelSpec;

struct Mergeability {
  TypeSet non_mergeables;
  RelaxedInitsByType relaxed_inits;
  RelaxedInitExclusions relaxed_init_exclusions;
};

class MergeabilityChecker {
 public:
  MergeabilityChecker(const Scope& scope,
                      const ModelSpec& spec,
                      const RefChecker& ref_checker,
                      const TypeSet& generated);
  /**
   * Try to identify types referenced by operations that Class Merging does not
   * support. Such operations include reflections, instanceof checks on
   * no-type-tag shapes.
   * Ideally, part of the checks we perform below should be enforced at Java
   * source level. That is we should restrict such use cases on the generated
   * Java classes. As a result, we can make those generated classes easier to
   * optimize by Class Merging.
   */
  Mergeability get_mergeability();

 private:
  const Scope& m_scope;
  const ModelSpec& m_spec;
  const RefChecker& m_ref_checker;
  const TypeSet& m_generated;
  const UnorderedSet<DexType*>& m_const_class_safe_types;
  bool m_track_use_of_reflection;

  // Relaxed inits found in the scope, by instantiated type.
  struct RelaxedInitCalls {
    // nullptr stands for an invoked constructor that does not resolve.
    UnorderedSet<DexMethod*> super_ctors;
    UnorderedSet<const DexMethod*> callers;
    // A constructor call that initializes an object of this type also
    // initializes one of another type.
    bool shares_invoke{false};
  };
  ConcurrentMap<const DexType*, RelaxedInitCalls> m_relaxed_init_calls;

  // A merging target that cannot be deleted, or that a method handle pins
  // (`method_handle_pins`, gathered from the whole program), is not merged:
  // the handle must go on naming it.
  void exclude_unsupported_cls_property(
      const RelaxedInitsByType& relaxed_inits,
      const method::MethodHandlePins& method_handle_pins,
      TypeSet& non_mergeables);
  void classify_relaxed_inits(Mergeability& mergeability);
  void exclude_unsupported_bytecode(TypeSet& non_mergeables);
  void exclude_method_handle_refs(TypeSet& non_mergeables);
  void exclude_unsupported_static_value_method_handles(TypeSet& non_mergeables);
  // Merging makes the code that creates an instance of a merging target or
  // calls its static methods use the class that the target merges into, so
  // this code no longer initializes the target. A target whose static
  // initializer may have an effect outside its class, a side effect as
  // InitClassesWithSideEffects decides it, is therefore not merged. Relies on
  // L02 for the others: a static initializer with no effect outside its class
  // may run later or never.
  void exclude_static_initializers_with_side_effects(TypeSet& non_mergeables);
  void exclude_static_fields(TypeSet& non_mergeables);
  void exclude_unsafe_sdk_and_store_refs(TypeSet& non_mergeables);
  void exclude_unhandled_anno_refs(TypeSet& non_mergeables);
  void collect_referenced_mergeable_types(const DexEncodedValue* ev,
                                          TypeSet& non_mergeables,
                                          const DexType* anno_type,
                                          const char* context);

  TypeSet exclude_unsupported_bytecode_refs_for(DexMethod* method);
  // `holder` is the method whose code holds `method_handle`, or nullptr when
  // a static field value holds it.
  void exclude_unsupported_method_handle_refs(
      const DexMethodHandle* method_handle,
      const DexMethod* holder,
      TypeSet& non_mergeables);
};

/**
 * Runs a MergeabilityChecker on `spec`'s merging targets. The code it treats
 * as generated is that of the merging targets if `spec.is_generated_code`, of
 * `spec.gen_types` with their subclasses or implementors, and of the classes
 * annotated with one of `spec.gen_annos`.
 */
Mergeability get_mergeability(const Scope& scope,
                              const ModelSpec& spec,
                              const TypeSystem& type_system,
                              const RefChecker& ref_checker);

} // namespace class_merging
