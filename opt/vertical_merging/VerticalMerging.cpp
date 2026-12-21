/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "VerticalMerging.h"

#include "AtomicStatCounter.h"
#include "ClassHierarchy.h"
#include "ConcurrentContainers.h"
#include "ConfigFiles.h"
#include "ControlFlow.h"
#include "Debug.h"
#include "DexAnnotation.h"
#include "DexCallSite.h"
#include "DexClass.h"
#include "DexMethodHandle.h"
#include "DexUtil.h"
#include "EditableCfgAdapter.h"
#include "IROpcode.h"
#include "Lazy.h"
#include "LiveRange.h"
#include "MethodUtil.h"
#include "PassManager.h"
#include "Purity.h"
#include "RClass.h"
#include "Resolver.h"
#include "Show.h"
#include "StableClassKey.h"
#include "Trace.h"
#include "TypeReference.h"
#include "TypeStringRewriter.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace {
using ClassMap = UnorderedMap<DexClass*, DexClass*>;
using MethodRefMap = UnorderedMap<DexMethodRef*, DexMethodRef*>;

bool is_internal_def(DexMethodRef* method) {
  if ((method == nullptr) || !method->is_def()) {
    return false;
  }
  auto* cls = type_class(method->get_class());
  if ((cls == nullptr) || cls->is_external()) {
    return false;
  }
  for (auto* m : cls->get_vmethods()) {
    if (m == method) {
      return true;
    }
  }
  for (auto* m : cls->get_dmethods()) {
    if (m == method) {
      return true;
    }
  }
  // Investigate the case if we hit it.
  not_reached_log(
      "%s is removed from its container class but its definition is not "
      "deleted.",
      SHOW(method));
}

/**
 * If DontMergeState is kStrict, then don't merge no matter this
 * type is merger or mergeable.
 * If DontMergeState is kConditional, then don't merge if this
 * type is mergeable.
 */
enum DontMergeState { kConditional, kStrict };
// `record_dont_merge_state` relies on these being the only two states: every
// raise is to `kStrict`, so concurrent raises cannot store a lower state.
static_assert(kConditional == 0 && kStrict == 1);

using DontMergeStatus = AtomicMap<const DexType*, DontMergeState>;

/**
 * Thread-safe. The state of a type only ever rises to kStrict, so the store
 * cannot lose a concurrent kStrict.
 */
void record_dont_merge_state(const DexType* type,
                             DontMergeState state,
                             DontMergeStatus* dont_merge_status) {
  const auto* element_type = type::get_element_type_if_array(type);
  if (element_type == nullptr) {
    // No class can be defined for a type that does not exist.
    return;
  }
  auto [current, emplaced] = dont_merge_status->emplace(element_type, state);
  if (!emplaced && *current < state) {
    current->store(state);
  }
}

/**
 * A class literal is a class's identity, which code can compare, key a map on
 * or lock, so the class it names, even an abstract one, must not be merged
 * away. It may still be the merger, which keeps its name. The literal is the
 * same value whether it is a `const-class` in code, the constant value of a
 * static field (which `FinalInlinePassV2` makes from a `const-class` in
 * `<clinit>`), or an annotation element. The pass does not rewrite types in
 * static values or annotations, so this rule also keeps those values correct.
 */
void record_class_literal(const DexType* type,
                          DontMergeStatus* dont_merge_status) {
  record_dont_merge_state(type, kConditional, dont_merge_status);
}

/**
 * Records the class literals in an encoded value, including those nested in
 * arrays and annotations. The only other types it gathers are the types of
 * nested annotations, which are interfaces and never merged.
 */
void record_class_literals(const DexEncodedValue& value,
                           DontMergeStatus* dont_merge_status) {
  std::vector<const DexType*> types;
  value.gather_types(types);
  for (const auto* type : types) {
    record_class_literal(type, dont_merge_status);
  }
}

struct TypeLikeStringStats {
  size_t annotation_refs{0};
  size_t code_refs{0};
  size_t static_field_refs{0};
};

size_t record_type_like_strings(const std::vector<const DexString*>& strings,
                                bool record_type_like_string_refs,
                                DontMergeStatus* dont_merge_status) {
  size_t refs{0};
  for (const auto* string : strings) {
    auto* type = java_names::get_element_type_from_external_name(string->str());
    if (type == nullptr) {
      continue;
    }
    refs++;
    if (record_type_like_string_refs) {
      record_dont_merge_state(type, kStrict, dont_merge_status);
      TRACE(VMERGE, 9, "dont_merge %s for type-like string reference: %s",
            SHOW(type), string->c_str());
    }
  }
  return refs;
}

/**
 * Check child class and parent class's DontMergeState and decide which class
 * should be merged into which class, or not merge at all.
 */
void check_dont_merge_list(const DontMergeStatus& dont_merge_status,
                           DexClass* child_cls,
                           DexClass* parent_cls,
                           ClassMap* mergeable_to_merger) {
  const auto& find_parent = dont_merge_status.find(parent_cls->get_type());
  const auto& find_child = dont_merge_status.find(child_cls->get_type());
  const auto& find_end = dont_merge_status.end();
  if (find_parent == find_end &&
      (find_child == find_end || find_child->second != kStrict)) {
    // Parent class is not referenced, and child class is not having kStrict
    // don't merge status, so we can merge parent class into child class.
    if (is_abstract(parent_cls) && !is_abstract(child_cls)) {
      for (auto* m : parent_cls->get_vmethods()) {
        if (is_abstract(m)) {
          auto* possible_child_method_ref = DexMethod::get_method(
              child_cls->get_type(), m->get_name(), m->get_proto());
          if ((possible_child_method_ref == nullptr) ||
              !is_internal_def(possible_child_method_ref)) {
            // We have parent class having abstract method without implementor,
            // it's a weird situation which we should avoid further merging.
            return;
          }
        }
      }
    }
    (*mergeable_to_merger)[parent_cls] = child_cls;
  } else if (find_child == find_end) {
    // Parent class is in don't remove set but child class is not. Check if we
    // can merge child class into parent class instead (which requires parent
    // class is not having kStrict don't merge status, and child class is
    // removable).
    if (find_parent->second != kStrict && can_delete(child_cls) &&
        can_rename(child_cls)) {
      if (is_abstract(child_cls)) {
        for (auto* method : child_cls->get_vmethods()) {
          if (method->get_code() != nullptr) {
            return;
          }
        }
        for (auto* method : child_cls->get_dmethods()) {
          if (method->get_code() != nullptr) {
            return;
          }
        }
      }
      (*mergeable_to_merger)[child_cls] = parent_cls;
    }
  }
}

/**
 * Gather IRinstructions in method that invoke-super methods in parent_mergeable
 * class.
 */
void get_call_to_super(
    DexMethod* method,
    DexClass* parent_mergeable,
    UnorderedMap<DexMethodRef*, std::vector<IRInstruction*>>* callee_to_insns) {
  if (method->get_code() == nullptr) {
    return;
  }
  auto& cfg = method->get_code()->cfg();
  for (auto& mie : cfg::InstructionIterable(cfg)) {
    auto* insn = mie.insn;
    if (!insn->has_method()) {
      continue;
    }
    auto* insn_method = insn->get_method();
    if (insn_method->get_class() == parent_mergeable->get_type() &&
        opcode::is_invoke_super(insn->opcode())) {
      (*callee_to_insns)[insn_method].push_back(insn);
      TRACE(VMERGE, 5, "Replacing super call %s", SHOW(insn));
    }
  }
}

using SuperCall = std::pair<DexMethodRef*, std::vector<IRInstruction*>>;
using InitCall = std::pair<DexMethod*, UnorderedSet<DexMethod*>>;

/**
 * Relocate callee methods in IRInstruction from mergeable class to merger
 * class. Modify IRInstruction accordingly.
 */
void handle_invoke_super(
    const UnorderedMap<DexMethodRef*, std::vector<IRInstruction*>>&
        callee_to_insns,
    DexClass* merger,
    DexClass* parent_mergeable) {
  auto super_calls = unordered_to_ordered(
      callee_to_insns, [](const SuperCall& call1, SuperCall& call2) {
        return compare_dexmethods(call1.first, call2.first);
      });
  for (const auto& callee_to_insn : super_calls) {
    auto* callee_ref = callee_to_insn.first;
    if (is_internal_def(callee_ref)) {
      //  invoke-super Parent.v => invoke-virtual Child.relocated_parent_v
      auto* callee = callee_ref->as_def();
      parent_mergeable->remove_method(callee);
      DexMethodSpec spec;
      spec.cls = merger->get_type();
      callee->change(spec, true /* rename_on_collision */);
      merger->add_method(callee);
      for (auto* insn : callee_to_insn.second) {
        redex_assert(insn->opcode() == OPCODE_INVOKE_SUPER);
        insn->set_opcode(OPCODE_INVOKE_VIRTUAL);
        insn->set_method(callee);
      }
    } else {
      // The only pure ref we need handle.
      // invoke-super Parent.v => invoke-super GrandParent.v
      auto* new_ref =
          DexMethod::make_method(parent_mergeable->get_super_class(),
                                 callee_ref->get_name(),
                                 callee_ref->get_proto());
      for (auto* insn : callee_to_insn.second) {
        insn->set_method(new_ref);
      }
    }
  }
}

/**
 * Relocate ctor methods called in IRCode from mergeable class to merger
 * class. Add dummy parameter to avoid method collision, Add 'const 0's before
 * call to ctors and modify IRinstruction accordingly.
 */
void handle_invoke_init(
    const UnorderedMap<DexMethod*, UnorderedSet<DexMethod*>>& init_callers,
    DexClass* merger,
    DexClass* mergeable) {
  auto initcalls = unordered_to_ordered(
      init_callers, [](const InitCall& call1, const InitCall& call2) {
        return compare_dexmethods(call1.first, call2.first);
      });
  for (const auto& callee_to_insn : initcalls) {
    DexMethod* callee = callee_to_insn.first;
    size_t num_orig_args = callee->get_proto()->get_args()->size();
    DexProto* new_proto = merger->get_type()->get_non_overlapping_proto(
        callee->get_name(), callee->get_proto());
    size_t num_add_args = new_proto->get_args()->size() - num_orig_args;
    size_t num_orig_src = num_orig_args + 1;
    callee->add_load_params(num_add_args);
    auto callers =
        unordered_to_ordered(callee_to_insn.second, compare_dexmethods);
    for (auto* caller : callers) {
      auto& cfg = caller->get_code()->cfg();
      auto ii = cfg::InstructionIterable(cfg);
      for (auto it = ii.begin(); it != ii.end(); ++it) {
        auto* insn = it->insn;
        if (insn->opcode() != OPCODE_INVOKE_DIRECT) {
          continue;
        }
        DexMethodRef* insn_method = insn->get_method();
        DexMethod* insn_method_def = insn_method->as_def();
        if (insn_method_def == callee) {
          size_t current_add = 0;
          insn->set_srcs_size(num_add_args + num_orig_src);
          while (current_add < num_add_args) {
            auto temp = cfg.allocate_temp();
            IRInstruction* new_insn = new IRInstruction(OPCODE_CONST);
            new_insn->set_literal(0);
            new_insn->set_dest(temp);
            cfg.insert_before(it, new_insn);
            insn->set_src(num_orig_src + current_add, temp);
            ++current_add;
          }
          insn->set_method(callee);
        }
      }
    }
    mergeable->remove_method(callee);
    DexMethodSpec spec;
    spec.cls = merger->get_type();
    spec.proto = new_proto;
    callee->change(spec, false /* rename_on_collision */);
    merger->add_method(callee);
  }
}

/**
 * Collect pairs of parent child classes that are mergeable with the following
 * constraints:
 *   1. The parent and child must have the same XStoreRefs store index.
 *   2. Parent class has only one child class.
 *   3. Both classes are not external classes and not interface.
 *   4. Mergeable class is deletable.
 *   5. Both classes are not in kStrict don't merge state, and mergeable is not
 *      in any don't merge state.
 *   6. Classes are not throwable.
 */
ClassMap collect_can_merge(const Scope& scope,
                           const ClassHierarchy& ch,
                           const XStoreRefs& xstores,
                           const DontMergeStatus& dont_merge_status,
                           size_t* num_single_extend_pairs) {
  ClassMap mergeable_to_merger;
  auto throwables = get_all_children(ch, type::java_lang_Throwable());
  *num_single_extend_pairs = 0;
  for (DexClass* cls : scope) {
    if ((cls != nullptr) && !cls->is_external() && !is_interface(cls) &&
        can_delete(cls) && can_rename(cls)) {
      DexType* cls_type = cls->get_type();
      const auto& children_types = get_children(ch, cls_type);
      if (children_types.size() != 1) {
        continue;
      }
      const DexType* child_type = *children_types.begin();
      if ((throwables.count(cls_type) != 0u) ||
          (throwables.count(child_type) != 0u)) {
        continue;
      }
      if (!get_children(ch, child_type).empty()) {
        // TODO(suree404): we are skipping pairs that child class still have
        // their subclasses, but we might still be able to optimize this case.
        continue;
      }
      if (xstores.get_store_idx(child_type) !=
          xstores.get_store_idx(cls_type)) {
        // Require the same store index so that both classes have the same
        // permissions for outgoing references, and a legal reference to
        // either class remains legal when retargeted.
        continue;
      }
      DexClass* child_cls = type_class_internal(child_type);
      if (child_cls != nullptr) {
        (*num_single_extend_pairs)++;
        check_dont_merge_list(dont_merge_status, child_cls, cls,
                              &mergeable_to_merger);
      }
    }
  }
  return mergeable_to_merger;
}

/**
 * Vertical merging does not rewrite method handles, so the classes that a
 * method handle `method_handle`, held by code of `holder` (nullptr outside
 * code), names or can resolve to are not merged: the class of its member and
 * the class of each definition it can resolve to. ART versions disagree on
 * what an invoke-direct handle of a method that is not private runs, which
 * depends on the class of the code that holds it and, from Android 10, on the
 * superclass of the named class (see `resolve_method_handle`), so neither of
 * these classes is merged either. Nor is a type that merging must not replace
 * in the prototype of the handle's method (see
 * `gather_types_pinned_by_method_handle`) the mergeable.
 */
void record_method_handle_value(const DexMethodHandle* method_handle,
                                const DexMethod* holder,
                                DontMergeStatus* dont_merge_status) {
  std::vector<const DexType*> pinned_types;
  type_reference::gather_types_pinned_by_method_handle(method_handle,
                                                       pinned_types);
  for (const auto* type : pinned_types) {
    record_dont_merge_state(type, kConditional, dont_merge_status);
  }
  if (!DexMethodHandle::isInvokeType(method_handle->type())) {
    record_dont_merge_state(method_handle->fieldref()->get_class(), kStrict,
                            dont_merge_status);
    if (const auto* field = resolve_field_handle(method_handle)) {
      record_dont_merge_state(field->get_class(), kStrict, dont_merge_status);
    }
    return;
  }
  const auto* method_ref = method_handle->methodref();
  record_dont_merge_state(method_ref->get_class(), kStrict, dont_merge_status);
  for (const auto* callee :
       resolve_method_handle_callees(method_handle, holder)) {
    record_dont_merge_state(callee->get_class(), kStrict, dont_merge_status);
  }
  if (method_handle_opcode(method_handle) != OPCODE_INVOKE_SUPER) {
    return;
  }
  if (holder != nullptr) {
    record_dont_merge_state(holder->get_class(), kStrict, dont_merge_status);
  }
  const auto* named_cls = type_class(method_ref->get_class());
  if (named_cls != nullptr && named_cls->get_super_class() != nullptr) {
    record_dont_merge_state(named_cls->get_super_class(), kStrict,
                            dont_merge_status);
  }
}

// Like a type that the values of static fields and annotations name, a method
// handle among them keeps the classes it names from being merged.
void record_method_handle_values(const Gatherable& value,
                                 DontMergeStatus* dont_merge_status) {
  std::vector<DexMethodHandle*> method_handles;
  value.gather_methodhandles(method_handles);
  for (const auto* method_handle : method_handles) {
    record_method_handle_value(method_handle, /* holder */ nullptr,
                               dont_merge_status);
  }
}

size_t record_annotation(const Scope& scope,
                         bool record_type_like_string_refs,
                         DontMergeStatus* dont_merge_status) {
  AtomicStatCounter<size_t> type_like_string_refs{0};
  walk::parallel::annotations(scope, [&](DexAnnotation* anno) {
    for (const auto& elem : anno->anno_elems()) {
      record_class_literals(*elem.encoded_value, dont_merge_status);
    }
    record_method_handle_values(*anno, dont_merge_status);
    if (anno->type() == type::dalvik_annotation_Signature() ||
        anno->type()->str() == "Lkotlin/Metadata;") {
      return;
    }
    std::vector<const DexString*> strings_in_anno;
    anno->gather_strings(strings_in_anno);
    type_like_string_refs += record_type_like_strings(
        strings_in_anno, record_type_like_string_refs, dont_merge_status);
  });
  return type_like_string_refs.load();
}

/**
 * d8 compiles `new T[n][m]` to `Array.newInstance(T.class, new int[] {n, m})`.
 * When code passes a class literal only as the element type to
 * `Array.newInstance`, the literal just picks the type of the arrays to
 * allocate, as `new-array` does, and its identity is never observed. The same
 * holds for a literal that nothing uses.
 */
bool is_array_component_type(IRInstruction* const_class,
                             const live_range::DefUseChains& def_use_chains) {
  auto it = def_use_chains.find(const_class);
  if (it == def_use_chains.end()) {
    return true;
  }
  return unordered_all_of(it->second, [](const live_range::Use& use) {
    if (opcode::is_a_move(use.insn->opcode())) {
      return true;
    }
    if (use.src_index != 0 || !use.insn->has_method()) {
      return false;
    }
    const auto* callee = use.insn->get_method();
    return callee == method::java_lang_reflect_Array_newInstance() ||
           callee == method::java_lang_reflect_Array_newInstance_dimensions();
  });
}

/**
 * 1. Analyze type usages.
 * 2. To simplify the method/field references updating, exclude the pure refs.
 * When ResolveRefsPass runs before the pass, the step should not drop many
 * mergeables.
 */
size_t record_code_reference(const Scope& scope,
                             bool record_type_like_string_refs,
                             DontMergeStatus* dont_merge_status) {
  AtomicStatCounter<size_t> type_like_string_refs{0};
  walk::parallel::code(scope, [&](DexMethod* method, IRCode& code) {
    auto& cfg = code.cfg();
    // Counted per method and added once, as the other walks add once per
    // field or annotation: an add per instruction to the shared counter makes
    // every thread wait for its cache line.
    size_t method_type_like_string_refs{0};
    // Built only for methods with a class literal, which most methods lack.
    Lazy<live_range::DefUseChains> def_use_chains([&cfg] {
      return live_range::MoveAwareChains(
                 cfg, /* ignore_unreachable */ false,
                 [](const IRInstruction* insn) {
                   return opcode::is_const_class(insn->opcode());
                 })
          .get_def_use_chains();
    });
    for (const auto& mie : cfg::InstructionIterable(cfg)) {
      auto* insn = mie.insn;
      if (insn->has_type()) {
        const auto* type = type::get_element_type_if_array(insn->get_type());
        if (type == nullptr) {
          continue;
        }
        if (opcode::is_instance_of(insn->opcode())) {
          // We don't want to merge class if either merger or
          // mergeable was ever accessed in instance_of to prevent
          // semantic error.
          record_dont_merge_state(type, kStrict, dont_merge_status);
          continue;
        } else if (opcode::is_const_class(insn->opcode()) &&
                   !is_array_component_type(insn, *def_use_chains)) {
          record_class_literal(type, dont_merge_status);
          TRACE(VMERGE, 9, "dont_merge %s as mergeable for class literal: %s",
                SHOW(type), SHOW(insn));
        } else {
          DexClass* cls = type_class(type);
          if ((cls != nullptr) && !is_abstract(cls)) {
            // Keep the referenced type from being the mergeable.
            record_dont_merge_state(type, kConditional, dont_merge_status);
            TRACE(VMERGE, 9, "dont_merge %s as mergeable for type usage: %s",
                  SHOW(type), SHOW(insn));
          }
        }
      } else if (insn->has_callsite()) {
        // A Class among the bootstrap arguments of a call site is loaded like
        // a const-class when the call site is linked.
        for (const auto& arg : insn->get_callsite()->args()) {
          if (const auto* type_arg =
                  dynamic_cast<const DexEncodedValueType*>(arg.get())) {
            record_class_literal(type_arg->type(), dont_merge_status);
          }
        }
      } else if (insn->has_field()) {
        DexField* field = resolve_field(insn->get_field());
        if (field != nullptr) {
          bool resolve_differently =
              field->get_class() != insn->get_field()->get_class();
          if (resolve_differently) {
            // If a field reference need to be resolved, don't merge as
            // renaming it might cause problems.
            // If a field that can't be renamed is being referenced. Don't
            // merge it as we need the field and this field can't be renamed
            // if having collision.
            // TODO(suree404): can improve.
            record_dont_merge_state(field->get_class(), kStrict,
                                    dont_merge_status);
            record_dont_merge_state(insn->get_field()->get_class(), kStrict,
                                    dont_merge_status);
          }
        } else {
          record_dont_merge_state(insn->get_field()->get_class(), kConditional,
                                  dont_merge_status);
        }
      } else if (insn->has_method()) {
        auto* callee_ref = insn->get_method();
        if (opcode::is_invoke_super(insn->opcode())) {
          // The only allowed pure ref is in invoke-super.
          continue;
        }
        if (!is_internal_def(callee_ref)) {
          record_dont_merge_state(callee_ref->get_class(), kStrict,
                                  dont_merge_status);
          TRACE(VMERGE, 9, "dont_merge %s for pure ref %s",
                SHOW(callee_ref->get_class()), SHOW(callee_ref));
          DexMethod* callee = resolve_method(callee_ref, MethodSearch::Any);
          if (callee != nullptr) {
            record_dont_merge_state(callee->get_class(), kStrict,
                                    dont_merge_status);
            TRACE(VMERGE, 9,
                  "dont_merge %s for it may be invoked as a pure ref %s",
                  SHOW(callee->get_class()), SHOW(callee_ref));
          }
        }
      }
      // Any string of the instruction, such as that of a const-string or one
      // that a call site passes to its bootstrap method, can name a class that
      // code loads by name.
      std::vector<const DexString*> strings;
      insn->gather_strings(strings);
      method_type_like_string_refs += record_type_like_strings(
          strings, record_type_like_string_refs, dont_merge_status);
      for_each_method_handle(insn, [&](const DexMethodHandle* method_handle) {
        record_method_handle_value(method_handle, method, dont_merge_status);
      });
      // The bootstrap method of an invoke-custom receives a lookup in the
      // class of the code that holds it, which merging must not move.
      if (opcode::is_invoke_custom(insn->opcode())) {
        record_dont_merge_state(method->get_class(), kStrict,
                                dont_merge_status);
      }
    }
    if (method_type_like_string_refs != 0) {
      type_like_string_refs += method_type_like_string_refs;
    }
  });
  return type_like_string_refs.load();
}

/**
 * Merging replaces the mergeable in the prototype of every method that names
 * it, so the types in the prototype of a method whose signature may not change
 * (see `method::can_change_signature`) are not merged away. That includes a
 * method kept by `-keep,allowobfuscation`: reflection may find it by its
 * parameter types without its name.
 *
 * A native method is also bound to its declaring class: the runtime links it by
 * the class's name, and a `static synchronized` native method locks the class's
 * `Class` object. Merging moves the mergeable's methods into the merger, so the
 * declaring class of a native method must not be the mergeable.
 */
void record_method_signature(const Scope& scope,
                             DontMergeStatus* dont_merge_status) {
  walk::parallel::methods(scope, [&](DexMethod* method) {
    if (is_native(method)) {
      record_dont_merge_state(method->get_class(), kConditional,
                              dont_merge_status);
    }
    if (!method::can_change_signature(method)) {
      DexProto* proto = method->get_proto();
      record_dont_merge_state(proto->get_rtype(), kConditional,
                              dont_merge_status);
      DexTypeList* args = proto->get_args();
      for (const DexType* type : *args) {
        record_dont_merge_state(type, kConditional, dont_merge_status);
      }
    }
  });
}

void record_blocklist(const Scope& scope,
                      DontMergeStatus* dont_merge_status,
                      const std::vector<std::string>& blocklist) {
  if (blocklist.empty()) {
    return;
  }
  walk::classes(scope, [&](DexClass* cls) {
    // Mark class in blocklist as kStrict don't merge
    for (const auto& name : blocklist) {
      if (strstr(cls->get_name()->c_str(), name.c_str()) != nullptr) {
        TRACE(VMERGE,
              5,
              "%s | %s | %d",
              SHOW(cls),
              cls->rstate.str().c_str(),
              can_delete(cls));
        record_dont_merge_state(cls->get_type(), kStrict, dont_merge_status);
        return;
      }
    }
  });
}

/**
 * The resource passes find R classes by name and accept only static fields, a
 * simple <clinit> and a zero-argument constructor. Merging would give an R
 * class the other class's constructor with an added dummy parameter, or move R
 * fields into a class that is not recognized as an R class. So a pair is never
 * merged when either class is an R class.
 */
void record_r_classes(const Scope& scope,
                      const resources::RClassReader& r_class_reader,
                      DontMergeStatus* dont_merge_status) {
  walk::parallel::classes(scope, [&](DexClass* cls) {
    if (r_class_reader.has_r_class_name(cls)) {
      record_dont_merge_state(cls->get_type(), kStrict, dont_merge_status);
    }
  });
}

/**
 * Merging moves and rewrites the methods of both classes and every reference to
 * the class that goes away. A method excluded from optimization must stay
 * untouched, so neither its class nor any type it mentions in its signature,
 * code or annotations may take part in a merge.
 */
void record_no_optimizations(const Scope& scope,
                             DontMergeStatus* dont_merge_status) {
  walk::parallel::methods(scope, [&](DexMethod* method) {
    if (!method->rstate.no_optimizations()) {
      return;
    }
    std::vector<const DexType*> types;
    method->gather_types(types);
    for (const auto* type : types) {
      record_dont_merge_state(type, kStrict, dont_merge_status);
    }
  });
}

/**
 * Remove pair of classes from merging if they both have clinit function.
 */
void remove_both_have_clinit(ClassMap* mergeable_to_merger) {
  UnorderedBag<DexClass*> to_delete;
  for (const auto& pair : UnorderedIterable(*mergeable_to_merger)) {
    if (pair.first->get_clinit() != nullptr &&
        pair.second->get_clinit() != nullptr) {
      to_delete.insert(pair.first);
    }
  }
  for (DexClass* cls : UnorderedIterable(to_delete)) {
    mergeable_to_merger->erase(cls);
  }
}

/**
 * A merge can run the subclass's static initializer in executions where the
 * input initializes only the superclass. If the superclass is kept, it gains
 * that initializer. If the subclass is kept, uses of the superclass's static
 * members now initialize the subclass.
 *
 * Keeps L22: a pair is not merged when `clinit_may_have_side_effects` reports
 * that the subclass's initializer may have an effect outside its class.
 * Relies on L02 for an initializer without such an effect: only when it runs
 * changes. The check can refuse a safe merge: the analysis also reports the
 * effects of superclass initializers, and the input may never initialize the
 * superclass without the subclass.
 */
void remove_pairs_whose_subclass_clinit_may_have_side_effects(
    ClassMap* mergeable_to_merger) {
  const auto pure_methods = get_pure_methods();
  unordered_erase_if(*mergeable_to_merger, [&](const auto& pair) {
    const auto& [mergeable, merger] = pair;
    const auto* subclass =
        mergeable->get_super_class() == merger->get_type() ? mergeable : merger;
    return subclass->get_clinit() != nullptr &&
           method::clinit_may_have_side_effects(
               subclass, /* allow_benign_method_invocations */ false,
               /* clinit_has_no_side_effects */ nullptr,
               /* non_true_virtuals */ nullptr, &pure_methods) != nullptr;
  });
}

/**
 * Remove pair of classes from merging if there are potentially name collision
 * for static method that can't be renamed.
 */
void remove_unrenamable_collisions(ClassMap* mergeable_to_merger) {
  UnorderedBag<DexClass*> to_delete;
  for (const auto& pair : UnorderedIterable(*mergeable_to_merger)) {
    auto* mergeable = pair.first;
    auto* merger = pair.second;
    for (auto* m : mergeable->get_dmethods()) {
      if (is_constructor(m) || method::is_clinit(m) || can_rename(m)) {
        continue;
      }
      auto* merger_method_ref = DexMethod::get_method(
          merger->get_type(), m->get_name(), m->get_proto());
      if (merger_method_ref != nullptr) {
        to_delete.insert(mergeable);
        break;
      }
    }
  }
  for (DexClass* cls : UnorderedIterable(to_delete)) {
    mergeable_to_merger->erase(cls);
  }
}

/**
 * Merging a class into its superclass drops its instance methods and moves its
 * static methods into the superclass. A virtual call of a dropped method is
 * redirected to the superclass (see `resolve_virtual_calls_to_merger`), but an
 * invoke-direct or invoke-super that names the class, from code that stays,
 * would name a class that no longer exists, so such a class is not merged.
 * Naming the superclass instead would change what an invoke-super calls, since
 * it resolves from the superclass of the class whose code holds it.
 */
void remove_nonvirtual_calls_of_dropped_methods(const Scope& scope,
                                                ClassMap* mergeable_to_merger) {
  // The class `type` if merging drops its instance methods, or nullptr.
  auto get_dropping = [&](const DexType* type) -> DexClass* {
    auto* cls = type_class(type);
    // A null `cls`, of a type without a class, is not a key, so it is never
    // dereferenced.
    auto it = mergeable_to_merger->find(cls);
    if (it == mergeable_to_merger->end() ||
        cls->get_super_class() != it->second->get_type()) {
      return nullptr;
    }
    return cls;
  };
  ConcurrentSet<DexClass*> to_delete;
  walk::parallel::code(scope, [&](DexMethod* caller, IRCode& code) {
    if (!is_static(caller) && get_dropping(caller->get_class()) != nullptr) {
      return;
    }
    for (const auto& mie : cfg::InstructionIterable(code.cfg())) {
      auto* insn = mie.insn;
      if (!opcode::is_invoke_direct(insn->opcode()) &&
          !opcode::is_invoke_super(insn->opcode())) {
        continue;
      }
      auto* callee_ref = insn->get_method();
      if (auto* cls = get_dropping(callee_ref->get_class())) {
        TRACE(VMERGE, 5, "Exclude %s: %s calls %s without virtual dispatch",
              SHOW(cls), SHOW(caller), SHOW(callee_ref));
        to_delete.insert(cls);
      }
    }
  });
  for (DexClass* cls : UnorderedIterable(to_delete)) {
    mergeable_to_merger->erase(cls);
  }
}

/**
 * Merging retypes every field of the mergeable's type and moves the
 * mergeable's fields to the class it merges into. A field whose keep rules do
 * not allow that (`keep_allows_changes`), such as one kept with
 * `-keep,allowobfuscation`, keeps its type and its class from being merged
 * away. A static field's value can name classes as class literals and
 * type-like strings, like code does.
 */
size_t record_field_reference(const Scope& scope,
                              bool record_type_like_string_refs,
                              DontMergeStatus* dont_merge_status) {
  AtomicStatCounter<size_t> type_like_string_refs{0};
  walk::parallel::fields(scope, [&](DexField* field) {
    if (auto* value = field->get_static_value()) {
      record_class_literals(*value, dont_merge_status);
      std::vector<const DexString*> strings;
      value->gather_strings(strings);
      type_like_string_refs += record_type_like_strings(
          strings, record_type_like_string_refs, dont_merge_status);
      record_method_handle_values(*value, dont_merge_status);
    }
    if (!keep_allows_changes(field)) {
      record_dont_merge_state(field->get_type(), kConditional,
                              dont_merge_status);
      record_dont_merge_state(field->get_class(), kConditional,
                              dont_merge_status);
    }
  });
  return type_like_string_refs.load();
}

TypeLikeStringStats record_referenced(
    const Scope& scope,
    const std::vector<std::string>& blocklist,
    const resources::RClassReader& r_class_reader,
    bool record_type_like_string_refs,
    DontMergeStatus* dont_merge_status) {
  TypeLikeStringStats stats;
  stats.annotation_refs =
      record_annotation(scope, record_type_like_string_refs, dont_merge_status);
  stats.code_refs = record_code_reference(scope, record_type_like_string_refs,
                                          dont_merge_status);
  stats.static_field_refs = record_field_reference(
      scope, record_type_like_string_refs, dont_merge_status);
  record_method_signature(scope, dont_merge_status);
  record_blocklist(scope, dont_merge_status, blocklist);
  record_r_classes(scope, r_class_reader, dont_merge_status);
  record_no_optimizations(scope, dont_merge_status);
  return stats;
}

void move_fields(DexClass* from_cls, DexClass* to_cls) {
  DexType* target_cls_type = to_cls->get_type();
  auto fields = from_cls->get_all_fields();
  for (DexField* field : fields) {
    TRACE(VMERGE, 5, "move field : %s ", SHOW(field));
    from_cls->remove_field(field);
    DexFieldSpec field_spec;
    field_spec.cls = target_cls_type;
    field->change(field_spec, true /* rename_on_collision */);

    TRACE(VMERGE, 5, "field after : %s ", SHOW(field));
    to_cls->add_field(field);
  }
}

void update_references(const Scope& scope,
                       const UnorderedMap<DexType*, DexType*>& update_map,
                       const MethodRefMap& methodref_update_map) {
  walk::parallel::opcodes(
      scope,
      [&update_map](DexMethod* method) {
        // Ignore references in methods in classes that are going to be
        // removed.
        return update_map.count(method->get_class()) == 0u;
      },
      [&](DexMethod* method, IRInstruction* insn) {
        if (insn->has_type()) {
          const auto* ref_type = insn->get_type();
          DexType* type =
              const_cast<DexType*>(type::get_element_type_if_array(ref_type));
          auto find_mergeable = update_map.find(type);
          if (find_mergeable == update_map.end()) {
            return;
          }
          always_assert_log(insn->opcode() != OPCODE_NEW_INSTANCE,
                            "Vertical Merging: type reference still exists %s",
                            SHOW(insn));
          auto* merger_type = find_mergeable->second;
          if (type::is_array(ref_type)) {
            auto* array_merger_type = type::make_array_type(
                merger_type, type::get_array_level(ref_type));
            insn->set_type(array_merger_type);
          } else {
            insn->set_type(const_cast<DexType*>(merger_type));
          }
        } else if (insn->has_field()) {
          auto* insn_field = insn->get_field();
          always_assert_log(!update_map.count(insn_field->get_class()),
                            "Vertical Merging: Field reference still exists %s",
                            SHOW(insn));
        } else if (insn->has_method()) {
          auto* insn_method = insn->get_method();
          auto find = methodref_update_map.find(insn_method);
          if (find != methodref_update_map.end()) {
            insn->set_method(find->second);
          } else {
            always_assert_log(
                !update_map.count(insn_method->get_class()),
                "Vertical Merging: Method reference still exists %s in %s",
                SHOW(insn), SHOW(method));
          }
        }
        // `record_method_handle_value` keeps the classes that method handles
        // name from merging.
        for_each_method_handle(insn, [&](const DexMethodHandle* method_handle) {
          auto* named_class =
              DexMethodHandle::isInvokeType(method_handle->type())
                  ? method_handle->methodref()->get_class()
                  : method_handle->fieldref()->get_class();
          assert_log(!update_map.count(named_class),
                     "Vertical Merging: a method handle names a merged class "
                     "in %s",
                     SHOW(method));
        });
      });
  // Update type refs in all field or method specs.
  type_reference::TypeRefUpdater updater(update_map);
  updater.update_methods_fields(scope);
}

void update_implements(DexClass* from_cls, DexClass* to_cls) {
  std::set<const DexType*, dextypes_comparator> new_intfs;
  TRACE(VMERGE, 5, "interface before : ");
  for (const auto& cls_intf : *to_cls->get_interfaces()) {
    TRACE(VMERGE, 5, "  %s", SHOW(cls_intf));
    new_intfs.emplace(cls_intf);
  }
  for (const auto& cls_intf : *from_cls->get_interfaces()) {
    new_intfs.emplace(cls_intf);
  }
  DexTypeList::ContainerType deque;

  TRACE(VMERGE, 5, "interface after : ");
  for (const auto& intf : new_intfs) {
    TRACE(VMERGE, 5, "  %s", SHOW(intf));
    deque.emplace_back(intf);
  }

  auto* implements = DexTypeList::make_type_list(std::move(deque));
  to_cls->set_interfaces(implements);
}

/**
 * Bring `ch` up to date after the merges, so that it matches
 * `build_type_hierarchy` of the resulting scope.
 */
void update_type_hierarchy(const ClassMap& mergeable_to_merger,
                           ClassHierarchy* ch) {
  for (const auto& [mergeable, merger] :
       UnorderedIterable(mergeable_to_merger)) {
    (*ch)[mergeable->get_super_class()].erase(mergeable->get_type());
    ch->erase(mergeable->get_type());
    (*ch)[merger->get_super_class()].insert(merger->get_type());
  }
}

void remove_merged(Scope& scope, const ClassMap& mergeable_to_merger) {
  if (mergeable_to_merger.empty()) {
    return;
  }
  for (const auto& pair : UnorderedIterable(mergeable_to_merger)) {
    TRACE(VMERGE,
          5,
          "Removing class | %s | merged into | %s",
          SHOW(pair.first),
          SHOW(pair.second));
  }

  scope.erase(remove_if(scope.begin(), scope.end(),
                        [&](DexClass* cls) {
                          return mergeable_to_merger.find(cls) !=
                                 mergeable_to_merger.end();
                        }),
              scope.end());
}

/**
 * Try to resolve the virtual calls on a mergeable type to be a method ref on
 * its merger. If fail, we remove the mergeable-merger pair.
 */
void resolve_virtual_calls_to_merger(const Scope& scope,
                                     ClassMap& mergeable_to_merger) {
  ConcurrentSet<DexClass*> excluded_mergeables;
  InsertOnlyConcurrentMap<IRInstruction*, DexMethodRef*> resolved_virtual_calls;
  walk::parallel::code(scope, [&](DexMethod* /* method */, IRCode& code) {
    cfg_adapter::iterate(&code, [&](MethodItemEntry& mie) {
      auto* insn = mie.insn;
      if (opcode::is_invoke_virtual(insn->opcode())) {
        auto* mergeable_method_ref = insn->get_method();
        auto* container = type_class(mergeable_method_ref->get_class());
        if (container == nullptr) {
          return cfg_adapter::LOOP_CONTINUE;
        }
        auto find_merger = mergeable_to_merger.find(container);
        if (find_merger != mergeable_to_merger.end() &&
            (excluded_mergeables.count(container) == 0u)) {
          auto* merger_method_ref = DexMethod::get_method(
              find_merger->second->get_type(), mergeable_method_ref->get_name(),
              mergeable_method_ref->get_proto());
          // Merger is the subclass.
          if (find_merger->second->get_super_class() == container->get_type()) {
            // XXX(fengliu): The possible overriding from subclasses of the
            // merger class is not checked because the case is excluded earlier
            // in collect_can_merge.
            if ((merger_method_ref != nullptr) &&
                is_internal_def(merger_method_ref)) {
              resolved_virtual_calls.emplace(insn, merger_method_ref);
            }
          } else { // Merger is the superclass.
            if (resolve_virtual(find_merger->second,
                                mergeable_method_ref->get_name(),
                                mergeable_method_ref->get_proto()) != nullptr) {
              merger_method_ref =
                  DexMethod::make_method(find_merger->second->get_type(),
                                         mergeable_method_ref->get_name(),
                                         mergeable_method_ref->get_proto());
              resolved_virtual_calls.emplace(insn, merger_method_ref);
            } else {
              // There is no instance of the mergeable class. So virtual calls
              // on the mergeable class should be invalid or unreachable. To
              // handle the "impossible" case, we can remove the virtual call or
              // simply not do the merging. Here we exclude the mergeable for
              // simplicity.
              excluded_mergeables.insert(container);
              TRACE(VMERGE, 5,
                    "Exclude a pair: virtual call %s is not resolvable to the "
                    "superclass %s",
                    SHOW(insn), SHOW(find_merger->second));
            }
          }
        }
      }
      return cfg_adapter::LOOP_CONTINUE;
    });
  });
  for (auto* cls : UnorderedIterable(excluded_mergeables)) {
    mergeable_to_merger.erase(cls);
  }
  for (auto& pair : UnorderedIterable(resolved_virtual_calls)) {
    auto* insn = pair.first;
    auto* container = type_class(insn->get_method()->get_class());
    if (mergeable_to_merger.count(container) != 0u) {
      insn->set_method(pair.second);
    }
  }
}

} // namespace

/**
 * For an invoke-super call on a parent's method
 *
 * a) When Parent.v is a pure ref, we update it to a method ref on grandparent
 * class.
 *
 *  invoke-super Parent.v => invoke-super GrandParent.v
 *
 * b) When Parent.v is a method definition, we relocate it to the child class
 * and rename it if conflict. These invocations can only be the merger class.
 *
 *  invoke-super Parent.v => invoke-virtual Child.relocated_parent_v
 *
 * At the time, below invocation can be different when child overrides the
 * method. These invocations should be resolved to child ref before running into
 * this.
 *
 *  invoke-virtual Parent.v => invoke-virtual Child.v
 *
 */
void VerticalMergingPass::change_super_calls(
    const ClassMap& mergeable_to_merger) {

  // Update invoke-super.
  // The invoke-super Parent.v could only be called from child class.
  auto process_subclass_methods = [&](DexClass* child, DexClass* parent) {
    UnorderedMap<DexMethodRef*, std::vector<IRInstruction*>> callee_to_insns;
    for (DexMethod* method : child->get_dmethods()) {
      get_call_to_super(method, parent, &callee_to_insns);
    }
    for (DexMethod* method : child->get_vmethods()) {
      get_call_to_super(method, parent, &callee_to_insns);
    }
    for (DexMethod* method : parent->get_dmethods()) {
      get_call_to_super(method, parent, &callee_to_insns);
    }
    handle_invoke_super(callee_to_insns, child, parent);
  };

  for (const auto& pair : UnorderedIterable(mergeable_to_merger)) {
    DexClass* merger = pair.second;
    DexClass* mergeable = pair.first;
    if (merger->get_super_class() == mergeable->get_type()) {
      process_subclass_methods(merger, mergeable);
    }
  }
}

/**
 * For an invoke-direct call on parent's constructor, move the method to
 * merger class and resolve conflicts.
 */
void VerticalMergingPass::change_init_calls(
    const Scope& scope, const ClassMap& mergeable_to_merger) {

  // Update invoke-direct constructor.
  // The invoke-direct Parent.<init> could be called from child or from parent's
  // constructors, or from any other code.

  ConcurrentMap<DexMethod*, UnorderedSet<DexMethod*>> concurrent_init_callers;
  walk::parallel::opcodes(scope, [&](DexMethod* method, IRInstruction* insn) {
    if (!insn->has_method()) {
      return;
    }
    auto* insn_method = insn->get_method();
    if (!method::is_init(insn_method)) {
      return;
    }
    auto* cls = type_class(insn_method->get_class());
    if (mergeable_to_merger.count(cls) == 0u) {
      return;
    }
    auto* insn_method_def = insn_method->as_def();
    redex_assert(insn_method_def);
    concurrent_init_callers.update(
        insn_method_def,
        [method](auto*, auto& set, auto) { set.insert(method); });
    TRACE(VMERGE, 5, "Changing init call %s", SHOW(insn));
  });

  for (const auto& pair : UnorderedIterable(mergeable_to_merger)) {
    DexClass* merger = pair.second;
    DexClass* mergeable = pair.first;
    if (merger->get_super_class() != mergeable->get_type()) {
      continue;
    }
    UnorderedMap<DexMethod*, UnorderedSet<DexMethod*>> init_callers;
    for (auto* ctor : mergeable->get_ctors()) {
      auto it = concurrent_init_callers.find(ctor);
      if (it != concurrent_init_callers.end()) {
        init_callers.emplace(ctor, std::move(it->second));
      }
    }
    handle_invoke_init(init_callers, merger, mergeable);
  }
}

void VerticalMergingPass::move_methods(DexClass* from_cls,
                                       DexClass* to_cls,
                                       bool is_merging_super_to_sub,
                                       MethodRefMap* methodref_update_map) {
  DexType* target_cls_type = to_cls->get_type();
  TRACE(VMERGE, 5, "Move methods from %s to %s:", SHOW(from_cls), SHOW(to_cls));
  auto move_method = [&](DexMethod* method, bool rename_on_collision) {
    from_cls->remove_method(method);
    DexMethodSpec spec;
    spec.cls = target_cls_type;
    method->change(spec, rename_on_collision);
    to_cls->add_method(method);
  };
  auto all_methods = from_cls->get_all_methods();
  for (DexMethod* method : all_methods) {
    TRACE(VMERGE, 5, "%s | %s | %s", SHOW(from_cls), SHOW(to_cls),
          SHOW(method));
    if (method::is_clinit(method)) {
      // We have removed pairs that both have clinit, so we can just move
      // clinit to target class.
      // Relies on L02: the moved <clinit> runs when the merged class
      // initializes, which can change when it runs. A pair is not merged when
      // the static initializer analysis reports that the subclass's <clinit>
      // may have an effect outside its class
      // (`remove_pairs_whose_subclass_clinit_may_have_side_effects`).
      auto* target_method_ref = DexMethod::get_method(
          target_cls_type, method->get_name(), method->get_proto());
      if (target_method_ref != nullptr) {
        DexMethodRef::erase_method(target_method_ref);
      }
      move_method(method, false /* rename_on_collision */);
    } else if (is_merging_super_to_sub) {
      // Super class is being merged into subclass
      auto* target_method_ref = DexMethod::get_method(
          target_cls_type, method->get_name(), method->get_proto());
      if (target_method_ref != nullptr) {
        TRACE(VMERGE, 5, "ALREADY EXISTED METHODREF %s",
              SHOW(target_method_ref));
        if (!is_internal_def(target_method_ref)) {
          // the method resolved is not defined in target class, so the method
          // in mergeable class should have implementation for the method ref
          // in target class. Remove the method ref in target class and
          // substitute it with real method implementation.
          (*methodref_update_map)[target_method_ref] = method;
          DexMethodRef::erase_method(target_method_ref);
          TRACE(VMERGE, 5, "Erasing method ref.");
          move_method(method, false /* rename_on_collision */);
        } else {
          if (is_constructor(method)) {
            // Referenced constructors are already handled in
            // change_super_calls. The rest constructors are unused and they are
            // discarded.
            continue;
          } else if (!method->is_virtual()) {
            // Static or direct method. Safe to move
            if (can_rename(method)) {

              move_method(method, true /* rename_on_collision */);
            } else {
              move_method(method, false /* rename_on_collision */);
            }
          } else {
            // Otherwise the method is virtual and child class overrides the
            // method in parent, we shouldn't care for the method as it is dead
            // code. But we need to combine annotation of method and their
            // reference state into merger class's method because we are
            // basically merging two methods.
            auto* target_method_def = target_method_ref->as_def();
            // Relies on L09: the surviving method may carry
            // the removed method's system annotations, such as Throws.
            target_method_def->combine_annotations_with(method);
            target_method_def->rstate.join_with(method->rstate);
            (*methodref_update_map)[method] = target_method_ref;
          }
        }
      } else {
        always_assert(!is_abstract(method) || is_abstract(to_cls));
        move_method(method, false /* rename_on_collision */);
      }
    } else {
      // Subclass is being merged into super class. Just discard the instance
      // methods as they should not be referenced, otherwise they won't be
      // mergeable. Move the non-constructor static methods from subclass to
      // super class.
      if (is_static(method) && !is_constructor(method)) {
        if (can_rename(method)) {
          move_method(method, true /* rename_on_collision */);
        } else {
          move_method(method, false /* rename_on_collision */);
        }
      }
    }
  }
}

void VerticalMergingPass::merge_classes(const Scope& scope,
                                        const ClassMap& mergeable_to_merger) {
  UnorderedMap<DexType*, DexType*> update_map;
  // To store the needed changes from `Mergeable.method` to `Merger.method`.
  MethodRefMap methodref_update_map;

  change_super_calls(mergeable_to_merger);
  change_init_calls(scope, mergeable_to_merger);

  for (const auto& pair : UnorderedIterable(mergeable_to_merger)) {
    DexClass* merger = pair.second;
    DexClass* mergeable = pair.first;
    bool is_merging_super_to_sub =
        merger->get_super_class() == mergeable->get_type();
    move_fields(mergeable, merger);
    move_methods(mergeable, merger, is_merging_super_to_sub,
                 &methodref_update_map);
    if (is_merging_super_to_sub) {
      // We are merging super class into sub class, set merger's super class to
      // mergeable's super class.
      merger->set_super_class(mergeable->get_super_class());
      update_implements(mergeable, merger);
    }
    update_map[mergeable->get_type()] = merger->get_type();
    stable_class_key::record_merge(merger->get_type(), mergeable);
    // Combine mergeable classes annotation and reference state with those
    // of merger classes. Relies on L09: the merger may gain system annotations
    // that describe the mergeable class rather than itself.
    merger->combine_annotations_with(mergeable);
    merger->rstate.join_with(mergeable->rstate);
  }
  rewriter::TypeStringMap type_string_map;
  for (const auto& [old_type, new_type] : UnorderedIterable(update_map)) {
    type_string_map.add_type_name(old_type->get_name(), new_type->get_name());
  }
  rewriter::rewrite_dalvik_annotation_signature(scope, type_string_map);
  update_references(scope, update_map, methodref_update_map);
}

size_t VerticalMergingPass::merge_round(
    Scope& scope,
    const XStoreRefs& xstores,
    ClassHierarchy* ch,
    const resources::RClassReader& r_class_reader,
    PassManager& mgr,
    bool first_round) {
  DontMergeStatus dont_merge_status;
  auto type_like_string_stats =
      record_referenced(scope, m_blocklist, r_class_reader,
                        !m_unsafe_ignore_type_like_strings, &dont_merge_status);
  size_t num_single_extend;
  auto mergeable_to_merger = collect_can_merge(
      scope, *ch, xstores, dont_merge_status, &num_single_extend);

  remove_both_have_clinit(&mergeable_to_merger);
  remove_pairs_whose_subclass_clinit_may_have_side_effects(
      &mergeable_to_merger);
  remove_unrenamable_collisions(&mergeable_to_merger);
  remove_nonvirtual_calls_of_dropped_methods(scope, &mergeable_to_merger);
  resolve_virtual_calls_to_merger(scope, mergeable_to_merger);

  merge_classes(scope, mergeable_to_merger);
  update_type_hierarchy(mergeable_to_merger, ch);
  remove_merged(scope, mergeable_to_merger);
  if (slow_invariants_debug) {
    always_assert(*ch == build_type_hierarchy(scope));
  }
  if (first_round) {
    mgr.set_metric("num_single_extend", num_single_extend);
    mgr.set_metric("num_type_like_string_annotation_refs",
                   type_like_string_stats.annotation_refs);
    mgr.set_metric("num_type_like_string_code_refs",
                   type_like_string_stats.code_refs);
    mgr.set_metric("num_type_like_string_static_field_refs",
                   type_like_string_stats.static_field_refs);
  }
  return mergeable_to_merger.size();
}

void VerticalMergingPass::run_pass(DexStoresVector& stores,
                                   ConfigFiles& conf,
                                   PassManager& mgr) {
  auto scope = build_class_scope(stores);
  XStoreRefs xstores(stores, conf.normal_primary_dex());
  auto ch = build_type_hierarchy(scope);
  resources::RClassReader r_class_reader(conf.get_global_config());
  size_t round_merged = merge_round(scope, xstores, &ch, r_class_reader, mgr,
                                    /* first_round */ true);
  size_t num_merged = round_merged;
  size_t num_rounds = 1;
  while (m_merge_whole_chains && round_merged > 0) {
    round_merged = merge_round(scope, xstores, &ch, r_class_reader, mgr,
                               /* first_round */ false);
    num_merged += round_merged;
    num_rounds++;
  }
  post_dexen_changes(scope, stores);
  mgr.set_metric("num_merged", num_merged);
  mgr.set_metric("num_rounds", num_rounds);
}

static VerticalMergingPass s_pass;
