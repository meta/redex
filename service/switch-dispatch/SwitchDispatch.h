/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <utility>

#include "DexClass.h"

struct Location;

namespace dispatch {

enum Type {
  // All ctor dispatch takes in a type tag param whether that's injected by
  // Redex or not.
  // If Redex appends the type tag param, it's guaranteed to be the last param.
  // Otherwise, the position of the type tag param is encoded in
  // `type_tag_param_idx`.
  // When Redex generates and injects the type tag param, sometimes the ctor
  // dispatch needs to save its value to a dedicated field synthesized by Redex.
  CTOR_SAVE_TYPE_TAG_PARAM,
  // A ctor dispatch that does not handle the field assignment of the type tag
  // param. This means that the assignment is handled by the existing input
  // program.
  CTOR,
  STATIC,
  VIRTUAL,
  DIRECT,
  OTHER_TYPE
};

struct Spec {
  DexType* owner_type;
  Type type;
  const std::string name;
  DexProto* proto;
  DexAccessFlags access_flags;
  DexField* type_tag_field;
  // The method that the dispatch calls with an invoke-super for a type tag it
  // has no case for, or nullptr. It may be an interface default method only
  // in dex 037 or later output, since constraint A24 (see DexVersion.h) forbids
  // an invoke-super that names an interface method before dex 037. Class
  // merging keeps this precondition with
  // Model::split_by_overridden_default_methods.
  DexMethod* overridden_meth;
  std::optional<size_t> max_num_dispatch_target;
  std::optional<size_t> type_tag_param_idx;
  bool keep_debug_info;

  Spec(DexType* owner_type,
       Type type,
       std::string name,
       DexProto* proto,
       DexAccessFlags access_flags,
       DexField* type_tag_field,
       DexMethod* overridden_meth,
       bool keep_debug_info)
      : owner_type(owner_type),
        type(type),
        name(std::move(name)),
        proto(proto),
        access_flags(access_flags),
        type_tag_field(type_tag_field),
        overridden_meth(overridden_meth),
        keep_debug_info(keep_debug_info) {
    max_num_dispatch_target = std::nullopt;
    type_tag_param_idx = std::nullopt;
  }

  Spec(DexType* owner_type,
       Type type,
       std::string name,
       DexProto* proto,
       DexAccessFlags access_flags,
       DexField* type_tag_field,
       DexMethod* overridden_meth,
       std::optional<size_t> type_tag_param_idx,
       bool keep_debug_info)
      : owner_type(owner_type),
        type(type),
        name(std::move(name)),
        proto(proto),
        access_flags(access_flags),
        type_tag_field(type_tag_field),
        overridden_meth(overridden_meth),
        type_tag_param_idx(type_tag_param_idx),
        keep_debug_info(keep_debug_info) {
    max_num_dispatch_target = std::nullopt;
  }

  Spec(DexType* owner_type,
       Type type,
       std::string name,
       DexProto* proto,
       DexAccessFlags access_flags,
       DexField* type_tag_field,
       DexMethod* overridden_meth,
       std::optional<size_t> max_num_dispatch_target,
       std::optional<size_t> type_tag_param_idx,
       bool keep_debug_info)
      : owner_type(owner_type),
        type(type),
        name(std::move(name)),
        proto(proto),
        access_flags(access_flags),
        type_tag_field(type_tag_field),
        overridden_meth(overridden_meth),
        max_num_dispatch_target(max_num_dispatch_target),
        type_tag_param_idx(type_tag_param_idx),
        keep_debug_info(keep_debug_info) {}
};

struct DispatchMethod {
  DexMethod* main_dispatch;
  std::vector<DexMethod*> sub_dispatches;

  explicit DispatchMethod(DexMethod* main) : main_dispatch(main) {}
  DispatchMethod(DexMethod* main, std::vector<DexMethod*> subs)
      : main_dispatch(main), sub_dispatches(std::move(subs)) {}
};

using SwitchIndices = std::set<int>;

/**
 * A high level API that assesses the size of the switch dispatch needed and
 * potentially split it when necessary.
 */
dispatch::DispatchMethod create_virtual_dispatch(
    const Spec& spec,
    const std::map<SwitchIndices, DexMethod*>& indices_to_callee);

DexMethod* create_ctor_or_static_dispatch(
    const Spec& spec,
    const std::map<SwitchIndices, DexMethod*>& indices_to_callee);

/**
 * Create a simple dispatch for the methods who should have the same proto and
 * same `this` type if the methods are virtual or direct. Methods should all
 * be direct, static or virtual, do not support constructors or mix.
 */
DexMethod* create_simple_dispatch(
    const std::map<SwitchIndices, DexMethod*>& indices_to_callee,
    DexAnnotationSet* anno = nullptr,
    bool with_debug_item = false);

/**
 * Generate a new dispatch method name.
 */
const DexString* gen_dispatch_name(DexType* owner,
                                   DexProto* proto,
                                   const std::string_view orig_name);

/**
 * If the method's name starts with DISPATH_PREFIX and contains a switch
 * instruction or some conditional branches, it may be an dispatch method.
 * This is only used in method-merger service.
 */
bool may_be_dispatch(const DexMethod* method);
} // namespace dispatch
