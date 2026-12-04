/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <memory>
#include <string>
#include <vector>

#include "DexAnnotation.h"

class DexEncodedValue;
class DexEncodedValueArray;
class DexFieldRef;
class DexIdx;
class DexMethod;
class DexMethodHandle;
class DexMethodRef;
class DexProto;
class DexString;
struct RedexContext;

/**
 * The call site of invoke-custom (dex 038): a bootstrap method handle
 * (`method_handle()`), the name and method type that the bootstrap method
 * receives (`method_name()`, `method_type()`), and further bootstrap
 * arguments (`args()`), which can be constants, class literals, method
 * types and method handles. To link a call site, ART calls the bootstrap
 * method, which returns a `java.lang.invoke.CallSite`. Once ART has
 * installed it, every invoke-custom with that call_site_id in that dex file
 * invokes the CallSite's current target.
 *
 * Representation. When DexIdx decodes an input dex file, it caches a
 * DexCallSite by call_site_id index, and every invoke-custom it decodes from
 * that file gets its call site through that cache. So the invoke-custom
 * instructions that name one index share one object, except that the cache is
 * not synchronized: when DexLoader decodes classes in parallel, two threads can
 * make two objects for one index. RedexContext owns the call sites; they are
 * not interned. DexOutput writes one call_site_id for each DexCallSite object
 * that an output dex file uses (distinct ids can share one encoded call site
 * array). So invoke-custom instructions in one output dex file that share a
 * DexCallSite, such as the copies that inlining or block duplication makes,
 * share its linkage: a copy creates no new call site. A pass that changes call
 * sites replaces them with one MethodHandleRewriter: within that rewrite,
 * instructions share a replacement when they share the original object and map
 * it to the same values, and distinct originals stay distinct.
 *
 * Running an invoke-custom can run any code: the bootstrap method's and the
 * target's (`method::has_unknown_target`). What it does also depends on the
 * class of the method that holds it: when ART links the call site, the
 * bootstrap method receives a `MethodHandles.Lookup` whose lookup class is
 * that class. So moving an invoke-custom to a method of another class can
 * change what it does, and the inliner does not inline it into another
 * class. `depends_on_holder_class_beyond_superclass` reports it, together
 * with an instruction that holds an invoke-direct method handle of a method
 * that is not known to be private, whose target also depends on that class
 * (see `resolve_method_handle`); `depends_on_holder_class` adds
 * invoke-super.
 *
 * The methods and fields that its method handles name follow the policy on
 * DexMethodHandle, and the semantic liberties Redex takes with call sites are
 * those that website/docs/fb/faq/specbreaker.md ("Method handles") states.
 */
class DexCallSite {
  friend struct RedexContext;

 public:
  DexCallSite(DexMethodHandle* linker_method_handle,
              const DexString* linker_method_name,
              DexProto* linker_method_type,
              std::vector<std::unique_ptr<DexEncodedValue>> linker_args)
      : m_linker_method_handle(linker_method_handle),
        m_linker_method_name(linker_method_name),
        m_linker_method_type(linker_method_type),
        m_linker_method_args(std::move(linker_args)) {}

  DexMethodHandle* method_handle() const { return m_linker_method_handle; }
  const DexString* method_name() const { return m_linker_method_name; }
  DexProto* method_type() const { return m_linker_method_type; }
  const std::vector<std::unique_ptr<DexEncodedValue>>& args() const {
    return m_linker_method_args;
  }

  void gather_strings(std::vector<const DexString*>& lstring) const;
  // The types the method type and the bootstrap arguments name, not those of
  // the methods and fields the method handles refer to.
  void gather_types(std::vector<const DexType*>& ltype) const;
  void gather_methodhandles(std::vector<DexMethodHandle*>& lmethodhandle) const;
  void gather_methods(std::vector<DexMethodRef*>& lmethod) const;
  void gather_fields(std::vector<DexFieldRef*>& lfield) const;

  DexEncodedValueArray as_encoded_value_array() const;

 private:
  DexMethodHandle* m_linker_method_handle;
  const DexString* m_linker_method_name;
  DexProto* m_linker_method_type;
  std::vector<std::unique_ptr<DexEncodedValue>> m_linker_method_args;
};
