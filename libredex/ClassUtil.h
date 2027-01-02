/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include <vector>

#include "ConcurrentContainers.h"
#include "DeterministicContainers.h"
#include "DexClass.h"

namespace klass {

struct Serdes {
  std::vector<const DexType*> serdes;

  Serdes(const DexType* deser,
         const DexType* flatbuf_deser,
         const DexType* ser,
         const DexType* flatbuf_ser)
      : serdes{deser, flatbuf_deser, ser, flatbuf_ser} {}

  std::vector<const DexType*> get_all_serdes() { return serdes; }

  const DexType* get_deser() { return serdes[0]; }
  const DexType* get_flatbuf_deser() { return serdes[1]; }
  const DexType* get_ser() { return serdes[2]; }
  const DexType* get_flatbuf_ser() { return serdes[3]; }
};

/**
 * Return possible deserializer and serializer classes of the given class
 * 'class$Deserializer;', 'class_Deserializer;', 'class$Serializer;',
 * 'class_Serializer;'
 */
Serdes get_serdes(const DexClass* cls);

/**
 * Looks for a <clinit> method for the given class, creates a new one if it
 * does not exist
 */
DexMethod* get_or_create_clinit(DexClass* cls, bool need_cfg = false);

/**
 * Return true if the parent chain leads to known classes.
 * False if one of the parent is in a scope unknown to redex.
 */
bool has_hierarchy_in_scope(DexClass* cls);

/**
 * Adds the superclasses and interfaces of `cls`, transitively, to
 * `supertypes`, and returns whether the input defines all of them. A supertype
 * the input does not define may declare any method.
 */
bool add_supertypes(const DexClass* cls,
                    UnorderedSet<const DexType*>* supertypes);

/**
 * Answers whether a virtual or interface call may run a method that a class of
 * a scope inherits from a type missing from the input. The method override
 * graph knows only the input's methods, so it never lists such a method. A
 * class may inherit one when any of its supertypes, at any depth, superclass
 * or interface, is missing:
 *
 *   class Adapter extends VendorRoot implements Sink {}
 *   class Plugin implements Sink, VendorApi {}
 *
 * With `VendorRoot` and `VendorApi` missing, a call of `Sink.accept` or
 * `Adapter.accept` on an Adapter may run an `accept` that `VendorRoot`
 * declares or inherits, and a call of `Sink.accept` on a Plugin may run a
 * default `accept` of `VendorApi`. A class that declares or inherits from the
 * input a method of that name and prototype runs it, or an override of it,
 * instead. Redex assumes that a type missing from the input is not a subtype
 * of a class or interface of the app (the "Types missing from the input"
 * liberty in `specbreaker.md`), so a call that names an app type reaches only
 * classes that the input shows extending or implementing it. A call that names
 * a type that is not part of the app may also reach classes that derive from it
 * through a missing type. This class does not count those calls: the method
 * such a call names is external or does not resolve, so a caller already
 * treats the call as unknown code when a class may override it.
 *
 * External classes, such as those loaded from the platform jars, count as
 * defined: a class that inherits a method from one runs an external method of
 * the input. Safe to query from several threads.
 */
class MissingInheritance {
 public:
  explicit MissingInheritance(const Scope& scope);

  // Whether a virtual or interface call of `ref` may run a method that the
  // input does not define. True when some non-abstract class of the scope meets
  // three conditions: it is the type `ref` names, or extends or implements that
  // type at any depth; it has a supertype missing from the input; and
  // `resolve_virtual` on it finds no method of the input for `ref`'s name and
  // prototype. An abstract class does not count, because no object has it as
  // its own class. Its non-abstract subclasses count, even when only the
  // abstract class names the missing type. "May" errs toward true: it counts
  // calls that throw because default methods conflict. `ref` need not resolve.
  // A caller that gets true treats the call as a call to unknown code.
  bool may_run_missing_method(const DexMethodRef* ref) const;

 private:
  // The non-abstract classes of the scope whose hierarchy the input does not
  // define, by their own type and by each of their supertypes.
  UnorderedMap<const DexType*, std::vector<const DexClass*>> m_missing_classes;
  // What `may_run_missing_method` found, by method reference.
  mutable InsertOnlyConcurrentMap<const DexMethodRef*, bool>
      m_runs_missing_method;
};

/**
 * Return true if the name matches "$$Lambda$", "$$ExternalSyntheticLambda"
 */
bool maybe_d8_desugared_anonymous_class(const DexClass* cls);

/*
 * Return true if the name matches "$[0-9]".
 */
bool maybe_non_d8_desugared_anonymous_class(const DexClass* cls);

/**
 * Return true if it is either a d8-desugared or non-d8-desugared anonymous
 * class.
 */
bool maybe_anonymous_class(const DexClass* cls);

/**
 * Whether the runtime may create instances of the interface without a class
 * in the input implementing it: a java.lang.reflect.Proxy class for it, or the
 * implementation of an annotation. Relies on L08: for any other interface,
 * Redex assumes a proxy only if the interface or one of its virtual methods
 * is a root or cannot be renamed (`method::may_have_runtime_implementations`).
 */
bool may_be_instantiated_at_runtime(const DexClass* intf);

}; // namespace klass
