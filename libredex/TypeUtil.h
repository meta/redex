/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once

#include "DexClass.h"
#include "FrameworkApi.h"
#include "WellKnownTypes.h"
#include <Lazy.h>
#include <optional>

/**
 * Basic datatypes used by bytecode.
 */
enum class DataType : uint8_t {
  Void,
  Boolean,
  Byte,
  Short,
  Char,
  Int,
  Long,
  Float,
  Double,
  Object,
  Array
};

namespace type {

#define DECLARE_TYPE(name, _) DexType* name();

#define FOR_EACH DECLARE_TYPE
WELL_KNOWN_TYPES
KOTLIN_JVM_INTERNAL_TYPES
#undef FOR_EACH
#undef DECLARE_TYPE

namespace pseudo {
#define DECLARE_PSEUDO_TYPE_FIELD(name, _) DexFieldRef* name();

#define FOR_EACH DECLARE_PSEUDO_TYPE_FIELD
PRIMITIVE_PSEUDO_TYPE_FIELDS
KOTLIN_JVM_INTERNAL_FIELDS
#undef FOR_EACH
} // namespace pseudo

// Do some simple checks to ascertain whether the descriptor looks valid.
// NOTE: may fail for UTF strings.
bool is_valid(std::string_view descriptor);

/**
 * Return true if the type is a primitive.
 */
bool is_primitive(const DexType* type);

/**
 * Return true if the type is either a long or a double
 */
bool is_wide_type(const DexType* type);

/**
 * Return true if the type is an array type.
 */
bool is_array(const DexType* type);

/**
 * Return true if the type is an object type (array types included).
 */
bool is_object(const DexType* type);

/**
 * Return true if the type is a primitive type that fits within a 32-bit
 * register, i.e., boolean, byte, char, short or int.
 */
bool is_integral(const DexType* type);

bool is_int(const DexType* type);

bool is_char(const DexType* type);

bool is_short(const DexType* type);

bool is_boolean(const DexType* type);

bool is_byte(const DexType* type);

bool is_long(const DexType* type);

bool is_float(const DexType* type);

bool is_double(const DexType* type);

bool is_void(const DexType* type);

bool is_java_lang_object_array(const DexType* type);

bool is_enum_array(const DexType* type);

bool is_reference_array(const DexType* type);

/*
 * Whether every array is an instance of the type `descriptor` names, which
 * holds exactly for Object, Cloneable and Serializable. No other non-array type
 * is a supertype of any array type (JLS 4.10.3). Callers pass an element
 * descriptor, `t->str().substr(get_array_level(t))`, so the element type is
 * neither looked up nor created.
 */
bool is_array_supertype(std::string_view descriptor);

/*
 * Return the shorty char for this type.
 * int -> I
 * bool -> Z
 * ... primitive etc.
 * any reference -> L
 */
char type_shorty(const DexType* type);

/**
 * Check whether a type is provably castable to another type.
 * That is, if `base_type` is an ancestor or an interface implemented by `type`.
 * However, if this function returns false, `type` may still be castable to
 * `base_type`.
 *
 * An array is castable to java.lang.Object, Cloneable and Serializable, and
 * to an array of one of them of lower rank; it is castable to an array of the
 * same rank whose element type its own element type is castable to, judged
 * only for element types that exist, and to no array of higher rank.
 *
 * A return value of false indicates uncastability if `base_type` is
 * app-internal.
 * Relies on L10: no type missing from the input is a subtype of an app type.
 */
bool check_cast(const DexType* type, const DexType* base_type);

/**
 * Return the package for a valid DexType.
 */
std::string_view get_package_name(const DexType* type);

/**
 * Check if the two types are from the same package.
 */
bool same_package(const DexType* type1, const DexType* type2);

/**
 * Return the simple name w/o the package name and the ending ';' for a valid
 * DexType. E.g., 'Lcom/facebook/Simple;' -> 'Simple'.
 */
std::string get_simple_name(const DexType* type);

/**
 * Return the level of the array type, that is the number of '[' in the array.
 * int[] => [I
 * int[][] => [[I
 * etc.
 */
uint32_t get_array_level(const DexType* type);

/**
 * The component type of an array is the type of the values contained in the
 * array. E.g.:
 *
 * [LFoo; -> LFoo;
 * [[LFoo; -> [LFoo;
 */
DexType* make_array_component_type(const DexType* type);

/**
 * Like `make_array_component_type`, but returns null instead of creating the
 * component type when it does not exist yet.
 */
DexType* get_array_component_type(const DexType* type);

/**
 * An array's component type may also be an array. Recursively unwrapping these
 * array types will give us the element type. E.g.:
 *
 * [LFoo; -> LFoo;
 * [[LFoo; -> LFoo;
 *
 * If the input argument is not an array type, this returns null.
 *
 * The terms "component type" and "element type" are defined in the JLS:
 * https://docs.oracle.com/javase/specs/jls/se7/html/jls-10.html
 */
DexType* make_array_element_type(const DexType* type);

/**
 * Like `make_array_element_type`, but returns null instead of creating the
 * element type when it does not exist yet.
 */
DexType* get_array_element_type(const DexType* type);

/**
 * Return the element type of a given array type or the type itself if it's not
 * an array.
 *
 * Examples:
 *   [java.lang.String -> java.lang.String
 *   java.lang.Integer -> java.lang.Integer
 */
const DexType* make_element_type_if_array(const DexType* type);

/**
 * Like `make_element_type_if_array`, but returns null instead of creating the
 * element type of an array when it does not exist yet.
 */
const DexType* get_element_type_if_array(const DexType* type);

/**
 * Return the (level 1) array type of a given type.
 */
DexType* make_array_type(const DexType* type);

/**
 * Return the array type of a given type in specified level.
 */
DexType* make_array_type(const DexType* type, uint32_t level);

/**
 * Returns the corresponding wrapper type of primitive types
 * e.g.
 *   I -> Ljava/lang/Integer;
 *   Z -> Ljava/lang/Boolean;
 *   ... etc.
 * returns nullptr if argument `type` is not a primitive type or is void
 */
DexType* get_boxed_reference_type(const DexType* type);

DexMethodRef* make_unboxing_method_for_type(const DexType* type);

/* Takes a reference type, returns the Number(i.e. abstract) method of its
 * corresponding unboxing method. Notes: this is only used for detecting
 * boxing/unboxing pattern in CSE. Once we can resolve Ljava/lang/Number;.* to
 * its proper impls in each callsite, this function can be removed.
 */
DexMethodRef* make_Number_unboxing_method_for_type(const DexType* type);

DexMethodRef* make_value_of_method_for_type(const DexType* type);

/**
 * Return the basic datatype of given DexType.
 */
DataType to_datatype(const DexType* t);

/**
 * Subclass check. Copied from VirtualScope.
 * We can make this much faster in time.
 */
bool is_subclass(const DexType* parent, const DexType* child);

/**
 * Evaluate a type check on the `src_type` against the `test_type`. It is
 * equivalent to the semantic of the INSTANCE_OF check. If the check passes, the
 * function returns 1; if it fails, the function returns 0. If it cannot be
 * determined, the function returns none.
 */
std::optional<int32_t> evaluate_type_check(const DexType* src_type,
                                           const DexType* test_type);

/**
 * Whether every instance of the class `type` is an instance of `base_type`,
 * judged from the classes Redex has loaded. Unlike `check_cast`, which answers
 * false where it does not know a class, this answers nullopt when `type` is not
 * `base_type` and is not loaded itself, or when no class or interface above
 * `type` leads to `base_type` and one of those it visited is not loaded. For a
 * loaded `base_type` that is neither an interface nor Object, only superclasses
 * are visited. For arrays, it follows Java's array rules (JLS 4.10.3): an array
 * is an instance of Object, Cloneable and Serializable, of an array of those of
 * lower rank, and of no other type that is not an array; arrays of the same
 * rank compare by their element types.
 */
std::optional<bool> is_instance_of_if_known(const DexType* type,
                                            const DexType* base_type);

/**
 * Whether Redex treats the superclass and interfaces that `cls` declares as all
 * of its direct supertypes on every device. `cls` must not be null. True for a
 * class of the app and for Redex's well-known types: the entries of
 * `g_redex->pointers_cache().m_well_known_types`, which `WELL_KNOWN_TYPES`
 * (including `Object` and `Enum`) and `KOTLIN_JVM_INTERNAL_TYPES` in
 * `WellKnownTypes.h` supply. False for any other external class: a newer device
 * may give it a direct supertype that its definition does not list, as API 36
 * made `ExecutorService` extend `AutoCloseable`. Where this holds for a final
 * class, Redex also assumes that the class stays final on every device.
 */
bool has_stable_supertypes(const DexClass* cls);

/**
 * Like `is_instance_of_if_known`, but allows for supertypes that a newer device
 * may add and the inputs do not list. Only a false answer of
 * `is_instance_of_if_known` can differ, and only by becoming nullopt. When
 * `type` is a class or interface:
 *
 * - When `base_type` is a class or interface of the app, the answer is that of
 *   `is_instance_of_if_known`. On a newer device, an external class can gain a
 *   direct supertype, but Redex assumes that it is never a class or interface
 *   of the app: Android's boot class loader, which loads the framework, never
 *   looks in the app's dex. An external class can still list a supertype that
 *   both a jar and the app's dex define. If Redex accepts that duplicate name,
 *   for example under `jar_loader.allowed_prefixes`, it keeps the app's
 *   definition, and a search that reaches `base_type` through that listed
 *   supertype answers true.
 * - When `base_type` is a well-known type whose definition is a final class,
 *   such as `String` or `Void`, the answer is also that of
 *   `is_instance_of_if_known`: this query assumes that the class stays final,
 *   and no class can extend a final class.
 * - For any other non-array `base_type` that is not part of the app (an
 *   external class, or one missing from the input), the search starts at
 *   `type` itself. If it finds no match and any definition it visits fails
 *   `has_stable_supertypes`, the answer is nullopt.
 *
 * Arrays follow the array rules of `is_instance_of_if_known`, with the
 * on-device check when comparing reference element types. In every case, a
 * search that finds no match and visits a type missing from the input still
 * answers nullopt.
 *
 * If the search reaches `base_type` through listed supertypes, it answers true:
 * an enum that implements `ExecutorService` is an `Executor`. When a match
 * depends on a supertype that a jar's definition lists, a device older than
 * the jar may lack that supertype.
 */
std::optional<bool> is_instance_on_device_if_known(const DexType* type,
                                                   const DexType* base_type);

/*
 * Whether replacing a value of array type `type` by one of a narrower or wider
 * type, as when removing, forwarding past or weakening a cast, can change what
 * ART's verifier merges it with other values to, so that the merge loses a
 * type a use relies on. That holds unless the innermost element type is a
 * primitive or a class with no interface among its supertypes, all known to
 * Redex: such classes merge to their closest common superclass, a class too.
 * Any interface can be lost: ART merges two classes to their closest common
 * superclass, which drops the interfaces both implement, and newer versions
 * merge a class and an interface to an interface the class implements, picked
 * by rules Redex does not model. A parameter of an interface type accepts any
 * reference, but an `I[]` accepts no `Object[]`.
 */
bool merge_can_lose_array_bound(const DexType* type);

/**
 * Whether the access flags of `accessee`, a method or field, let code in
 * `accessor`'s class use it. A null `accessee` answers true. Whether the
 * member's class may be named is a separate check (the DexClass overload).
 *
 * +-------------------------+--------+----------+-----------+-------+
 * | Access Levels Modifier  | Class  | Package  | Subclass  | World |
 * +-------------------------+--------+----------+-----------+-------+
 * | public                  | Y      | Y        | Y         | Y     |
 * | protected               | Y      | Y        | Y         | N     |
 * | no modifier             | Y      | Y        | N         | N     |
 * | private                 | Y      | N        | N         | N     |
 * +-------------------------+--------+----------+-----------+-------+
 *
 * This helper does not look at the receiver. For a protected member of another
 * package it checks only that the accessor's class is a subclass of the
 * member's class, as ART does. The JVM rule that a protected instance member
 * declared in another package be used only on a receiver of the accessor's
 * class or a subclass (JVMS 4.10.1.8) holds for Redex's input and must hold for
 * its output, so a caller that moves code or retypes a receiver must keep it.
 */
template <typename DexMember>
bool can_access(const DexMethod* accessor, const DexMember* accessee) {
  if (accessee == nullptr) {
    // In case the accessee is nullptr, we return true. Since blocking nullptr
    // is not the intention of this check.
    return true;
  }
  auto* accessor_class = accessor->get_class();
  if (is_public(accessee) || accessor_class == accessee->get_class()) {
    return true;
  }
  if (is_private(accessee)) {
    // Cannot be same class
    return false;
  }
  auto accessee_class = accessee->get_class();
  auto from_same_package = same_package(accessor_class, accessee_class);
  always_assert(is_protected(accessee) || is_package_private(accessee));
  if (from_same_package) {
    return true;
  }
  if (is_protected(accessee) && check_cast(accessor_class, accessee_class)) {
    return true;
  }
  return false;
}
/**
 * Validate if the method may name a class, e.g. in a `check-cast`,
 * `new-instance` or `const-class`. The table above is for members: a class is
 * accessible when it is public or in the accessor's own package, whatever its
 * other flags, as the device resolves it.
 */
template <>
inline bool can_access(const DexMethod* accessor, const DexClass* accessee) {
  if (accessee == nullptr) {
    // In case the accessee is nullptr, we return true. Since blocking nullptr
    // is not the intention of this check.
    return true;
  }
  return is_public(accessee) ||
         same_package(accessor->get_class(), accessee->get_type());
}

/**
 * Validate if the method may name a type, e.g. in a `check-cast` or
 * `instance-of`: a class as above, an array by its element class, as the device
 * checks it. A type Redex has no class for is assumed accessible, which suits
 * judging code that already exists; code a pass adds uses `can_name_type`.
 */
inline bool can_access_type(const DexMethod* accessor, const DexType* type) {
  return can_access(accessor, type_class(get_element_type_if_array(type)));
}

/**
 * Validate if code a pass adds to a method of class `accessor_class` may name
 * a type, e.g. in a `check-cast`: a primitive type, or a class (for an array,
 * its element class) that Redex has a definition of. A type whose class Redex
 * cannot see is refused, because nothing shows that the device lets the method
 * name it. A class qualifies when it is public or in the method's package,
 * or, when `app_classes_made_public_later` is set, when it is defined in the
 * app: the pass makes such a class public itself (as the inliner does with
 * visibility changes), or it runs while the `NeedsEverythingPublic` property
 * is established and a later pass destroys it (`MakePublicPass`, which makes
 * every app class public), so nothing checks access in between. A class Redex
 * knows only as external, such as one of the Android framework, must be
 * public: another class loader may define it, and then it is in another
 * runtime package than the method, whatever the names of their packages (JVMS
 * 5.3, 5.4.4).
 */
inline bool can_name_type_from(const DexType* accessor_class,
                               const DexType* type,
                               bool app_classes_made_public_later) {
  const auto* element = get_element_type_if_array(type);
  // A DEX may name an array type and not its element type, which then has no
  // DexType and so no class.
  if (element == nullptr) {
    return false;
  }
  if (is_primitive(element)) {
    return true;
  }
  const auto* cls = type_class(element);
  if (cls == nullptr) {
    return false;
  }
  if (cls->is_external()) {
    return is_public(cls);
  }
  return app_classes_made_public_later || is_public(cls) ||
         same_package(accessor_class, cls->get_type());
}

inline bool can_name_type(const DexMethod* accessor,
                          const DexType* type,
                          bool app_classes_made_public_later) {
  return can_name_type_from(accessor->get_class(), type,
                            app_classes_made_public_later);
}

bool is_kotlin_class(DexClass* cls);

bool is_kotlin_function_interface(const DexType* type);

/**
 * Returns true if the class is a Kotlin lambda.
 *
 * If you need to analyze lambda properties (e.g., determining if a lambda is
 * non-capturing or trivial), use KotlinLambdaAnalyzer instead to avoid
 * redundant computation.
 */
bool is_kotlin_lambda(const DexClass* cls);

bool is_kotlin_internal_type(const DexType* type);

/**
 * Whether `source_type`, which the caller guarantees is a subtype of
 * `target_type` in the current hierarchy (`check_cast`), is one at the min SDK
 * that `api` describes too: the relation is checked, not only that the types
 * exist. An array is accepted as an Object, a Cloneable or a Serializable, or
 * as an array of one of them of lower rank; a source of lower rank than the
 * target is refused; arrays of the same rank are compared by element type, and
 * refused where one has no `DexType`. `java.lang.Object` as the target is
 * always accepted. For a source that is not an array, or for the element
 * types of arrays of the same rank:
 *
 * - False when the target has no class, or is external and missing from
 *   `api`. Without an API file `api` is empty.
 * - Otherwise `is_subtype_at_min_sdk` decides, following the superclasses
 *   and interfaces that `api` records for framework classes.
 */
bool is_min_sdk_acceptable(const DexType* source_type,
                           const DexType* target_type,
                           const api::AndroidSDK& api);

/**
 * Whether `type` is `target` or a subtype of it in the class hierarchy of the
 * min SDK that `api` describes. A framework class that `api` describes takes
 * its superclass and interfaces from `api`, an app class its own; the walk
 * stops at any other external class. Array types are not handled.
 */
bool is_subtype_at_min_sdk(const DexType* type,
                           const DexType* target,
                           const api::AndroidSDK& api);
}; // namespace type
