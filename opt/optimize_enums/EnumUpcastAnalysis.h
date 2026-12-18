/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#pragma once
#include <functional>
#include <limits>

#include <sparta/PatriciaTreeMapAbstractEnvironment.h>
#include <sparta/PatriciaTreeSetAbstractDomain.h>

#include "BaseIRAnalyzer.h"
#include "ControlFlow.h"
#include "EnumConfig.h"
#include "LiveRange.h"
#include "OptimizeEnumsUnsafeType.h"
#include "TypeUtil.h"

namespace optimize_enums {

/**
 * Return whether the method is
 * LEnumSubtype;.valueOf:(Ljava/lang/String;)LEnumSubtype;
 */
bool is_enum_valueof(const DexMethodRef* method);

/**
 * Return whether the method is LEnumSubtype;.values:()[LEnumSubtype;
 */
bool is_enum_values(const DexMethodRef* method);

/**
 * Whether `field_ref` is a Kotlin enum's synthetic `$ENTRIES` field, of type
 * `kotlin.enums.EnumEntries`. It is recognized by its type, as shrinkers that
 * ran on a library before Redex may have renamed it.
 */
bool is_enum_entries(const DexFieldRef* field_ref);

/**
 * Whether `field_ref` is an enum's synthetic values array field, usually
 * `$VALUES`. It is recognized by its type, as shrinkers that ran on a library
 * before Redex may have renamed it.
 */
bool is_enum_values_field(const DexFieldRef* field_ref);

/**
 * Whether `iput`, in the constructor `ctor`, writes a field of the
 * constructor's own class on the instance under construction, as
 * `use_def_chains` of the constructor tell.
 */
bool writes_own_field(const DexMethod* ctor,
                      const live_range::UseDefChains& use_def_chains,
                      const IRInstruction* iput);

/**
 * Whether `field` must keep its name or its existence, as a keep rule
 * requires. Code Redex does not see, such as JNI or reflection, may use such
 * a field, so OptimizeEnums must neither delete it nor change its type.
 */
bool is_kept_field(const DexField* field);

constexpr const char* KT_ENUM_ENTRIES_TYPE = "Lkotlin/enums/EnumEntries;";
constexpr const char* KT_ENUM_ENTRIES_FACTORY_METHOD =
    "Lkotlin/enums/EnumEntriesKt;.enumEntries:([Ljava/lang/Enum;)Lkotlin/"
    "enums/EnumEntries;";
constexpr const char* KT_ENUM_ENTRIES_LIST_CTOR =
    "Lkotlin/enums/EnumEntriesList;.<init>:([Ljava/lang/Enum;)V";

/**
 * Whether `method` is Kotlin's `EnumEntriesKt.enumEntries(Enum[])`, with
 * which a Kotlin enum's `<clinit>` builds `$ENTRIES` from the values array.
 * It returns `EnumEntries`, or the `EnumEntriesList` that it constructs once
 * ResolveRefsPass has specialized the reference. A method with the same name
 * and arguments that returns anything else is other code, about which nothing
 * is known. OptimizeEnums relies on the factory only allocating, so an app's
 * copy marked `no_optimizations`, whose code may not be what runs, does not
 * count.
 */
bool is_kt_enum_entries_factory(const DexMethodRef* method);

/**
 * Whether `method` is `EnumEntriesList.<init>(Enum[])`, all the factory does.
 * `<clinit>` calls it directly once MethodInlinePass has inlined the factory.
 * As for the factory, a copy marked `no_optimizations` does not count.
 */
bool is_kt_enum_entries_list_ctor(const DexMethodRef* method);

// Store possible types for a register although we only care about Object,
// Enum and Enum's subtypes.
using EnumTypes = sparta::PatriciaTreeSetAbstractDomain<const DexType*>;
using EnumTypeEnvironment =
    sparta::PatriciaTreeMapAbstractEnvironment<reg_t, EnumTypes>;

class EnumFixpointIterator final
    : public ir_analyzer::BaseIRAnalyzer<EnumTypeEnvironment> {
 public:
  explicit EnumFixpointIterator(const cfg::ControlFlowGraph& cfg,
                                const Config& config)
      : ir_analyzer::BaseIRAnalyzer<EnumTypeEnvironment>(cfg),
        m_config(config) {}

  void analyze_instruction(const IRInstruction* insn,
                           EnumTypeEnvironment* env) const override;

  static EnumTypeEnvironment gen_env(const DexMethod* method);

 private:
  const Config& m_config;

  const DexType* ENUM_TYPE = type::java_lang_Enum();
  const DexType* OBJECT_TYPE = type::java_lang_Object();
};

/**
 * Whether boxing may change the result of `instance-of test` on a value of
 * `type`, a candidate enum or an array of one. Boxing replaces an enum
 * constant with an `Integer`, and an enum array with an `Integer` array of the
 * same rank. Returns true when the two give different results for `test`, or
 * when either result is unknown: a class or interface needed to decide it is
 * missing from the input, or Redex cannot rule out a match through a supertype
 * that a newer device could add. At runtime, `Number` matches only the
 * `Integer`, and `Enum` matches only the enum constant; `Object` and
 * `Comparable` match both, and `String` matches neither. Even when the runtime
 * results agree, this function returns true if Redex cannot prove that they
 * agree. For a one-dimensional enum array, only its `Integer[]` replacement
 * passes a `Number[]` test; neither array passes a `Number` test.
 *
 * When a subtype comparison is needed, this function calls
 * `type::is_instance_on_device_if_known` for each result. For a `test` that is
 * not part of the app, a miss in the build SDK need not rule out a match on a
 * newer device. Take `enum E { X }`. In the build SDK, neither `E.X` nor an
 * `Integer` is a `List`, but a newer device could make `Number`, the
 * superclass of `Integer`, implement `List`. The query therefore answers
 * unknown for `Integer`, and this function returns true.
 *
 * The query assumes instead that a well-known type whose definition is a final
 * class, such as `String` or `Void`, stays final, and no class can extend a
 * final class. Consider a test against `String` or `Void`. If its loaded
 * definition is final, and `E`, `Integer` and their superclass chains are
 * loaded too, neither `E.X` nor its `Integer` matches, so this function returns
 * false. Without the definition of the target, the query cannot rely on
 * finality. Even with a loaded final target, a search that finds no match and
 * visits a type missing from the input answers unknown.
 *
 * When both queries answer true, this function returns false on the strength
 * of the loaded SDK definitions, and an older device could lack a supertype
 * that they list. Through API 36, the only supertypes that an enum and an
 * `Integer` share are `Object`, `Comparable` and `Serializable`, and both have
 * had all three since API 1.
 */
bool boxing_may_change_instance_of(const DexType* type, const DexType* test);

void reject_unsafe_enums(
    const std::vector<DexClass*>& classes,
    Config* config,
    const std::function<void(const DexType*, UnsafeType u)>& reject_fn);
} // namespace optimize_enums
