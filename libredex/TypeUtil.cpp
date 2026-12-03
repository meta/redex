/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "TypeUtil.h"

#include <algorithm>

#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexUtil.h"
#include "KotlinLambdaAnalyzer.h"
#include "Lazy.h"
#include "RedexContext.h"
#include "Show.h"
#include "Trace.h"

namespace {
bool contains_digits_only(std::string_view str) {
  return std::all_of(str.begin(), str.end(),
                     [](unsigned char c) { return std::isdigit(c); });
}
} // namespace

namespace type {

#define DEFINE_CACHED_TYPE(func_name, _) \
  DexType* func_name() { return g_redex->pointers_cache().type_##func_name(); }

#define FOR_EACH DEFINE_CACHED_TYPE
WELL_KNOWN_TYPES
KOTLIN_JVM_INTERNAL_TYPES
#undef FOR_EACH

namespace pseudo {

#define DEFINE_CACHED_PSEUDO_TYPE(func_name, _)           \
  DexFieldRef* func_name() {                              \
    return g_redex->pointers_cache().field_##func_name(); \
  }

#define FOR_EACH DEFINE_CACHED_PSEUDO_TYPE
PRIMITIVE_PSEUDO_TYPE_FIELDS
KOTLIN_JVM_INTERNAL_FIELDS
#undef FOR_EACH

} // namespace pseudo

bool is_valid(std::string_view descriptor) {
  if (descriptor.empty()) {
    return false;
  }
  size_t non_array_start = 0;

  while (non_array_start < descriptor.length() &&
         descriptor[non_array_start] == '[') {
    ++non_array_start;
  }
  if (non_array_start == descriptor.length()) {
    return false;
  }

  switch (descriptor[non_array_start]) {
  case 'Z':
  case 'B':
  case 'S':
  case 'C':
  case 'I':
  case 'J':
  case 'F':
  case 'D':
  case 'V':
    return non_array_start + 1 == descriptor.length(); // Must be last character
  case 'L':
    break;
  default:
    return false;
  }

  // Object type now.

  // Must be at least three characters.
  if (non_array_start + 3 > descriptor.length()) {
    return false;
  }

  // Last one is a semicolon.
  if (descriptor[descriptor.length() - 1] != ';') {
    return false;
  }

  // Scan the identifiers.
  size_t start = non_array_start + 1;
  size_t i = start;
  for (; i != descriptor.length() - 1; ++i) {
    if (descriptor[i] == '/') {
      // Found a segment, do a check.
      if (!is_valid_identifier(descriptor.substr(start, i - start))) {
        return false;
      }
      start = i + 1;
    }
  }
  if (start != i) {
    // Handle tail.
    if (!is_valid_identifier(descriptor.substr(start, i - start))) {
      return false;
    }
  }

  return true;
}

bool is_primitive(const DexType* type) {
  auto const name = type->get_name()->str();
  always_assert_type_log(is_valid(name), INVALID_DEX, "Invalid type name: %s",
                         type->get_name()->c_str());
  switch (name[0]) {
  case 'Z':
  case 'B':
  case 'S':
  case 'C':
  case 'I':
  case 'J':
  case 'F':
  case 'D':
  case 'V':
    return true;
  case 'L':
  case '[':
    return false;
  default:
    not_reached_log("unexpected leading character in type: %s",
                    type->get_name()->c_str());
  }
}

bool is_wide_type(const DexType* type) {
  const auto* const name = type->get_name()->c_str();
  switch (name[0]) {
  case 'J':
  case 'D':
    return true;
  default:
    return false;
  }
  not_reached();
}

bool is_array(const DexType* type) {
  return type->get_name()->c_str()[0] == '[';
}

bool is_object(const DexType* type) {
  char sig = type->get_name()->c_str()[0];
  return (sig == 'L') || (sig == '[');
}

namespace {

std::string_view array_component_name(const DexType* array_type) {
  std::string_view name = array_type->get_name()->str();
  return name.substr(1);
}

std::string_view array_element_name(const DexType* array_type) {
  std::string_view name = array_type->get_name()->str();
  auto element_pos = name.find_first_not_of('[');
  always_assert_log(element_pos != std::string_view::npos,
                    "Array type without an element type: %s",
                    array_type->c_str());
  return name.substr(element_pos);
}

} // namespace

bool is_java_lang_object_array(const DexType* type) {
  return is_array(type) &&
         array_component_name(type) == java_lang_Object()->str();
}

bool is_enum_array(const DexType* type) {
  return is_array(type) &&
         array_component_name(type) == java_lang_Enum()->str();
}

bool is_reference_array(const DexType* type) {
  if (!is_array(type)) {
    return false;
  }
  char component_sig = array_component_name(type)[0];
  return (component_sig == 'L') || (component_sig == '[');
}

bool is_array_supertype(std::string_view descriptor) {
  return descriptor == "Ljava/lang/Object;" ||
         descriptor == "Ljava/lang/Cloneable;" ||
         descriptor == "Ljava/io/Serializable;";
}

bool is_integral(const DexType* type) {
  char sig = type->get_name()->c_str()[0];
  switch (sig) {
  case 'Z':
  case 'B':
  case 'S':
  case 'C':
  case 'I': {
    return true;
  }
  default: {
    return false;
  }
  }
}

bool is_int(const DexType* type) { return type->get_name()->c_str()[0] == 'I'; }

bool is_char(const DexType* type) {
  return type->get_name()->c_str()[0] == 'C';
}

bool is_short(const DexType* type) {
  return type->get_name()->c_str()[0] == 'S';
}

bool is_boolean(const DexType* type) {
  return type->get_name()->c_str()[0] == 'Z';
}

bool is_byte(const DexType* type) {
  return type->get_name()->c_str()[0] == 'B';
}

bool is_long(const DexType* type) {
  return type->get_name()->c_str()[0] == 'J';
}

bool is_float(const DexType* type) {
  return type->get_name()->c_str()[0] == 'F';
}

bool is_double(const DexType* type) {
  return type->get_name()->c_str()[0] == 'D';
}

bool is_void(const DexType* type) {
  return type->get_name()->c_str()[0] == 'V';
}

char type_shorty(const DexType* type) {
  const auto* const name = type->get_name()->c_str();
  switch (name[0]) {
  case '[':
    return 'L';
  case 'V':
  case 'Z':
  case 'B':
  case 'S':
  case 'C':
  case 'I':
  case 'J':
  case 'F':
  case 'D':
  case 'L':
    return name[0];
  default:
    not_reached();
  }
}

bool check_cast(const DexType* type, const DexType* base_type) {
  if (type == base_type) {
    return true;
  }
  if (type != nullptr && is_array(type)) {
    if (base_type == nullptr) {
      return false;
    }
    auto level = get_array_level(type);
    auto base_level = get_array_level(base_type);
    if (level > base_level) {
      // `type` has more array levels, so the base, or the base's element type
      // if it is an array, must be a supertype of an array: java.lang.Object,
      // Cloneable or Serializable.
      return is_array_supertype(base_type->str().substr(base_level));
    }
    if (level < base_level) {
      // The base has more array levels, so the element type of `type` would
      // have to be an instance of an array type, and it is not an array.
      return false;
    }
    // `[A` is an instance of `[B` when A is an instance of B. Only look the
    // element types up: creating them would make the set of existing types
    // depend on the order in which parallel passes run their queries. A
    // primitive or never-created element type has no class, and no class
    // extends it, so `check_cast` can prove nothing about it.
    const auto* element = get_array_element_type(type);
    const auto* base_element = get_array_element_type(base_type);
    return element != nullptr && base_element != nullptr &&
           check_cast(element, base_element);
  }
  return is_instance_of_if_known(type, base_type).value_or(false);
}

/**
 * Lcom/facebook/ClassA; ==> Lcom/facebook/
 */
std::string_view get_package_name(const DexType* type) {
  const auto name = type->get_name()->str();
  auto pos = name.find_last_of('/');
  if (pos == std::string::npos) {
    return "";
  }
  return name.substr(0, pos + 1);
}

bool same_package(const DexType* type1, const DexType* type2) {
  return get_package_name(type1) == get_package_name(type2);
}

std::string get_simple_name(const DexType* type) {
  return java_names::internal_to_simple(type->str());
}

uint32_t get_array_level(const DexType* type) {
  const auto* name = type->get_name()->c_str();
  uint32_t level = 0;
  while (*name++ == '[' && (++level != 0u)) {
    ;
  }
  return level;
}

DexType* make_array_component_type(const DexType* type) {
  if (!is_array(type)) {
    return nullptr;
  }
  return DexType::make_type(array_component_name(type));
}

DexType* get_array_component_type(const DexType* type) {
  if (!is_array(type)) {
    return nullptr;
  }
  return DexType::get_type(array_component_name(type));
}

DexType* make_array_element_type(const DexType* type) {
  if (!is_array(type)) {
    return nullptr;
  }
  return DexType::make_type(array_element_name(type));
}

DexType* get_array_element_type(const DexType* type) {
  if (!is_array(type)) {
    return nullptr;
  }
  return DexType::get_type(array_element_name(type));
}

const DexType* make_element_type_if_array(const DexType* type) {
  if (is_array(type)) {
    return make_array_element_type(type);
  }
  return type;
}

const DexType* get_element_type_if_array(const DexType* type) {
  if (is_array(type)) {
    return get_array_element_type(type);
  }
  return type;
}

DexType* make_array_type(const DexType* type) {
  always_assert(type != nullptr);
  return DexType::make_type(
      DexString::make_string("[" + type->get_name()->str()));
}

DexType* make_array_type(const DexType* type, uint32_t level) {
  always_assert(type != nullptr);
  if (level == 0) {
    return DexType::make_type(type->get_name());
  }
  const auto elem_name = type->str();
  const uint32_t size = static_cast<uint32_t>(elem_name.size()) + level;
  std::string name;
  name.reserve(size + 1);
  name.append(level, '[');
  name.append(elem_name.begin(), elem_name.end());
  return DexType::make_type(DexString::make_string(name));
}

DexType* get_boxed_reference_type(const DexType* type) {
  switch (type::type_shorty(type)) {
  case 'Z':
    return type::java_lang_Boolean();
  case 'B':
    return type::java_lang_Byte();
  case 'S':
    return type::java_lang_Short();
  case 'C':
    return type::java_lang_Character();
  case 'I':
    return type::java_lang_Integer();
  case 'J':
    return type::java_lang_Long();
  case 'F':
    return type::java_lang_Float();
  case 'D':
    return type::java_lang_Double();
  default:
    return nullptr;
  }
}

// Takes a reference type, returns its corresponding unboxing method
DexMethodRef* make_unboxing_method_for_type(const DexType* type) {
  if (type == type::java_lang_Boolean()) {
    return DexMethod::make_method("Ljava/lang/Boolean;.booleanValue:()Z");
  } else if (type == type::java_lang_Byte()) {
    return DexMethod::make_method("Ljava/lang/Byte;.byteValue:()B");
  } else if (type == type::java_lang_Short()) {
    return DexMethod::make_method("Ljava/lang/Short;.shortValue:()S");
  } else if (type == type::java_lang_Character()) {
    return DexMethod::make_method("Ljava/lang/Character;.charValue:()C");
  } else if (type == type::java_lang_Integer()) {
    return DexMethod::make_method("Ljava/lang/Integer;.intValue:()I");
  } else if (type == type::java_lang_Long()) {
    return DexMethod::make_method("Ljava/lang/Long;.longValue:()J");
  } else if (type == type::java_lang_Float()) {
    return DexMethod::make_method("Ljava/lang/Float;.floatValue:()F");
  } else if (type == type::java_lang_Double()) {
    return DexMethod::make_method("Ljava/lang/Double;.doubleValue:()D");
  }
  return nullptr;
}

DexMethodRef* make_Number_unboxing_method_for_type(const DexType* type) {
  if (type == type::java_lang_Boolean()) {
    return DexMethod::make_method("Ljava/lang/Number;.booleanValue:()Z");
  } else if (type == type::java_lang_Byte()) {
    return DexMethod::make_method("Ljava/lang/Number;.byteValue:()B");
  } else if (type == type::java_lang_Short()) {
    return DexMethod::make_method("Ljava/lang/Number;.shortValue:()S");
  } else if (type == type::java_lang_Character()) {
    return DexMethod::make_method("Ljava/lang/Number;.charValue:()C");
  } else if (type == type::java_lang_Integer()) {
    return DexMethod::make_method("Ljava/lang/Number;.intValue:()I");
  } else if (type == type::java_lang_Long()) {
    return DexMethod::make_method("Ljava/lang/Number;.longValue:()J");
  } else if (type == type::java_lang_Float()) {
    return DexMethod::make_method("Ljava/lang/Number;.floatValue:()F");
  } else if (type == type::java_lang_Double()) {
    return DexMethod::make_method("Ljava/lang/Number;.doubleValue:()D");
  }
  return nullptr;
}

// Take a reference type, returns its valueOf function
DexMethodRef* make_value_of_method_for_type(const DexType* type) {
  if (type == type::java_lang_Boolean()) {
    return DexMethod::make_method(
        "Ljava/lang/Boolean;.valueOf:(Z)Ljava/lang/Boolean;");
  } else if (type == type::java_lang_Byte()) {
    return DexMethod::make_method(
        "Ljava/lang/Byte;.valueOf:(B)Ljava/lang/Byte;");
  } else if (type == type::java_lang_Short()) {
    return DexMethod::make_method(
        "Ljava/lang/Short;.valueOf:(S)Ljava/lang/Short;");
  } else if (type == type::java_lang_Character()) {
    return DexMethod::make_method(
        "Ljava/lang/Character;.valueOf:(C)Ljava/lang/Character;");
  } else if (type == type::java_lang_Integer()) {
    return DexMethod::make_method(
        "Ljava/lang/Integer;.valueOf:(I)Ljava/lang/Integer;");
  } else if (type == type::java_lang_Long()) {
    return DexMethod::make_method(
        "Ljava/lang/Long;.valueOf:(J)Ljava/lang/Long;");
  } else if (type == type::java_lang_Float()) {
    return DexMethod::make_method(
        "Ljava/lang/Float;.valueOf:(F)Ljava/lang/Float;");
  } else if (type == type::java_lang_Double()) {
    return DexMethod::make_method(
        "Ljava/lang/Double;.valueOf:(D)Ljava/lang/Double;");
  }
  return nullptr;
}

DataType to_datatype(const DexType* t) {
  const auto* const name = t->get_name()->c_str();
  switch (name[0]) {
  case 'V':
    return DataType::Void;
  case 'Z':
    return DataType::Boolean;
  case 'B':
    return DataType::Byte;
  case 'S':
    return DataType::Short;
  case 'C':
    return DataType::Char;
  case 'I':
    return DataType::Int;
  case 'J':
    return DataType::Long;
  case 'F':
    return DataType::Float;
  case 'D':
    return DataType::Double;
  case 'L':
    return DataType::Object;
  case '[':
    return DataType::Array;
  default:
    not_reached();
  }
}

bool is_subclass(const DexType* parent, const DexType* child) {
  const auto* super = child;
  while (super != nullptr) {
    if (parent == super) {
      return true;
    }
    auto* const cls = type_class(super);
    if (cls == nullptr) {
      break;
    }
    super = cls->get_super_class();
  }
  return false;
}

std::optional<int32_t> evaluate_type_check(const DexType* src_type,
                                           const DexType* test_type) {
  if (test_type == src_type) {
    // Trivial.
    return 1;
  }

  // Early optimization: always true for test_type = java.lang.Object.
  if (test_type == java_lang_Object()) {
    return 1;
  }

  auto* test_cls = type_class(test_type);
  if (test_cls == nullptr) {
    return std::nullopt;
  }

  auto* src_cls = type_class(src_type);
  if (src_cls == nullptr) {
    return std::nullopt;
  }

  // OK, let's simplify for now. While some SDK classes should be set in
  // stone, let's only work on internals.
  if (test_cls->is_external() || src_cls->is_external()) {
    return std::nullopt;
  }

  // Class vs class, for simplicity.
  if (!is_interface(test_cls) && !is_interface(src_cls)) {
    if (type::check_cast(src_cls->get_type(), test_cls->get_type())) {
      // If check-cast succeeds, the result will be `true`.
      return 1;
    } else if (!type::check_cast(test_cls->get_type(), src_cls->get_type())) {
      // The check can never succeed, as the test class is not a subtype.
      return 0;
    }
    return std::nullopt;
  }

  return std::nullopt;
}

bool merge_can_lose_array_bound(const DexType* type) {
  if (!is_array(type)) {
    return false;
  }
  const auto* element_type = get_array_element_type(type);
  if (element_type == nullptr) {
    return true;
  }
  if (is_primitive(element_type)) {
    return false;
  }
  for (const auto* t = element_type; t != java_lang_Object();) {
    const auto* cls = type_class(t);
    if (cls == nullptr || is_interface(cls) ||
        !cls->get_interfaces()->empty() || cls->get_super_class() == nullptr) {
      return true;
    }
    t = cls->get_super_class();
  }
  return false;
}

namespace {

/*
 * Walks `type` and the supertypes of it that Redex knows, over interfaces too
 * unless `superclasses_only`, and the null superclass of java.lang.Object.
 * Answers true if one satisfies `is_base`, false if none does and Redex knows
 * them all, and nullopt otherwise.
 */
template <typename IsBase>
std::optional<bool> is_instance_by_supertypes(const DexType* type,
                                              bool superclasses_only,
                                              const IsBase& is_base) {
  // Each type is visited once: interface hierarchies can share ancestors.
  UnorderedSet<const DexType*> visited{type};
  std::vector<const DexType*> work{type};
  bool known = true;
  while (!work.empty()) {
    const auto* t = work.back();
    work.pop_back();
    if (is_base(t)) {
      return true;
    }
    if (t == nullptr) {
      // The superclass of java.lang.Object: an instance of nothing else.
      continue;
    }
    const auto* cls = type_class(t);
    if (cls == nullptr) {
      known = false;
      continue;
    }
    auto visit = [&](const DexType* super) {
      if (visited.insert(super).second) {
        work.push_back(super);
      }
    };
    visit(cls->get_super_class());
    if (!superclasses_only) {
      for (const auto* intf : *cls->get_interfaces()) {
        visit(intf);
      }
    }
  }
  return known ? std::optional<bool>(false) : std::nullopt;
}

} // namespace

std::optional<bool> is_instance_of_if_known(const DexType* type,
                                            const DexType* base_type) {
  if (type == base_type) {
    return true;
  }
  if (type != nullptr && is_array(type)) {
    if (base_type == nullptr) {
      return false;
    }
    // Arrays compare by rank and innermost element type, which are looked up,
    // not created: creating types would make the set of existing types depend
    // on the order in which parallel passes query.
    auto level = get_array_level(type);
    auto base_level = get_array_level(base_type);
    if (level > base_level) {
      return is_array_supertype(base_type->str().substr(base_level));
    }
    if (level < base_level) {
      return false;
    }
    const auto* element = get_array_element_type(type);
    const auto* base_element = get_array_element_type(base_type);
    if (element == nullptr) {
      return std::nullopt;
    }
    if (base_element == nullptr) {
      // A dex file can name an array type without its element type. No class
      // names that type as a supertype, so the answer is the same as for a
      // named type without a class, whether or not some other code names it.
      return is_primitive(element) ? std::optional<bool>(false)
                                   : is_instance_by_supertypes(
                                         element, /* superclasses_only */ false,
                                         [](const DexType*) { return false; });
    }
    if (is_primitive(element) || is_primitive(base_element)) {
      return element == base_element;
    }
    return is_instance_of_if_known(element, base_element);
  }
  if (base_type != nullptr && is_array(base_type)) {
    // Only an array is an array.
    return false;
  }
  // An interface extends only interfaces and Object, so the superclass chain
  // alone decides whether a class is an instance of a class other than Object.
  const auto* base_cls = type_class(base_type);
  bool superclasses_only = base_cls != nullptr && !is_interface(base_cls) &&
                           base_type != type::java_lang_Object();
  return is_instance_by_supertypes(
      type, superclasses_only,
      [base_type](const DexType* t) { return t == base_type; });
}

/*
 * Returns true if the type is a kotlin function interface.
 * https://github.com/JetBrains/kotlin/blob/v2.2.0/libraries/stdlib/jvm/runtime/kotlin/jvm/functions/Functions.kt
 * https://github.com/JetBrains/kotlin/blob/v2.2.0/libraries/stdlib/jvm/runtime/kotlin/jvm/functions/FunctionN.kt
 */
bool is_kotlin_function_interface(const DexType* type) {
  auto name = type->get_name()->str();
  std::string_view prefix{"Lkotlin/jvm/functions/Function"};
  if (!name.starts_with(prefix)) {
    return false;
  }
  auto suffix = name.substr(prefix.length());
  const auto ends_with_semicolon = suffix.ends_with(";");
  redex_assert(ends_with_semicolon);
  suffix = suffix.substr(0, suffix.length() - 1);
  return !suffix.empty() &&
         // FunctionN, for lambdas with more than 22 arguments
         (suffix == "N" ||
          // Check numbers but don't check `Function{0..22}`, to leave some room
          // for future kotlinc internal changes.
          contains_digits_only(suffix));
}

bool is_kotlin_lambda(const DexClass* cls) {
  return KotlinLambdaAnalyzer::for_class(cls).has_value();
}

bool is_kotlin_class(DexClass* cls) {
  const auto* src_string = cls->get_source_file();
  return (src_string != nullptr) && src_string->str().ends_with(".kt");
}

bool is_kotlin_internal_type(const DexType* type) {
  return type == type::kotlin_jvm_internal_Lambda() ||
         type == type::kotlin_coroutines_jvm_internal_ContinuationImpl() ||
         type ==
             type::kotlin_coroutines_jvm_internal_RestrictedSuspendLambda() ||
         type == type::kotlin_coroutines_jvm_internal_SuspendLambda();
}

bool is_min_sdk_acceptable_impl(const DexType* source_type,
                                const DexType* cur_type,
                                const DexType* target_type,
                                const api::AndroidSDK& api,
                                Lazy<std::ostringstream>& msg) {
  // Adapted check_cast algorithm.
  if (cur_type == target_type) {
    return true;
  }

  auto* const cls = type_class(cur_type);
  if (cls == nullptr) {
    return false;
  }

  bool is_external = cls->is_external();
  if (is_external && !api.has_type(cur_type)) {
    *msg << "Filtering " << show(source_type) << " -> " << show(target_type)
         << " because " << show(cur_type) << " is not available in min-sdk";
    return false;
  }

  if (is_min_sdk_acceptable_impl(source_type, cls->get_super_class(),
                                 target_type, api, msg)) {
    if (is_external && api.get_framework_classes().at(cur_type).super_cls !=
                           cls->get_super_class()) {
      *msg << "Filtering " << show(source_type) << " -> " << show(target_type)
           << " because " << show(cur_type) << "'s superclass is "
           << show(api.get_framework_classes().at(cur_type).super_cls)
           << " in min-sdk but " << show(cls->get_super_class()) << " now.";
      return false;
    }
    return true;
  }

  auto* intfs = cls->get_interfaces();
  for (auto* intf : *intfs) {
    if (is_min_sdk_acceptable_impl(source_type, intf, target_type, api, msg)) {
      // This walk does not use the interfaces that `api` records.
      return true;
    }
  }

  return false;
}

bool is_min_sdk_acceptable_sdk_chain(const DexType* cur_type,
                                     const DexType* target_type,
                                     const api::AndroidSDK& api) {
  // Adapted check_cast algorithm.
  if (cur_type == target_type) {
    return true;
  }

  auto* const cls = type_class(cur_type);
  if (cls == nullptr) {
    return false;
  }

  bool is_external = cls->is_external();
  if (is_external && !api.has_type(cur_type)) {
    return false;
  }

  auto* superclass = cls->get_super_class();
  if (is_external) {
    superclass = api.get_framework_classes().at(cur_type).super_cls;
  }
  if (superclass == nullptr) {
    return false;
  }

  return is_min_sdk_acceptable_sdk_chain(superclass, target_type, api);
  // No support for interfaces.
}

namespace {

bool is_subtype_at_min_sdk(const DexType* type,
                           const DexType* target,
                           const api::AndroidSDK& api,
                           UnorderedSet<const DexType*>& visited) {
  if (type == target) {
    return true;
  }
  if (!visited.insert(type).second) {
    return false;
  }
  auto is_subtype = [&](const DexType* supertype) {
    return is_subtype_at_min_sdk(supertype, target, api, visited);
  };

  // The min SDK's description of a framework class decides its superclass
  // and interfaces, also for classes that were removed or changed later.
  const auto& framework_classes = api.get_framework_classes();
  auto it = framework_classes.find(type);
  if (it != framework_classes.end()) {
    const auto& framework_cls = it->second;
    return is_subtype(framework_cls.super_cls) ||
           std::ranges::any_of(framework_cls.interfaces, is_subtype);
  }

  auto* cls = type_class(type);
  if (cls == nullptr || cls->is_external()) {
    return false;
  }
  auto* super_cls = cls->get_super_class();
  return (super_cls != nullptr && is_subtype(super_cls)) ||
         std::ranges::any_of(*cls->get_interfaces(), is_subtype);
}

} // namespace

bool is_subtype_at_min_sdk(const DexType* type,
                           const DexType* target,
                           const api::AndroidSDK& api) {
  UnorderedSet<const DexType*> visited;
  return is_subtype_at_min_sdk(type, target, api, visited);
}

// Ensure that the relationship is available in the MinSdk. Assumes a type
// cast would succeed in the current SDK representation.
bool is_min_sdk_acceptable(const DexType* source_type,
                           const DexType* target_type,
                           const api::AndroidSDK& api) {
  // At the target's rank, the components of a source of higher rank are
  // arrays, and every array is an Object, a Cloneable and a Serializable at
  // every API level: these three are in every SDK, so the refusal below of
  // external types that the minimum SDK lacks does not apply to them. Between
  // arrays of the same rank, this is about their element types. Types are only
  // looked up: creating them would make the set of existing types depend on the
  // order of queries.
  auto source_level = type::get_array_level(source_type);
  auto target_level = type::get_array_level(target_type);
  if (source_level > target_level) {
    return type::is_array_supertype(target_type->str().substr(target_level));
  }
  if (source_level > 0) {
    if (source_level < target_level) {
      return false;
    }
    source_type = type::get_array_element_type(source_type);
    target_type = type::get_array_element_type(target_type);
  }

  // Early cutout: always accept target-type = Object, also for an element
  // type the input never names.
  if (target_type == type::java_lang_Object()) {
    return true;
  }
  if (source_type == nullptr || target_type == nullptr) {
    return false;
  }

  auto* cls = type_class(target_type);
  if (cls == nullptr || (cls->is_external() && !api.has_type(target_type))) {
    // The Android verifier used to have a limitation around filled-new-array
    // instructions that caused hard verification failures when the verifier
    // couldn't establish the type correctness at verification time. The
    // ReduceArrayLiteralsPass introduces check-casts instructions to deal with
    // this, and we need to make that such casts to external types are retained.
    // This issue is only fixed in Android 14, min-sdk 34, see
    // https://android-review.googlesource.com/c/platform/art/+/2438373 .
    return false;
  }

  Lazy<std::ostringstream> impl_msg{
      []() { return std::make_unique<std::ostringstream>(); }};

  // This checks whether the current hierarchy is accepted at MinSDK.
  if (is_min_sdk_acceptable_impl(source_type, source_type, target_type, api,
                                 impl_msg)) {
    return true;
  }

  // There are common cases around exceptions where the hierarchy changed.
  // Attempt to walk along the superclass chain.
  if (!is_interface(type_class(source_type)) &&
      !is_interface(type_class(target_type))) {
    if (is_min_sdk_acceptable_sdk_chain(source_type, target_type, api)) {
      TRACE(RMRCC, 1, "%s -> %s accepted with MinSDK superclass chain",
            SHOW(source_type), SHOW(target_type));
      return true;
    }
  }

  redex_assert(impl_msg);
  TRACE(RMRCC, 1, "%s", impl_msg->str().c_str());

  return false;
}

}; // namespace type
