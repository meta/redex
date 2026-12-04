/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "FbjniMarker.h"

#include "Debug.h"
#include "DexMemberRefs.h"
#include "DexUtil.h"
#include "JavaParserUtil.h"
#include "Resolver.h"
#include "Show.h"
#include "TypeUtil.h"

#include <algorithm>
#include <fstream>
#include <iterator>
#include <json/reader.h>
#include <json/value.h>

template <class DexMember>
static void mark_member_reachable_by_native(DexMember* member) {
  member->rstate.set_root(keep_reason::NATIVE);
}

static void mark_class_reachable_by_native(const DexType* dtype) {
  auto* dclass = type_class_internal(dtype);
  always_assert_log(dclass != nullptr, "Could not resolve type %s",
                    show(dtype).c_str());

  mark_member_reachable_by_native(dclass);
}

static std::string show_sorted(std::vector<const DexType*> dtypes) {
  std::sort(dtypes.begin(), dtypes.end(), compare_dextypes);
  std::string names;
  for (const auto* dtype : dtypes) {
    names += (names.empty() ? "" : ", ") + show(dtype);
  }
  return names;
}

DexType* FbjniMarker::process_class_path(const std::string& class_path) {
  std::string class_name = java_names::external_to_internal(class_path);

  auto* type = DexType::get_type(class_name);
  always_assert_log(type != nullptr, "Could not resolve type %s",
                    class_path.c_str());

  // keep declared type
  types.insert(type);

  mark_class_reachable_by_native(type);
  return type;
}

DexField* FbjniMarker::process_field(DexType* type,
                                     const std::string& field_str) {
  auto field_tokens = java_declarations::parse_field_declaration(field_str);

  auto field_tokens_internal = dex_member_refs::FieldDescriptorTokens();
  field_tokens_internal.cls = type->str();
  field_tokens_internal.name = field_tokens.name;
  // FieldDescriptorTokens contains string_views only.
  std::string internal_type = to_internal_type(field_tokens.type);
  field_tokens_internal.type = internal_type;

  auto* field_ref = DexField::get_field(field_tokens_internal);
  always_assert_log(field_ref != nullptr, "Could not resolve field %s",
                    field_str.c_str());

  auto* field = field_ref->as_def();
  always_assert_log(field != nullptr, "Field %s is not a definition",
                    field_str.c_str());

  mark_member_reachable_by_native(field);
  return field;
}

DexMethod* FbjniMarker::process_method(DexType* type,
                                       const std::string& method_str) {
  auto method_tokens = java_declarations::parse_method_declaration(method_str);
  if (method_tokens.rtype.empty()) {
    // is constructor
    method_tokens.rtype = "void";
    method_tokens.name = "<init>";
  }

  auto method_tokens_internal = dex_member_refs::MethodDescriptorTokens();
  method_tokens_internal.cls = type->str();
  method_tokens_internal.name = method_tokens.name;
  // MethodDescriptorTokens contains string_views only.
  auto internal_type = to_internal_type(method_tokens.rtype);
  method_tokens_internal.rtype = internal_type;

  // Convert all arg types to internal form inside a lambda so the mutable
  // string storage is fully built before any string_views are taken from it.
  const auto internal_arg_types = [&]() {
    std::vector<std::string> store;
    store.reserve(method_tokens.args.size());
    for (const auto& str : method_tokens.args) {
      store.emplace_back(to_internal_type(str));
    }
    return store;
  }();
  // MethodDescriptorTokens contains string_views only — safe now because
  // internal_arg_types is const and will not reallocate.
  method_tokens_internal.args.reserve(internal_arg_types.size());
  for (const auto& s : internal_arg_types) {
    method_tokens_internal.args.emplace_back(s);
  }

  auto* method_ref = DexMethod::get_method(method_tokens_internal);
  always_assert_log(method_ref != nullptr, "Could not resolve method: %s",
                    method_str.c_str());

  auto* method = method_ref->as_def();
  always_assert_log(method != nullptr, "Method %s is not a definition",
                    method_str.c_str());

  mark_member_reachable_by_native(method);
  return method;
}

DexType* FbjniMarker::process_exception(const std::string& class_path) {
  auto* type = process_class_path(class_path);

  // Find the (String) constructor where JNI finds it (see FbjniMarker.h).
  // Redex never deletes a framework constructor, so only one of the program
  // needs keeping.
  auto* ctor = resolve_method(
      type_class(type), DexString::make_string("<init>"),
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list(
                                              {type::java_lang_String()})),
      MethodSearch::Static);
  if (ctor != nullptr && !ctor->is_external()) {
    mark_member_reachable_by_native(ctor);
    // With relaxed_keep_class_members, RemoveUnreachablePass keeps a rooted
    // constructor only while its class is dynamically referenced, and nothing
    // references a superclass that way. Mark the class referenced by string,
    // as the rule for the superclasses of Serializable classes does.
    type_class(ctor->get_class())->rstate.referenced_by_string();
  }
  return type;
}

std::string FbjniMarker::to_internal_type(std::string_view str) {
  auto array_level = std::count(str.begin(), str.end(), '[');
  std::string array_name(array_level, '[');

  auto type_str = array_level > 0 ? str.substr(0, str.find('[')) : str;
  if (java_names::primitive_name_to_desc(type_str)) {
    // is primitive type
    auto internal_name = java_names::external_to_internal(type_str);
    return array_name + internal_name;
  } else {
    // not primitive, try fully-qualify name first
    if (unordered_any_of(types, [&](const DexType* dtype) {
          return dtype->str() == type_str;
        })) {
      return array_name + type_str;
    }

    // try to match simple name (more common). Like a Java compiler, reject a
    // simple name that two listed types share instead of picking one.
    std::vector<const DexType*> matches;
    unordered_copy_if(types, std::back_inserter(matches),
                      [&](const DexType* dtype) {
                        return type::get_simple_name(dtype) == type_str;
                      });
    // error: No matching type
    always_assert_log(!matches.empty(), "Cannot resolve type %s", SHOW(str));
    always_assert_log(matches.size() == 1,
                      "Type %s is ambiguous: it is the simple name of %s",
                      SHOW(str), show_sorted(matches).c_str());
    return array_name + matches.front()->str();
  }
}

void mark_native_classes_from_fbjni_configs(
    const std::vector<std::string>& json_files) {
  FbjniMarker marker = FbjniMarker();

  for (const std::string& json_file : json_files) {
    std::ifstream config_stream(json_file);
    if (!config_stream) {
      fprintf(stderr, "error: cannot find file: %s\n", json_file.c_str());
      exit(EXIT_FAILURE);
    }
    Json::Value json;
    config_stream >> json;
    for (Json::Value::ArrayIndex i = 0; i < json.size(); i++) {
      auto* type = marker.process_class_path(json[i]["class_path"].asString());

      Json::Value& fields = json[i]["fields"];
      for (Json::Value::ArrayIndex j = 0; j < fields.size(); j++) {
        marker.process_field(type, fields[j].asString());
      }

      Json::Value& methods = json[i]["methods"];
      for (Json::Value::ArrayIndex j = 0; j < methods.size(); j++) {
        marker.process_method(type, methods[j].asString());
      }

      Json::Value& exceptions = json[i]["exceptions"];
      for (Json::Value::ArrayIndex j = 0; j < exceptions.size(); j++) {
        marker.process_exception(exceptions[j].asString());
      }
    }
  }
}
