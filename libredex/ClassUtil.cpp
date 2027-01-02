/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ClassUtil.h"
#include "Debug.h"
#include "DexAsm.h"
#include "IRCode.h"
#include "MethodUtil.h"
#include "ReachableClasses.h"
#include "Resolver.h"
#include "Show.h"
#include "TypeUtil.h"
#include "Walkers.h"

namespace {
bool contains_digits_only(std::string_view str) {
  return std::all_of(str.begin(), str.end(),
                     [](unsigned char c) { return std::isdigit(c); });
}
} // namespace

namespace klass {

Serdes get_serdes(const DexClass* cls) {
  std::string name = cls->get_name()->str_copy();
  name.pop_back();
  std::string flatbuf_name = name;
  std::replace(flatbuf_name.begin(), flatbuf_name.end(), '$', '_');

  std::string desername = name + "$Deserializer;";
  const DexType* deser = DexType::get_type(desername);

  std::string flatbuf_desername = flatbuf_name + "Deserializer;";
  const DexType* flatbuf_deser = DexType::get_type(flatbuf_desername);

  std::string sername = name + "$Serializer;";
  const DexType* ser = DexType::get_type(sername);

  std::string flatbuf_sername = flatbuf_name + "Serializer;";
  const DexType* flatbuf_ser = DexType::get_type(flatbuf_sername);

  return Serdes(deser, flatbuf_deser, ser, flatbuf_ser);
}

DexMethod* get_or_create_clinit(DexClass* cls, bool need_cfg) {
  using namespace dex_asm;

  DexMethod* clinit = cls->get_clinit();

  if (clinit != nullptr) {
    return clinit;
  }

  const auto* clinit_name = DexString::make_string("<clinit>");
  auto* clinit_proto =
      DexProto::make_proto(type::_void(), DexTypeList::make_type_list({}));

  // clinit does not exist, create one
  clinit =
      DexMethod::make_method(cls->get_type(), clinit_name, clinit_proto)
          ->make_concrete(ACC_PUBLIC | ACC_STATIC | ACC_CONSTRUCTOR, false);

  clinit->set_deobfuscated_name(show_deobfuscated(clinit));

  auto ir_code = std::make_unique<IRCode>(clinit, 1);
  ir_code->push_back(dasm(OPCODE_RETURN_VOID));
  clinit->set_code(std::move(ir_code));
  if (need_cfg) {
    clinit->get_code()->build_cfg();
  }
  cls->add_method(clinit);
  return clinit;
}

bool has_hierarchy_in_scope(DexClass* cls) {
  const DexType* super = nullptr;
  const DexClass* super_cls = cls;
  while (super_cls != nullptr) {
    super = super_cls->get_super_class();
    super_cls = type_class_internal(super);
  }
  return super == type::java_lang_Object();
}

bool add_supertypes(const DexClass* cls,
                    UnorderedSet<const DexType*>* supertypes) {
  bool defined = true;
  std::vector<const DexClass*> work{cls};
  // Separate from `supertypes`, which may hold types from earlier calls whose
  // own supertypes this call must still check.
  UnorderedSet<const DexType*> visited;
  auto visit = [&](const DexType* type) {
    if (!visited.insert(type).second) {
      return;
    }
    supertypes->insert(type);
    const auto* type_cls = type_class(type);
    if (type_cls == nullptr) {
      defined = false;
    } else {
      work.push_back(type_cls);
    }
  };
  while (!work.empty()) {
    const auto* current = work.back();
    work.pop_back();
    if (current->get_super_class() != nullptr) {
      visit(current->get_super_class());
    }
    for (const auto* intf : *current->get_interfaces()) {
      visit(intf);
    }
  }
  return defined;
}

MissingInheritance::MissingInheritance(const Scope& scope) {
  // Each non-abstract class whose hierarchy the input does not define, with its
  // own type and supertypes.
  InsertOnlyConcurrentMap<const DexClass*, UnorderedSet<const DexType*>>
      missing;
  walk::parallel::classes(scope, [&](const DexClass* cls) {
    if (is_interface(cls) || is_abstract(cls)) {
      return;
    }
    UnorderedSet<const DexType*> types{cls->get_type()};
    if (!add_supertypes(cls, &types)) {
      missing.emplace(cls, std::move(types));
    }
  });
  for (const auto& [cls, types] : UnorderedIterable(missing)) {
    for (const auto* type : UnorderedIterable(types)) {
      m_missing_classes[type].push_back(cls);
    }
  }
}

bool MissingInheritance::may_run_missing_method(const DexMethodRef* ref) const {
  auto it = m_missing_classes.find(ref->get_class());
  if (it == m_missing_classes.end()) {
    return false;
  }
  return *m_runs_missing_method
              .get_or_create_and_assert_equal(
                  ref,
                  [&](const DexMethodRef*) {
                    return std::any_of(
                        it->second.begin(), it->second.end(),
                        [ref](const DexClass* cls) {
                          return resolve_virtual(cls, ref->get_name(),
                                                 ref->get_proto()) == nullptr;
                        });
                  })
              .first;
}

bool may_be_instantiated_at_runtime(const DexClass* intf) {
  always_assert(is_interface(intf));
  if (is_annotation(intf) || root(intf) || !can_rename(intf)) {
    return true;
  }
  return std::any_of(intf->get_vmethods().begin(), intf->get_vmethods().end(),
                     [](const DexMethod* method) {
                       return method::may_have_runtime_implementations(method);
                     });
}

bool maybe_d8_desugared_anonymous_class(const DexClass* cls) {
  static constexpr std::array<std::string_view, 2> patterns = {
      // https://r8.googlesource.com/r8/+/refs/tags/3.1.34/src/main/java/com/android/tools/r8/synthesis/SyntheticNaming.java#140
      "$$ExternalSyntheticLambda",
      // Desugared lambda classes from older versions of D8.
      "$$Lambda$",
  };
  const std::string_view name = cls->get_deobfuscated_name_or_empty();
  if (name.empty()) {
    return false;
  }
  redex_assert(name.back() == ';');
  const std::string_view name_without_semicolon =
      name.substr(0, name.size() - 1);
  return std::any_of(
      patterns.begin(), patterns.end(),
      [&name_without_semicolon](std::string_view pattern) {
        const auto pattern_begin_pos = name_without_semicolon.rfind(pattern);
        if (pattern_begin_pos == std::string::npos) {
          return false;
        }
        const auto pattern_end_pos = pattern_begin_pos + pattern.size();
        if (pattern_end_pos >= name_without_semicolon.size()) {
          return false;
        }
        const auto pattern_suffix =
            name_without_semicolon.substr(pattern_end_pos);
        return contains_digits_only(pattern_suffix);
      });
}

bool maybe_non_d8_desugared_anonymous_class(const DexClass* cls) {
  const std::string_view name = cls->get_deobfuscated_name_or_empty();
  if (name.empty()) {
    return false;
  }
  redex_assert(name.back() == ';');
  const std::string_view name_without_semicolon =
      name.substr(0, name.size() - 1);
  auto pos = name_without_semicolon.rfind('$');
  if (pos == std::string::npos) {
    return false;
  }
  pos++;
  return pos < name_without_semicolon.size() &&
         contains_digits_only(name_without_semicolon.substr(pos));
}

bool maybe_anonymous_class(const DexClass* cls) {
  return maybe_d8_desugared_anonymous_class(cls) ||
         maybe_non_d8_desugared_anonymous_class(cls);
}
}; // namespace klass
