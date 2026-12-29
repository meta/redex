/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "ProguardConfiguration.h"

#include <algorithm>
#include <boost/functional/hash.hpp>

#include "Debug.h"
#include "ProguardConditional.h"

namespace keep_rules {

namespace {

std::string show_access(const DexAccessFlags access, bool isMethod) {
  switch (access) {
  case ACC_PUBLIC:
    return "public";
  case ACC_PRIVATE:
    return "private";
  case ACC_PROTECTED:
    return "protected";
  case ACC_STATIC:
    return "static";
  case ACC_FINAL:
    return "final";
  case ACC_INTERFACE:
    return "interface";
  case ACC_SYNCHRONIZED:
    return "synchronized";
  case ACC_VOLATILE: // or ACC_BRIDGE
    return isMethod ? "bridge" : "volatile";
  case ACC_TRANSIENT: // or ACC_VARARGS
    return isMethod ? "varargs" : "transient";
  case ACC_NATIVE:
    return "native";
  case ACC_ABSTRACT:
    return "abstract";
  case ACC_STRICT:
    return "strict";
  case ACC_SYNTHETIC:
    return "synthetic";
  case ACC_ANNOTATION:
    return "@interface";
  case ACC_ENUM:
    return "enum";
  default:
    return "";
  }
}

std::string show_access_flags(const DexAccessFlags flags,
                              const DexAccessFlags negated_flags,
                              bool isMethod) {
  std::ostringstream ss;
  for (int offset = 0; offset < 32; offset++) {
    const DexAccessFlags access = static_cast<DexAccessFlags>(1 << offset);
    if ((flags & access) == 0) {
      continue;
    }
    // No '@' here: `show_access` returns "interface" for ACC_INTERFACE and
    // "@interface" for ACC_ANNOTATION, which are different kinds of rule.
    // Prefixing the interface flag turned "interface Foo" into
    // "@interface Foo", which matches annotations instead.
    ss << show_access(access, isMethod) << " ";
  }
  for (int offset = 0; offset < 32; offset++) {
    const DexAccessFlags access = static_cast<DexAccessFlags>(1 << offset);
    if ((negated_flags & access) == 0) {
      continue;
    }
    ss << "!";
    ss << show_access(access, isMethod) << " ";
  }
  return ss.str();
}

void show_member(std::ostream& text,
                 const MemberSpecification& member,
                 bool is_method) {
  if (!member.annotationType.empty()) {
    text << "@" << member.annotationType << " ";
  }
  text << show_access_flags(member.requiredSetAccessFlags,
                            member.requiredUnsetAccessFlags, is_method);
  auto name = member.name.empty() ? "*" : member.name;
  text << member.descriptor << " " << name << (is_method ? "()" : "")
       << member.return_value << "; ";
}
} // namespace

bool operator==(const MemberSpecification& lhs,
                const MemberSpecification& rhs) {
  return lhs.requiredSetAccessFlags == rhs.requiredSetAccessFlags &&
         lhs.requiredUnsetAccessFlags == rhs.requiredUnsetAccessFlags &&
         lhs.annotationType == rhs.annotationType && lhs.name == rhs.name &&
         lhs.descriptor == rhs.descriptor;
}

size_t hash_value(const MemberSpecification& spec) {
  size_t seed{0};
  boost::hash_combine(seed, spec.requiredSetAccessFlags);
  boost::hash_combine(seed, spec.requiredUnsetAccessFlags);
  boost::hash_combine(seed, spec.annotationType);
  boost::hash_combine(seed, spec.name);
  boost::hash_combine(seed, spec.descriptor);
  return seed;
}

bool operator==(const ClassSpecification& lhs, const ClassSpecification& rhs) {
  return lhs.classNames == rhs.classNames &&
         lhs.annotationType == rhs.annotationType &&
         lhs.extendsClassName == rhs.extendsClassName &&
         lhs.extendsAnnotationType == rhs.extendsAnnotationType &&
         lhs.setAccessFlags == rhs.setAccessFlags &&
         lhs.unsetAccessFlags == rhs.unsetAccessFlags &&
         lhs.fieldSpecifications == rhs.fieldSpecifications &&
         lhs.methodSpecifications == rhs.methodSpecifications;
}

size_t hash_value(const ClassSpecification& spec) {
  size_t seed{0};
  for (const auto& v : spec.classNames) {
    boost::hash_combine(seed, v.negated);
    boost::hash_combine(seed, v.name);
  }
  boost::hash_combine(seed, spec.annotationType);
  boost::hash_combine(seed, spec.extendsClassName);
  boost::hash_combine(seed, spec.extendsAnnotationType);
  boost::hash_combine(seed, spec.setAccessFlags);
  boost::hash_combine(seed, spec.unsetAccessFlags);
  boost::hash_combine(seed, spec.fieldSpecifications);
  boost::hash_combine(seed, spec.methodSpecifications);
  return seed;
}

bool operator==(const KeepSpec& lhs, const KeepSpec& rhs) {
  return lhs.includedescriptorclasses == rhs.includedescriptorclasses &&
         lhs.allowshrinking == rhs.allowshrinking &&
         lhs.allowoptimization == rhs.allowoptimization &&
         lhs.allowobfuscation == rhs.allowobfuscation &&
         lhs.class_spec == rhs.class_spec;
}

ConditionalKeepSpec::ConditionalKeepSpec(ClassSpecification condition,
                                         std::unique_ptr<KeepSpec> consequent)
    : if_spec(std::move(condition)), keep_spec(std::move(consequent)) {
  always_assert(keep_spec != nullptr);
  m_compiled_condition =
      std::make_unique<conditional::CompiledCondition>(if_spec);
  m_compiled_keep = std::make_unique<conditional::CompiledKeepTemplate>(
      *keep_spec, m_compiled_condition->capture_count());
}
const conditional::CompiledCondition& ConditionalKeepSpec::condition() const {
  return *m_compiled_condition;
}
const conditional::CompiledKeepTemplate& ConditionalKeepSpec::keep_template()
    const {
  return *m_compiled_keep;
}
ConditionalKeepSpec::~ConditionalKeepSpec() = default;
ConditionalKeepSpec::ConditionalKeepSpec(ConditionalKeepSpec&&) noexcept =
    default;
ConditionalKeepSpec& ConditionalKeepSpec::operator=(
    ConditionalKeepSpec&&) noexcept = default;

namespace {
bool member_orders_equal(const ClassSpecification& lhs,
                         const ClassSpecification& rhs) {
  auto same_order = [](const MemberSpecification& l,
                       const MemberSpecification& r) {
    return l.order == r.order;
  };
  const auto& lf = lhs.fieldSpecifications;
  const auto& rf = rhs.fieldSpecifications;
  const auto& lm = lhs.methodSpecifications;
  const auto& rm = rhs.methodSpecifications;
  return std::equal(lf.begin(), lf.end(), rf.begin(), rf.end(), same_order) &&
         std::equal(lm.begin(), lm.end(), rm.begin(), rm.end(), same_order);
}
} // namespace

bool resolved_keep_effect_equal(const KeepSpec& lhs, const KeepSpec& rhs) {
  return lhs == rhs && lhs.mark_classes == rhs.mark_classes &&
         lhs.mark_conditionally == rhs.mark_conditionally;
}

size_t hash_resolved_keep_effect(const KeepSpec& spec) {
  size_t seed = hash_value(spec);
  boost::hash_combine(seed, spec.mark_classes);
  boost::hash_combine(seed, spec.mark_conditionally);
  return seed;
}

bool conditional_rule_identity_equal(const ConditionalKeepSpec& lhs,
                                     const ConditionalKeepSpec& rhs) {
  return lhs.if_spec == rhs.if_spec &&
         resolved_keep_effect_equal(*lhs.keep_spec, *rhs.keep_spec) &&
         member_orders_equal(lhs.if_spec, rhs.if_spec) &&
         member_orders_equal(lhs.keep_spec->class_spec,
                             rhs.keep_spec->class_spec);
}

std::ostream& operator<<(std::ostream& oss, const AssumeReturnValue& asr) {
  switch (asr.value_type) {
  case AssumeReturnValue::ValueType::ValueNone:
    break;
  case AssumeReturnValue::ValueType::ValueBool:
    oss << " return " << (asr.value.v == 0 ? "false" : "true");
    break;
  case AssumeReturnValue::ValueType::ValueNull:
    oss << " return null";
    break;
  }
  return oss;
}

std::ostream& operator<<(std::ostream& text,
                         const ClassSpecification& class_spec) {
  if (!(class_spec.annotationType.empty())) {
    text << "@" << class_spec.annotationType << " ";
  }
  text << show_access_flags(class_spec.setAccessFlags,
                            class_spec.unsetAccessFlags, false);
  // `show_access_flags` above already emits the kind for a rule that names one
  // - "enum", "@interface". A rule that names none is a plain class rule, and
  // has to say so: written as nested ifs, this printed a kind only for a rule
  // that was annotation and enum at once, so "-keep class Foo" round-tripped
  // to "-keep Foo", which ProGuard does not accept back.
  if (!is_annotation(class_spec.setAccessFlags) &&
      !is_enum(class_spec.setAccessFlags) &&
      !is_interface(class_spec.setAccessFlags)) {
    text << "class ";
  }
  for (std::size_t i = 0; i < class_spec.classNames.size(); i++) {
    text << (class_spec.classNames[i].negated ? "!" : "")
         << class_spec.classNames[i].name;
    text << (i == class_spec.classNames.size() - 1 ? " " : ", ");
  }
  if (!class_spec.extendsClassName.empty()) {
    text << "extends ";
    if (!(class_spec.extendsAnnotationType.empty())) {
      text << "@" << class_spec.extendsAnnotationType << " ";
    }
    text << class_spec.extendsClassName << " ";
  }
  if (!class_spec.fieldSpecifications.empty() ||
      !class_spec.methodSpecifications.empty()) {
    std::vector<std::pair<const MemberSpecification*, bool>> members;
    members.reserve(class_spec.fieldSpecifications.size() +
                    class_spec.methodSpecifications.size());
    for (const auto& field : class_spec.fieldSpecifications) {
      members.emplace_back(&field, false);
    }
    for (const auto& method : class_spec.methodSpecifications) {
      members.emplace_back(&method, true);
    }
    std::stable_sort(members.begin(), members.end(),
                     [](const auto& lhs, const auto& rhs) {
                       const auto& a = lhs.first->order;
                       const auto& b = rhs.first->order;
                       return a && (!b || *a < *b);
                     });
    text << "{ ";
    for (const auto& [member, is_method] : members) {
      show_member(text, *member, is_method);
    }
    text << "}";
  }
  return text;
}

std::ostream& operator<<(std::ostream& text, const KeepSpec& keep_rule) {
  return text << keep_rule.class_spec;
}

size_t hash_value(const KeepSpec& spec) {
  size_t seed{0};
  boost::hash_combine(seed, spec.includedescriptorclasses);
  boost::hash_combine(seed, spec.allowshrinking);
  boost::hash_combine(seed, spec.allowoptimization);
  boost::hash_combine(seed, spec.allowobfuscation);
  boost::hash_combine(seed, spec.class_spec);
  return seed;
}

void KeepSpecSet::erase_if(const std::function<bool(const KeepSpec&)>& pred) {
  // `pred` may count what it removes, so it runs exactly once per rule.
  UnorderedSet<const KeepSpec*> erased;
  m_ordered.erase(std::remove_if(m_ordered.begin(),
                                 m_ordered.end(),
                                 [&](const KeepSpec* ks) {
                                   if (pred(*ks)) {
                                     erased.emplace(ks);
                                     return true;
                                   }
                                   return false;
                                 }),
                  m_ordered.end());
  m_owned.erase(std::remove_if(m_owned.begin(),
                               m_owned.end(),
                               [&](const std::unique_ptr<KeepSpec>& ks) {
                                 return erased.count(ks.get()) != 0;
                               }),
                m_owned.end());
}

} // namespace keep_rules
