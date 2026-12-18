/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <array>
#include <boost/regex.hpp>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>

#include "ClassHierarchy.h"
#include "Debug.h"
#include "DeterministicContainers.h"
#include "DexAnnotation.h"
#include "DexUtil.h"
#include "ProguardConditional.h"
#include "ProguardMatcher.h"
#include "ProguardPrintConfiguration.h"
#include "ProguardRegex.h"
#include "ReachableClasses.h"
#include "RedexContext.h"
#include "Show.h"
#include "StringBuilder.h"
#include "Timer.h"
#include "Trace.h"
#include "TypeUtil.h"
#include "WorkQueue.h"

using namespace keep_rules;

namespace {

using RegexMap = UnorderedMap<std::string, boost::regex>;

using MatchingStringsCache =
    ConcurrentMap<std::string, InsertOnlyConcurrentMap<const DexString*, bool>>;

struct RegexWithCache {
  std::unique_ptr<boost::regex> regex;
  InsertOnlyConcurrentMap<const DexString*, bool>* cache;
  explicit operator bool() const { return !!regex; }
  bool match(const DexString* s) const {
    return boost::regex_match(s->c_str(), *regex);
  }
};

RegexWithCache make_rx(const std::string& s,
                       MatchingStringsCache* cache,
                       bool convert = true) {
  if (s.empty()) {
    return {{}, nullptr};
  }
  auto wc = convert ? proguard_parser::convert_wildcard_type(s) : s;
  auto rx =
      std::make_unique<boost::regex>(proguard_parser::form_type_regex(wc));
  InsertOnlyConcurrentMap<const DexString*, bool>* c = nullptr;
  cache->update(wc, [&](const auto&, auto& value, bool) { c = &value; });
  return (RegexWithCache){std::move(rx), c};
}

std::vector<RegexWithCache> make_rxs(
    const std::vector<ClassSpecification::ClassNameSpec>& strs,
    MatchingStringsCache* cache) {
  std::vector<RegexWithCache> rxs;
  rxs.reserve(strs.size());
  for (const auto& str : strs) {
    rxs.push_back(make_rx(str.name, cache));
  }
  return rxs;
}

bool match_with_cache(const DexString* s, const RegexWithCache& rx_with_cache) {
  return *rx_with_cache.cache
              ->get_or_create_and_assert_equal(
                  s, [&](auto t) { return rx_with_cache.match(t); })
              .first;
}

const DexString* get_deobfuscated_name(const DexType* type) {
  auto* cls = type_class(type);
  if (cls == nullptr) {
    return type->get_name();
  }
  return &cls->get_deobfuscated_name();
}

bool match_annotation_rx(const DexClass* cls, const RegexWithCache& annorx) {
  const auto* annos = cls->get_anno_set();
  if (annos == nullptr) {
    return false;
  }
  for (const auto& anno : annos->get_annotations()) {
    if (match_with_cache(get_deobfuscated_name(anno->type()), annorx)) {
      return true;
    }
  }
  return false;
}

/**
 * Helper class that holds the conditions for a class-level match on a keep
 * rule.
 */
struct ClassMatcher {
  ClassMatcher(const KeepSpec& ks, MatchingStringsCache* cache)
      : setFlags_(ks.class_spec.setAccessFlags),
        unsetFlags_(ks.class_spec.unsetAccessFlags),
        m_class_names(ks.class_spec.classNames),
        m_cls(make_rxs(ks.class_spec.classNames, cache)),
        m_anno(make_rx(ks.class_spec.annotationType, cache, false)),
        m_extends(make_rx(ks.class_spec.extendsClassName, cache)),
        m_extends_anno(
            make_rx(ks.class_spec.extendsAnnotationType, cache, false)) {}

  bool match(const DexClass* cls) {
    for (size_t i = 0; i < m_class_names.size(); i++) {
      const auto& class_name = m_class_names[i];

      // Check for class name match `match_name` is really slow; let's
      // short-circuit it for wildcard-only matches.
      if (class_name.name != "*" && class_name.name != "**" &&
          !match_name(cls, i)) {
        continue;
      }

      if (class_name.negated) {
        return false;
      }

      // Check for access match
      if (!match_access(cls)) {
        return false;
      }
      // Check to see if an annotation guard needs to be matched.
      if (!match_annotation(cls)) {
        return false;
      }
      // Check to see if an extends clause needs to be matched.
      if (!match_extends(cls)) {
        return false;
      }
      return true;
    }
    return false;
  }

 private:
  bool match_name(const DexClass* cls, size_t index) const {
    always_assert(index < m_cls.size());
    return match_with_cache(&cls->get_deobfuscated_name(), m_cls[index]);
  }

  bool match_access(const DexClass* cls) const {
    return access_matches(setFlags_, unsetFlags_, cls->get_access());
  }

  bool match_annotation(const DexClass* cls) const {
    if (!m_anno) {
      return true;
    }
    return match_annotation_rx(cls, m_anno);
  }

  bool match_extends(const DexClass* cls) {
    if (!m_extends) {
      return true;
    }
    return search_extends_and_interfaces(cls);
  }

  bool type_and_annotation_match(const DexClass* cls) const {
    if (cls == nullptr) {
      return false;
    }
    if (cls->get_type() == type::java_lang_Object()) {
      return false;
    }
    // First check to see if an annotation type needs to be matched.
    if (m_extends_anno) {
      if (!match_annotation_rx(cls, m_extends_anno)) {
        return false;
      }
    }
    return match_with_cache(&cls->get_deobfuscated_name(), m_extends);
  }

  bool search_interfaces(const DexClass* cls) {
    const auto* interfaces = cls->get_interfaces();
    if (interfaces == nullptr) {
      return false;
    }
    for (const auto& impl : *interfaces) {
      auto* impl_class = type_class(impl);
      if (impl_class != nullptr) {
        if (type_and_annotation_match(impl_class) ||
            search_extends_and_interfaces(impl_class)) {
          return true;
        }
      }
    }
    return false;
  }

  bool search_extends_and_interfaces(const DexClass* cls) {
    auto cached_it = m_extends_result_cache.find(cls);
    if (cached_it != m_extends_result_cache.end()) {
      return cached_it->second;
    }
    auto result = search_extends_and_interfaces_nocache(cls);
    m_extends_result_cache.emplace(cls, result);
    return result;
  }

  bool search_extends_and_interfaces_nocache(const DexClass* cls) {
    always_assert(cls != nullptr);
    // Do any of the classes and interfaces above match?
    auto* super_type = cls->get_super_class();
    if ((super_type != nullptr) && super_type != type::java_lang_Object()) {
      auto* super_class = type_class(super_type);
      if (super_class != nullptr) {
        if (type_and_annotation_match(super_class) ||
            search_extends_and_interfaces(super_class)) {
          return true;
        }
      }
    }
    // Do any of the interfaces from here and up match?
    return search_interfaces(cls);
  }

  DexAccessFlags setFlags_;
  DexAccessFlags unsetFlags_;
  std::vector<ClassSpecification::ClassNameSpec> m_class_names;
  std::vector<RegexWithCache> m_cls;
  RegexWithCache m_anno;
  RegexWithCache m_extends;
  RegexWithCache m_extends_anno;

  UnorderedMap<const DexClass*, bool> m_extends_result_cache;
};

enum class RuleType {
  WHY_ARE_YOU_KEEPING,
  KEEP,
  ASSUME_NO_SIDE_EFFECTS,
  ASSUME_VALUES,
  KEEP_NATIVE,
};

bool rule_type_is_keep(RuleType rule_type) {
  switch (rule_type) {
  case RuleType::KEEP:
  case RuleType::KEEP_NATIVE:
    return true;
  case RuleType::ASSUME_NO_SIDE_EFFECTS:
  case RuleType::ASSUME_VALUES:
  case RuleType::WHY_ARE_YOU_KEEPING:
    return false;
  }
}

std::string to_string(RuleType rule_type) {
  switch (rule_type) {
  case RuleType::WHY_ARE_YOU_KEEPING:
    return "whyareyoukeeping";
  case RuleType::KEEP:
    return "classes and members";
  case RuleType::ASSUME_NO_SIDE_EFFECTS:
    return "assumenosideeffects";
  case RuleType::ASSUME_VALUES:
    return "assumevalues";
  case RuleType::KEEP_NATIVE:
    return "classes with native members";
  }
}

/*
 * Build a DAG of class -> subclass and implementors. This is fairly similar to
 * build_type_hierarchy and friends, but Proguard doesn't distinguish between
 * subclasses and interface implementors, so this function combines them
 * together.
 */
void build_extends_or_implements_hierarchy(const Scope& scope,
                                           ClassHierarchy* hierarchy) {
  for (const auto& cls : scope) {
    const auto* type = cls->get_type();
    // ensure an entry for the DexClass is created
    (*hierarchy)[type];
    const auto* super = cls->get_super_class();
    if (super != nullptr) {
      (*hierarchy)[super].insert(type);
    }
    for (const auto& impl : *cls->get_interfaces()) {
      (*hierarchy)[impl].insert(type);
    }
  }
}

/*
 * Keep rules are applied in parallel, one rule per thread, and a rule that
 * matches a class also writes the keep state of other classes: the fields and
 * methods of the class's superclasses, and the classes that
 * `includedescriptorclasses` names. `ReferencedState` packs its flags into
 * bit-fields, so two threads that write flags of the same class or member at
 * once can lose one of the writes. So every read or write of the keep state of
 * a class or of one of its members happens under that class's lock, and a
 * thread holds one such lock at a time.
 */
class ClassLocks {
 public:
  std::unique_lock<std::mutex> lock(const DexClass* cls) {
    return std::unique_lock<std::mutex>(
        m_locks[reinterpret_cast<uintptr_t>(cls) % LOCKS]);
  }

 private:
  // Classes are aligned by 8. Shard size should be (co-)prime for good
  // distribution.
  static constexpr size_t LOCKS = 1039u;
  std::array<std::mutex, LOCKS> m_locks;
};

struct ResolvedEffectHash {
  size_t operator()(const KeepSpec* spec) const {
    return hash_resolved_keep_effect(*spec);
  }
};
struct ResolvedEffectEqual {
  bool operator()(const KeepSpec* lhs, const KeepSpec* rhs) const {
    return resolved_keep_effect_equal(*lhs, *rhs);
  }
};

/*
 * This class contains the logic for matching against a single keep rule.
 */
class KeepRuleMatcher {
 public:
  KeepRuleMatcher(RuleType rule_type,
                  const KeepSpec& keep_rule,
                  RegexMap& regex_map,
                  ClassLocks& class_locks,
                  const KeepSpec* origin = nullptr,
                  const conditional::BoundMemberTypes* bound_types = nullptr)
      : m_rule_type(rule_type),
        m_keep_rule(keep_rule),
        m_origin((origin != nullptr) ? origin : &keep_rule),
        m_bound_types(bound_types),
        m_regex_map(regex_map),
        m_class_locks(class_locks) {}

  ~KeepRuleMatcher() {
    TRACE(PGR, 3, "%s matched %zu classes and %zu members",
          show_keep(m_keep_rule).c_str(), m_class_matches, m_member_matches);
  }

  void keep_processor(DexClass*);

  void mark_class_and_members_for_keep(DexClass* cls);

  bool any_method_matches(const DexClass* cls,
                          const MemberSpecification& method_keep,
                          const boost::regex& method_regex);

  // Check that each method keep matches at least one method in :cls.
  bool all_method_keeps_match(
      const std::vector<MemberSpecification>& method_keeps,
      const DexClass* cls);

  bool any_field_matches(const DexClass* cls,
                         const MemberSpecification& field_keep);

  // Check that each field keep matches at least one field in :cls.
  bool all_field_keeps_match(
      const std::vector<MemberSpecification>& field_keeps, const DexClass* cls);

  void process_whyareyoukeeping(DexClass* cls);

  bool process_mark_conditionally(const DexClass* cls);

  void process_assumenosideeffects(DexClass* cls);
  void process_assumevalues(DexClass* cls);

  template <class DexMember>
  void apply_rule(DexMember*);

  void keep_descriptor_classes();

  void apply_field_keeps(const DexClass* cls);

  void apply_method_keeps(const DexClass* cls);

  template <class Container>
  void keep_fields(const Container& fields,
                   const MemberSpecification& fieldSpecification,
                   const boost::regex& fieldname_regex);

  template <class Container>
  void keep_methods(const MemberSpecification& methodSpecification,
                    const Container& methods,
                    const boost::regex& method_regex);

  bool field_level_match(const MemberSpecification& fieldSpecification,
                         const DexField* field,
                         const boost::regex& fieldname_regex);

  bool method_level_match(const MemberSpecification& methodSpecification,
                          const DexMethod* method,
                          const boost::regex& method_regex);

  template <class DexMember>
  bool has_annotation(const DexMember* member,
                      const std::string& annotation) const;

  const boost::regex& register_matcher(const std::string& regex) const {
    auto it = m_regex_map.find(regex);
    if (it == m_regex_map.end()) {
      it = m_regex_map.emplace(regex, boost::regex{regex}).first;
    }
    return it->second;
  }

  bool is_unused() const {
    return m_class_matches == 0 && m_member_matches == 0;
  }

 private:
  void maybe_warn(const std::string& warning) {
    std::unique_lock<std::mutex> lock{m_warn_mutex};
    if (m_already_warned.count(warning) > 0) {
      return;
    }
    m_already_warned.emplace(warning);
    std::cerr << warning << '\n';
  }

  size_t m_member_matches{0};
  size_t m_class_matches{0};
  RuleType m_rule_type;
  const KeepSpec& m_keep_rule;
  const KeepSpec* m_origin;
  const conditional::BoundMemberTypes* m_bound_types;
  RegexMap& m_regex_map;
  ClassLocks& m_class_locks;
  // The classes that `includedescriptorclasses` names in the descriptors of
  // the members this rule kept, which `keep_descriptor_classes` keeps once the
  // lock of the members' class is released.
  std::vector<DexClass*> m_descriptor_classes;

  std::mutex m_warn_mutex;
  UnorderedSet<std::string> m_already_warned;
};

class ProguardMatcher {
 public:
  ProguardMatcher(const ProguardMap& pg_map,
                  const Scope& classes,
                  const Scope& external_classes)
      : m_pg_map(pg_map),
        m_classes(classes),
        m_external_classes(external_classes) {
    build_extends_or_implements_hierarchy(m_classes, &m_hierarchy);
    // We need to include external classes in the hierarchy because keep rules
    // may, for instance, forbid renaming of all classes that inherit from a
    // given external class.
    build_extends_or_implements_hierarchy(m_external_classes, &m_hierarchy);
  }

  void process_proguard_rules(const ProguardConfiguration& pg_config);
  void mark_all_annotation_classes_as_keep();

  void classify_rules(const KeepRuleMatcher& rule_matcher,
                      const RuleType& rule_type,
                      const KeepSpec* keep_rule);
  void process_keep(KeepSpecSet::iterator keep_rules_begin,
                    KeepSpecSet::iterator keep_rules_end,
                    RuleType rule_type,
                    bool process_external = false);
  template <typename Select>
  void apply_effects(
      const std::vector<std::unique_ptr<KeepSpec>>& effects,
      const Scope& scope,
      const Select& select,
      const KeepSpec* origin,
      const conditional::BoundMemberTypes* bound_types = nullptr);
  void apply_effects_to_names(
      const std::vector<std::unique_ptr<KeepSpec>>& effects,
      const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names,
      const std::vector<size_t>& groups,
      const KeepSpec* origin);
  void process_conditional_rules(const ProguardConfiguration& pg_config,
                                 std::vector<KeepSpec*>& main_keeps);

  DexClass* find_single_class(const std::string& descriptor) const;

  ProguardRuleRecorder steal_recorder() { return std::move(m_recorder); }

 private:
  const ProguardMap& m_pg_map;
  const Scope& m_classes;
  const Scope& m_external_classes;
  ClassHierarchy m_hierarchy;
  ProguardRuleRecorder m_recorder;
  UnorderedMap<const KeepSpec*, std::vector<const KeepSpec*>>
      m_conditional_origins;
  MatchingStringsCache m_matching_strings_cache;
};

void apply_assume_field_return_value(const MemberSpecification& field_spec,
                                     DexField* member) {
  auto field_val = field_spec.return_value;
  switch (field_val.value_type) {
  case keep_rules::AssumeReturnValue::ValueBool:
    always_assert(type::is_boolean(member->get_type()));
    g_redex->set_field_value(member, field_val);
    break;
  case keep_rules::AssumeReturnValue::ValueNull:
    // A primitive field cannot hold null; the rule gives it no value.
    if (type::is_object(member->get_type())) {
      g_redex->set_field_value(member, field_val);
    } else {
      g_redex->unset_field_value(member);
    }
    break;
  case keep_rules::AssumeReturnValue::ValueNone:
    g_redex->unset_field_value(member);
    break;
  }
}

void apply_assume_method_return_value(const MemberSpecification& method_spec,
                                      DexMethod* member) {
  auto return_val = method_spec.return_value;
  switch (return_val.value_type) {
  case keep_rules::AssumeReturnValue::ValueBool:
    always_assert(type::is_boolean(member->get_proto()->get_rtype()));
    g_redex->set_return_value(member, return_val);
    break;
  case keep_rules::AssumeReturnValue::ValueNull:
    // A method returning a primitive or void cannot return null; the rule
    // gives it no value.
    if (type::is_object(member->get_proto()->get_rtype())) {
      g_redex->set_return_value(member, return_val);
    } else {
      g_redex->unset_return_value(member);
    }
    break;
  case keep_rules::AssumeReturnValue::ValueNone:
    g_redex->unset_return_value(member);
    break;
  }
}

// Updates a class, field or method to add keep modifiers.
// Note: allowoptimization is not implemented.
template <class DexMember>
void apply_keep_modifiers(const KeepSpec& k, DexMember* member) {
  // We only set allowshrinking when no other keep rule has been applied to this
  // class or member.
  //
  // Note that multiple keep rules could set or unset the modifier
  // *conflictingly*. It would be best if all the keep rules are never
  // contradictory each other. But verifying the integrity takes some time, and
  // programmers must fix the rules. Instead, we pick a conservative choice:
  // don't shrink or don't obfuscate.
  if (k.allowshrinking) {
    if (!impl::KeepState::has_keep(member)) {
      impl::KeepState::set_allowshrinking(member);
    } else {
      // We already observed a keep rule for this member. So, even if another
      // "-keep,allowshrinking" tries to set allowshrinking, we must ignore it.
    }
  } else {
    // Otherwise reset it: don't allow shrinking.
    impl::KeepState::unset_allowshrinking(member);
  }
  // The same case: unsetting allowobfuscation has a priority.
  if (k.allowobfuscation) {
    if (!impl::KeepState::has_keep(member) &&
        strcmp(member->get_name()->c_str(), "<init>") != 0) {
      impl::KeepState::set_allowobfuscation(member);
    }
  } else {
    impl::KeepState::unset_allowobfuscation(member);
  }

  // Always apply `includedescriptorclasses` if it was set by a keep rule.
  if (k.includedescriptorclasses) {
    impl::KeepState::set_includedescriptorclasses(member);
  }
}

template <class DexMember>
bool KeepRuleMatcher::has_annotation(const DexMember* member,
                                     const std::string& annotation) const {
  auto annos = member->get_anno_set();
  if (annos == nullptr) {
    return false;
  }
  if (!proguard_parser::has_special_char(annotation)) {
    for (const auto& anno : annos->get_annotations()) {
      if (get_deobfuscated_name(anno->type())->str() == annotation) {
        return true;
      }
    }
  } else {
    auto annotation_regex = proguard_parser::form_type_regex(annotation);
    const boost::regex& annotation_matcher = register_matcher(annotation_regex);
    for (const auto& anno : annos->get_annotations()) {
      if (boost::regex_match(get_deobfuscated_name(anno->type())->c_str(),
                             annotation_matcher)) {
        return true;
      }
    }
  }
  return false;
}

// From a fully qualified descriptor for a field, extract just the
// name of the field which occurs between the ;. and : characters.
const char* extract_field_name_cstr(const std::string& qualified_fieldname) {
  auto p = qualified_fieldname.find(";.");
  if (p == std::string::npos) {
    return qualified_fieldname.c_str();
  }
  return qualified_fieldname.c_str() + p + 2;
}

const char* extract_method_name_and_type_cstr(
    const DexString& qualified_fieldname) {
  auto p = qualified_fieldname.str().find(";.");
  return qualified_fieldname.c_str() + p + 2;
}

bool KeepRuleMatcher::field_level_match(
    const MemberSpecification& fieldSpecification,
    const DexField* field,
    const boost::regex& fieldname_regex) {
  if ((m_bound_types != nullptr) && !m_bound_types->method &&
      &fieldSpecification == &m_keep_rule.class_spec.fieldSpecifications.at(
                                 m_bound_types->index)) {
    const auto& signature = field->get_deobfuscated_name();
    auto colon = signature.find(':');
    if (colon == std::string::npos ||
        (m_bound_types->descriptors.count(signature.substr(colon + 1)) == 0u)) {
      return false;
    }
  }
  // Check for annotation guards.
  if (!(fieldSpecification.annotationType.empty())) {
    if (!has_annotation(field, fieldSpecification.annotationType)) {
      return false;
    }
  }
  // Check for access match.
  if (!access_matches(fieldSpecification.requiredSetAccessFlags,
                      fieldSpecification.requiredUnsetAccessFlags,
                      field->get_access())) {
    return false;
  }
  // Match field name against regex.
  const auto* dequalified_name_cstr =
      extract_field_name_cstr(field->get_deobfuscated_name());
  return boost::regex_match(dequalified_name_cstr, fieldname_regex);
}

template <class Container>
void KeepRuleMatcher::keep_fields(const Container& fields,
                                  const MemberSpecification& fieldSpecification,
                                  const boost::regex& fieldname_regex) {
  for (DexField* field : fields) {
    if (!field_level_match(fieldSpecification, field, fieldname_regex)) {
      continue;
    }
    if (rule_type_is_keep(m_rule_type)) {
      apply_keep_modifiers(m_keep_rule, field);
    }
    if (m_rule_type == RuleType::ASSUME_NO_SIDE_EFFECTS ||
        m_rule_type == RuleType::ASSUME_VALUES) {
      apply_assume_field_return_value(fieldSpecification, field);
    }
    apply_rule(field);
  }
}

std::string field_regex(const MemberSpecification& field_spec) {
  string_builders::StaticStringBuilder<3> ss;
  ss << proguard_parser::form_member_regex(field_spec.name);
  ss << "\\:";
  ss << proguard_parser::form_type_regex(field_spec.descriptor);
  return ss.str();
}

void KeepRuleMatcher::apply_field_keeps(const DexClass* cls) {
  for (const auto& field_spec : m_keep_rule.class_spec.fieldSpecifications) {
    auto fieldname_regex = field_regex(field_spec);
    const boost::regex& matcher = register_matcher(fieldname_regex);
    keep_fields(cls->get_ifields(), field_spec, matcher);
    keep_fields(cls->get_sfields(), field_spec, matcher);
  }
}

bool KeepRuleMatcher::method_level_match(
    const MemberSpecification& methodSpecification,
    const DexMethod* method,
    const boost::regex& method_regex) {
  if ((m_bound_types != nullptr) && m_bound_types->method &&
      &methodSpecification == &m_keep_rule.class_spec.methodSpecifications.at(
                                  m_bound_types->index)) {
    auto signature = method->get_deobfuscated_name().str();
    auto colon = signature.find(':');
    if (colon == std::string_view::npos ||
        (m_bound_types->descriptors.count(
             std::string(signature.substr(colon + 1))) == 0u)) {
      return false;
    }
  }

  // Check to see if the method match is guarded by an annotation match.
  if (!(methodSpecification.annotationType.empty())) {
    if (!has_annotation(method, methodSpecification.annotationType)) {
      return false;
    }
  }
  if (!access_matches(methodSpecification.requiredSetAccessFlags,
                      methodSpecification.requiredUnsetAccessFlags,
                      method->get_access())) {
    return false;
  }
  const auto* dequalified_name_cstr =
      extract_method_name_and_type_cstr(method->get_deobfuscated_name());
  return boost::regex_match(dequalified_name_cstr, method_regex);
}

template <class Container>
void KeepRuleMatcher::keep_methods(
    const MemberSpecification& methodSpecification,
    const Container& methods,
    const boost::regex& method_regex) {
  for (DexMethod* method : methods) {
    if (method_level_match(methodSpecification, method, method_regex)) {
      bool could_delete = can_delete(method);
      switch (m_rule_type) {
      case RuleType::KEEP:
      case RuleType::KEEP_NATIVE: {
        apply_keep_modifiers(m_keep_rule, method);
        break;
      }
      case RuleType::ASSUME_NO_SIDE_EFFECTS:
      case RuleType::ASSUME_VALUES:
        apply_assume_method_return_value(methodSpecification, method);
        break;
      case RuleType::WHY_ARE_YOU_KEEPING:
        break;
      }
      apply_rule(method);

      if (m_rule_type == RuleType::KEEP_NATIVE) {
        if (could_delete && !can_delete(method)) {
          g_redex->blanket_native_root_methods.insert(method);
        }
      }
    }
  }
}

std::string method_regex(const MemberSpecification& method_spec) {
  auto qualified_method_regex =
      proguard_parser::form_member_regex(method_spec.name);
  qualified_method_regex += "\\:";
  qualified_method_regex +=
      proguard_parser::form_type_regex(method_spec.descriptor);
  return qualified_method_regex;
}

void KeepRuleMatcher::apply_method_keeps(const DexClass* cls) {
  const auto& methodSpecifications =
      m_keep_rule.class_spec.methodSpecifications;
  for (const auto& method_spec : methodSpecifications) {
    auto qualified_method_regex = method_regex(method_spec);
    const boost::regex& method_regex = register_matcher(qualified_method_regex);
    keep_methods(method_spec, cls->get_vmethods(), method_regex);
    keep_methods(method_spec, cls->get_dmethods(), method_regex);
  }
}

bool classname_contains_wildcard(const std::string& classname) {
  for (char ch : classname) {
    if (ch == '*' || ch == '?' || ch == '!' || ch == '%' || ch == ',') {
      return true;
    }
  }
  return false;
}

bool KeepRuleMatcher::any_method_matches(const DexClass* cls,
                                         const MemberSpecification& method_keep,
                                         const boost::regex& method_regex) {
  auto match = [&](const DexMethod* method) {
    return method_level_match(method_keep, method, method_regex);
  };
  return std::any_of(cls->get_vmethods().begin(), cls->get_vmethods().end(),
                     match) ||
         std::any_of(cls->get_dmethods().begin(), cls->get_dmethods().end(),
                     match);
}

// Check that each method keep matches at least one method in :cls.
bool KeepRuleMatcher::all_method_keeps_match(
    const std::vector<MemberSpecification>& method_keeps, const DexClass* cls) {
  return std::all_of(method_keeps.begin(),
                     method_keeps.end(),
                     [&](const MemberSpecification& method_keep) {
                       auto qualified_method_regex = method_regex(method_keep);
                       const boost::regex& matcher =
                           register_matcher(qualified_method_regex);
                       return any_method_matches(cls, method_keep, matcher);
                     });
}

bool KeepRuleMatcher::any_field_matches(const DexClass* cls,
                                        const MemberSpecification& field_keep) {
  auto fieldtype_regex = field_regex(field_keep);
  const boost::regex& matcher = register_matcher(fieldtype_regex);
  auto match = [&](const DexField* field) {
    return field_level_match(field_keep, field, matcher);
  };
  return std::any_of(cls->get_ifields().begin(), cls->get_ifields().end(),
                     match) ||
         std::any_of(cls->get_sfields().begin(), cls->get_sfields().end(),
                     match);
}

// Check that each field keep matches at least one field in :cls.
bool KeepRuleMatcher::all_field_keeps_match(
    const std::vector<MemberSpecification>& field_keeps, const DexClass* cls) {
  return std::all_of(field_keeps.begin(),
                     field_keeps.end(),
                     [&](const MemberSpecification& field_keep) {
                       return any_field_matches(cls, field_keep);
                     });
}

bool KeepRuleMatcher::process_mark_conditionally(const DexClass* cls) {
  const auto& class_spec = m_keep_rule.class_spec;
  if (class_spec.fieldSpecifications.empty() &&
      class_spec.methodSpecifications.empty()) {
    std::cerr << "WARNING: A keepclasseswithmembers rule for class "
              << class_spec.class_names_str()
              << " has no field or member specifications.\n";
  }
  return all_field_keeps_match(class_spec.fieldSpecifications, cls) &&
         all_method_keeps_match(class_spec.methodSpecifications, cls);
}

// Once a match has been made against a class i.e. the class name
// matches, the annotations match, the extends clause matches and the
// access modifier filters match, then start to apply the keep control
// bits to the class, members and appropriate classes and members
// in the class hierarchy.
//
// This function runs concurrently for different rules; see `ClassLocks` for
// how it writes the keep state of each class it reaches.
void KeepRuleMatcher::mark_class_and_members_for_keep(DexClass* cls) {
  // First check to see if we need to mark conditionally to see if all
  // field and method rules match i.e. we have a -keepclasseswithmembers
  // rule to process.
  if (m_keep_rule.mark_conditionally) {
    // If this class does not incur at least one match for each field
    // and method rule, then don't mark this class or its members.
    if (!process_mark_conditionally(cls)) {
      return;
    }
  }
  if (m_keep_rule.allowoptimization) {
    std::ostringstream oss;
    oss << "WARNING: 'allowoptimization' keep modifier is NOT implemented: "
        << show_keep(m_keep_rule);
    maybe_warn(oss.str());
  }
  if (m_keep_rule.mark_classes || m_keep_rule.mark_conditionally) {
    auto lock = m_class_locks.lock(cls);
    bool could_delete = can_delete(cls);
    apply_keep_modifiers(m_keep_rule, cls);
    impl::KeepState::set_has_keep(cls, m_origin);
    if (m_rule_type == RuleType::KEEP_NATIVE) {
      if (could_delete && !can_delete(cls)) {
        g_redex->blanket_native_root_classes.insert(cls);
      }
    }
    ++m_class_matches;
    if (cls->rstate.report_whyareyoukeeping()) {
      TRACE(PGR, 2, "whyareyoukeeping Class %s kept by %s",
            java_names::internal_to_external(cls->get_deobfuscated_name().str())
                .c_str(),
            show_keep(m_keep_rule).c_str());
    }
  }
  // Walk up the hierarchy performing seed marking.
  DexClass* class_to_mark = cls;
  while (class_to_mark != nullptr && !class_to_mark->is_external()) {
    {
      // Mark unconditionally.
      auto lock = m_class_locks.lock(class_to_mark);
      apply_field_keeps(class_to_mark);
      apply_method_keeps(class_to_mark);
    }
    keep_descriptor_classes();
    auto* typ = class_to_mark->get_super_class();
    if (typ == nullptr) {
      break;
    }
    class_to_mark = type_class(typ);
  }
}

// Keeps the classes that `includedescriptorclasses` named in the descriptors of
// the members this rule kept, each under its own lock.
void KeepRuleMatcher::keep_descriptor_classes() {
  for (auto* cls : m_descriptor_classes) {
    auto lock = m_class_locks.lock(cls);
    impl::KeepState::set_has_keep(cls, m_origin);
    if (cls->rstate.report_whyareyoukeeping()) {
      TRACE(PGR, 2, "whyareyoukeeping %s kept by %s", SHOW(cls),
            show_keep(m_keep_rule).c_str());
    }
  }
  m_descriptor_classes.clear();
}

// This function is also executed concurrently.
void KeepRuleMatcher::process_whyareyoukeeping(DexClass* cls) {
  cls->rstate.set_whyareyoukeeping();

  apply_field_keeps(cls);
  // Set any method-level keep whyareyoukeeping bits.
  apply_method_keeps(cls);
}

// This function is also executed concurrently.
void KeepRuleMatcher::process_assumenosideeffects(DexClass* cls) {
  ++m_class_matches;
  apply_field_keeps(cls);
  // Apply any method-level keep specifications.
  apply_method_keeps(cls);
}

// This function is also executed concurrently.
void KeepRuleMatcher::process_assumevalues(DexClass* cls) {
  ++m_class_matches;
  apply_field_keeps(cls);
  // Apply any method-level keep specifications.
  apply_method_keeps(cls);
}

// The types in a member's descriptor: a field's type, or a method's return and
// parameter types. The member's own class is not part of its descriptor.
void gather_descriptor_types(const DexField* field,
                             std::vector<const DexType*>& types) {
  types.push_back(field->get_type());
}

void gather_descriptor_types(const DexMethod* method,
                             std::vector<const DexType*>& types) {
  method->get_proto()->gather_types(types);
}

template <class DexMember>
void KeepRuleMatcher::apply_rule(DexMember* member) {
  switch (m_rule_type) {
  case RuleType::WHY_ARE_YOU_KEEPING:
    member->rstate.set_whyareyoukeeping();
    break;
  case RuleType::KEEP:
  case RuleType::KEEP_NATIVE: {
    impl::KeepState::set_has_keep(member, m_origin);
    ++m_member_matches;
    if (member->rstate.report_whyareyoukeeping()) {
      TRACE(PGR, 2, "whyareyoukeeping %s kept by %s", SHOW(member),
            show_keep(m_keep_rule).c_str());
    }
    if (impl::KeepState::includedescriptorclasses(member)) {
      std::vector<const DexType*> types;
      gather_descriptor_types(member, types);
      for (const auto* type : types) {
        if (auto* cls = type_class(type::get_element_type_if_array(type))) {
          m_descriptor_classes.push_back(cls);
        }
      }
    }
    break;
  }
  case RuleType::ASSUME_NO_SIDE_EFFECTS:
    ++m_member_matches;
    member->rstate.set_assumenosideeffects();
    break;
  case RuleType::ASSUME_VALUES:
    ++m_member_matches;
    break;
  }
}

void KeepRuleMatcher::keep_processor(DexClass* cls) {
  switch (m_rule_type) {
  case RuleType::WHY_ARE_YOU_KEEPING: {
    auto lock = m_class_locks.lock(cls);
    process_whyareyoukeeping(cls);
    break;
  }
  case RuleType::KEEP:
  case RuleType::KEEP_NATIVE:
    mark_class_and_members_for_keep(cls);
    break;
  case RuleType::ASSUME_NO_SIDE_EFFECTS: {
    auto lock = m_class_locks.lock(cls);
    process_assumenosideeffects(cls);
    break;
  }
  case RuleType::ASSUME_VALUES: {
    auto lock = m_class_locks.lock(cls);
    process_assumevalues(cls);
    break;
  }
  }
}

DexClass* ProguardMatcher::find_single_class(
    const std::string& descriptor) const {
  auto const& dsc = java_names::external_to_internal(descriptor);
  const DexType* typ = DexType::get_type(m_pg_map.translate_class(dsc));
  if (typ == nullptr) {
    typ = DexType::get_type(dsc);
    if (typ == nullptr) {
      return nullptr;
    }
  }
  return type_class(typ);
}

void ProguardMatcher::classify_rules(const KeepRuleMatcher& rule_matcher,
                                     const RuleType& rule_type,
                                     const KeepSpec* keep_rule) {
  switch (rule_type) {
  case RuleType::KEEP:
    if (rule_matcher.is_unused()) {
      m_recorder.unused_keep_rules.insert(keep_rule);
    } else {
      m_recorder.used_keep_rules.insert(keep_rule);
    }
    break;
  case RuleType::ASSUME_NO_SIDE_EFFECTS:
    if (rule_matcher.is_unused()) {
      m_recorder.unused_assumenosideeffect_rules.insert(keep_rule);
    } else {
      m_recorder.used_assumenosideeffect_rules.insert(keep_rule);
    }
    break;
  case RuleType::ASSUME_VALUES:
    if (rule_matcher.is_unused()) {
      m_recorder.unused_assumevalues_rules.insert(keep_rule);
    } else {
      m_recorder.used_assumevalues_rules.insert(keep_rule);
    }
    break;
  case RuleType::WHY_ARE_YOU_KEEPING:
  case RuleType::KEEP_NATIVE:
    break;
  }
}

void ProguardMatcher::process_keep(KeepSpecSet::iterator keep_rules_begin,
                                   KeepSpecSet::iterator keep_rules_end,
                                   RuleType rule_type,
                                   bool process_external) {
  Timer t("Process keep for " + to_string(rule_type));

  ClassLocks class_locks;

  auto process_single_keep = [process_external](ClassMatcher& class_match,
                                                KeepRuleMatcher& rule_matcher,
                                                DexClass* cls) {
    // Skip external classes.
    if (cls == nullptr || (!process_external && cls->is_external())) {
      return;
    }
    if (class_match.match(cls)) {
      rule_matcher.keep_processor(cls);
    }
  };

  // We only parallelize if keep_rule needs to be applied to all classes.
  auto wq = workqueue_foreach<const KeepSpec*>([&](const KeepSpec* keep_rule) {
    RegexMap regex_map;
    ClassMatcher class_match(*keep_rule, &m_matching_strings_cache);
    KeepRuleMatcher rule_matcher(rule_type, *keep_rule, regex_map, class_locks);

    for (const auto& cls : m_classes) {
      process_single_keep(class_match, rule_matcher, cls);
    }
    if (process_external) {
      for (const auto& cls : m_external_classes) {
        process_single_keep(class_match, rule_matcher, cls);
      }
    }

    classify_rules(rule_matcher, rule_type, keep_rule);
  });

  RegexMap regex_map;
  for (auto it = keep_rules_begin; it != keep_rules_end; ++it) {
    const auto& keep_rule = *(*it);
    ClassMatcher class_match(keep_rule, &m_matching_strings_cache);

    bool has_negation = std::any_of(keep_rule.class_spec.classNames.begin(),
                                    keep_rule.class_spec.classNames.end(),
                                    [](const auto& v) { return v.negated; });

    if (!has_negation) {
      // This case is very fast. Just process it immediately in the main thread.
      bool class_with_wildcard = false;
      for (const auto& className : keep_rule.class_spec.classNames) {
        if (!classname_contains_wildcard(className.name)) {
          DexClass* cls = find_single_class(className.name);
          KeepRuleMatcher rule_matcher(rule_type, keep_rule, regex_map,
                                       class_locks);
          process_single_keep(class_match, rule_matcher, cls);
          classify_rules(rule_matcher, rule_type, &keep_rule);
        } else {
          class_with_wildcard = true;
        }
      }
      if (!class_with_wildcard) {
        continue;
      }

      // This is also very fast. Process it in the main thread, too.
      const auto& extendsClassName = keep_rule.class_spec.extendsClassName;
      if (!extendsClassName.empty() &&
          !classname_contains_wildcard(extendsClassName)) {
        DexClass* super = find_single_class(extendsClassName);
        if (super != nullptr) {
          KeepRuleMatcher rule_matcher(rule_type, keep_rule, regex_map,
                                       class_locks);
          auto children = get_all_children(m_hierarchy, super->get_type());
          process_single_keep(class_match, rule_matcher, super);
          for (auto const* type : children) {
            process_single_keep(class_match, rule_matcher, type_class(type));
          }
          classify_rules(rule_matcher, rule_type, &keep_rule);
        }
        continue;
      }
    }

    TRACE(PGR, 2, "Slow rule: %s", show_keep(keep_rule).c_str());
    // Otherwise, it might take a longer time. Add to the work queue.
    wq.add_item(&keep_rule);
  }

  wq.run_all();
}

template <typename Select>
void ProguardMatcher::apply_effects(
    const std::vector<std::unique_ptr<KeepSpec>>& effects,
    const Scope& scope,
    const Select& select,
    const KeepSpec* origin,
    const conditional::BoundMemberTypes* bound_types) {
  Timer timer("Process keep for conditional effects");
  ClassLocks class_locks;
  constexpr size_t CHUNK = 4096;
  auto scan = [&](size_t chunk) {
    RegexMap regex_map;
    std::vector<std::unique_ptr<ClassMatcher>> class_matchers(effects.size());
    std::vector<std::unique_ptr<KeepRuleMatcher>> rule_matchers(effects.size());
    auto apply = [&](DexClass* cls, size_t group) {
      if (!class_matchers[group]) {
        class_matchers[group] = std::make_unique<ClassMatcher>(
            *effects[group], &m_matching_strings_cache);
        rule_matchers[group] = std::make_unique<KeepRuleMatcher>(
            RuleType::KEEP, *effects[group], regex_map, class_locks, origin,
            bound_types);
      }
      if (class_matchers[group]->match(cls)) {
        rule_matchers[group]->keep_processor(cls);
      }
    };
    for (size_t i = chunk * CHUNK;
         i < std::min((chunk + 1) * CHUNK, scope.size());
         ++i) {
      if (!scope[i]->is_external()) {
        select(scope[i], apply);
      }
    }
    for (const auto& matcher : rule_matchers) {
      if (matcher) {
        classify_rules(*matcher, RuleType::KEEP, origin);
      }
    }
  };
  auto chunks = (scope.size() + CHUNK - 1) / CHUNK;
  if (chunks < 2) {
    if (chunks != 0u) {
      scan(0);
    }
  } else {
    workqueue_run_for<size_t>(0, chunks, scan);
  }
}

void ProguardMatcher::apply_effects_to_names(
    const std::vector<std::unique_ptr<KeepSpec>>& effects,
    const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names,
    const std::vector<size_t>& groups,
    const KeepSpec* origin) {
  bool concrete =
      std::all_of(names.begin(), names.end(), [](const auto& filters) {
        return std::all_of(
            filters.begin(), filters.end(), [](const auto& name) {
              return !name.negated && !classname_contains_wildcard(name.name);
            });
      });
  if (!concrete) {
    conditional::BoundClassNames matcher(names);
    ++m_recorder.conditional_class_scans;
    apply_effects(
        effects, m_classes,
        [&](DexClass* cls, const auto& apply) {
          std::set<size_t> applied;
          for (auto binding :
               matcher.match(cls->get_deobfuscated_name().str())) {
            if (applied.insert(groups[binding]).second) {
              apply(cls, groups[binding]);
            }
          }
        },
        origin);
    return;
  }
  UnorderedMap<DexClass*, std::vector<size_t>> targets;
  Scope scope;
  for (size_t i = 0; i < names.size(); ++i) {
    for (const auto& name : names[i]) {
      auto* cls = find_single_class(name.name);
      if (cls == nullptr) {
        continue;
      }
      auto& selected = targets[cls];
      if (selected.empty()) {
        scope.push_back(cls);
      }
      if (std::find(selected.begin(), selected.end(), groups[i]) ==
          selected.end()) {
        selected.push_back(groups[i]);
      }
    }
  }
  apply_effects(
      effects, scope,
      [&](DexClass* cls, const auto& apply) {
        for (auto group : targets.at(cls)) {
          apply(cls, group);
        }
      },
      origin);
}

void ProguardMatcher::process_conditional_rules(
    const ProguardConfiguration& pg_config,
    std::vector<KeepSpec*>& main_keeps) {
  if (!pg_config.evaluate_if_rules || pg_config.conditional_rules.empty()) {
    return;
  }
  Timer timer("Process conditional keep rules");
  conditional::ClassIndex index{
      m_classes,
      [&](const std::string& descriptor) -> const DexType* {
        auto* type = DexType::get_type(m_pg_map.translate_class(descriptor));
        return type ? type : DexType::get_type(descriptor);
      },
      [&](const DexType* parent) {
        Scope children;
        for (const auto* type : get_all_children(m_hierarchy, parent)) {
          auto* cls = type_class(type);
          if (cls && !cls->is_external()) {
            children.push_back(cls);
          }
        }
        return children;
      }};
  UnorderedSet<KeepSpec*, ResolvedEffectHash, ResolvedEffectEqual> fired;
  // Activation uses presence in the input scope, including dead triggers.
  // Bindings use R8 source numbering and external type names; ... has no index.
  for (const auto& rule : pg_config.conditional_rules) {
    const auto* origin = rule.keep_spec.get();
    auto [bindings, exceeded] =
        rule.condition().match(index, rule.keep_template().constant(),
                               &rule.keep_template().used_captures());
    std::vector<std::unique_ptr<KeepSpec>> effects;
    auto every = [](DexClass* cls, const auto& apply) { apply(cls, 0); };
    auto class_capture = rule.condition().class_capture();
    if (exceeded) {
      ++m_recorder.conditional_binding_limit_rules;
      std::cerr << "Warning: conditional ProGuard binding limit exceeded at "
                << rule.keep_spec->source_filename << ':'
                << rule.keep_spec->source_line
                << "; applying conservative keep: "
                << show_keep(*rule.keep_spec) << '\n';
      effects.push_back(rule.keep_template().conservative());
      auto names =
          std::exchange(effects[0]->class_spec.classNames, {{"*", false}});
      apply_effects_to_names(effects, {names}, {0}, origin);
    } else if (bindings.empty()) {
      m_recorder.unused_keep_rules.insert(origin);
      continue;
    } else if (rule.keep_template().constant()) {
      auto [effect, inserted] = fired.insert(rule.keep_spec.get());
      if (inserted) {
        main_keeps.push_back(*effect);
        ++m_recorder.conditional_effects;
      }
      m_conditional_origins[*effect].push_back(origin);
      continue;
    } else if (class_capture &&
               rule.keep_template().targets_matched_classes(*class_capture)) {
      effects.push_back(
          rule.keep_template().resolve(bindings.front().captures));
      effects[0]->class_spec.classNames = {{"*", false}};
      Scope targets;
      targets.reserve(bindings.size());
      for (const auto& binding : bindings) {
        targets.push_back(binding.cls);
      }
      apply_effects(effects, targets, every, origin);
    } else if (auto bound_types =
                   rule.keep_template().bind_member_types(bindings)) {
      effects.push_back(
          rule.keep_template().resolve(bindings.front().captures));
      auto& spec = effects[0]->class_spec;
      if (bound_types->method) {
        spec.methodSpecifications[bound_types->index].descriptor = "(...)***";
      } else {
        spec.fieldSpecifications[bound_types->index].descriptor = "***";
      }
      ++m_recorder.conditional_class_scans;
      apply_effects(effects, m_classes, every, origin, &*bound_types);
    } else {
      std::vector<std::vector<ClassSpecification::ClassNameSpec>> names;
      std::vector<size_t> groups;
      UnorderedMap<const KeepSpec*, size_t, ResolvedEffectHash,
                   ResolvedEffectEqual>
          group_of;
      std::set<conditional::Captures> seen;
      bool class_only = rule.keep_template().class_only_substitution();
      for (const auto& binding : bindings) {
        if (!seen.insert(binding.captures).second) {
          continue;
        }
        auto filters = rule.keep_template().class_names(binding.captures);
        size_t group = 0;
        if (!class_only || effects.empty()) {
          auto effect = rule.keep_template().resolve(binding.captures);
          effect->class_spec.classNames = {{"*", false}};
          auto [it, inserted] = group_of.emplace(effect.get(), effects.size());
          group = it->second;
          if (inserted) {
            effects.push_back(std::move(effect));
          }
        }
        names.push_back(std::move(filters));
        groups.push_back(group);
      }
      apply_effects_to_names(effects, names, groups, origin);
    }
    m_recorder.conditional_effects += effects.size();
    if (m_recorder.used_keep_rules.count(origin) != 0u) {
      m_recorder.unused_keep_rules.erase(origin);
    } else {
      m_recorder.unused_keep_rules.insert(origin);
    }
  }
}

void ProguardMatcher::process_proguard_rules(
    const ProguardConfiguration& pg_config) {
  // Now process each of the different kinds of rules as well
  // as -assumenosideeffects and -whyareyoukeeping.
  process_keep(pg_config.whyareyoukeeping_rules.begin(),
               pg_config.whyareyoukeeping_rules.end(),
               RuleType::WHY_ARE_YOU_KEEPING);

  auto keep_rules_native_begin =
      pg_config.keep_rules_native_begin.value_or(pg_config.keep_rules.end());

  std::vector<KeepSpec*> main_keeps(pg_config.keep_rules.begin(),
                                    keep_rules_native_begin);
  process_conditional_rules(pg_config, main_keeps);
  process_keep(main_keeps.begin(), main_keeps.end(), RuleType::KEEP);
  for (const auto& [effect, origins] :
       UnorderedIterable(m_conditional_origins)) {
    for (const auto* origin : origins) {
      if (m_recorder.used_keep_rules.count(effect) != 0u) {
        m_recorder.used_keep_rules.insert(origin);
        m_recorder.unused_keep_rules.erase(origin);
      } else {
        m_recorder.unused_keep_rules.insert(origin);
      }
    }
  }

  process_keep(keep_rules_native_begin,
               pg_config.keep_rules.end(),
               RuleType::KEEP_NATIVE);

  process_keep(pg_config.assumenosideeffects_rules.begin(),
               pg_config.assumenosideeffects_rules.end(),
               RuleType::ASSUME_NO_SIDE_EFFECTS,
               /* process_external = */ true);

  process_keep(pg_config.assumevalues_rules.begin(),
               pg_config.assumevalues_rules.end(),
               RuleType::ASSUME_VALUES,
               /* process_external = */ true);
}

void ProguardMatcher::mark_all_annotation_classes_as_keep() {
  for (auto* cls : m_classes) {
    if (is_annotation(cls)) {
      impl::KeepState::set_has_keep(cls, keep_reason::ANNO);
      if (cls->rstate.report_whyareyoukeeping()) {
        TRACE(PGR,
              2,
              "whyareyoukeeping Class %s kept because it is an annotation "
              "class\n",
              java_names::internal_to_external(
                  cls->get_deobfuscated_name_or_empty())
                  .c_str());
      }
    }
  }
}

} // namespace

namespace keep_rules {

void ProguardRuleRecorder::record_accessed_rules(
    const std::string& used_rule_path, const std::string& unused_rule_path) {
  {
    std::vector<std::string> used_out;
    for (const keep_rules::KeepSpec* keep_rule :
         UnorderedIterable(used_keep_rules)) {
      used_out.push_back(keep_rules::show_keep(*keep_rule));
    }
    for (auto& [keep_rules, command] : std::array<
             std::pair<ConcurrentSet<const KeepSpec*>*, std::string_view>, 2>{{
             {&used_assumenosideeffect_rules, "-assumenosideeffects"},
             {&used_assumevalues_rules, "-assumevalues"},
         }}) {
      for (const auto* keep_rule : UnorderedIterable(*keep_rules)) {
        used_out.push_back(
            keep_rules::show_simple_keep_rule(*keep_rule, command));
      }
    }
    // Make output deterministic
    std::sort(used_out.begin(), used_out.end());
    std::ofstream ofs{used_rule_path};
    for (const auto& s : used_out) {
      ofs << s << "\n";
    }
  }
  {
    std::vector<std::string> unused_out;
    for (const keep_rules::KeepSpec* keep_rule :
         UnorderedIterable(unused_keep_rules)) {
      unused_out.push_back(keep_rules::show_keep(*keep_rule));
    }
    for (auto& [keep_rules, command] : std::array<
             std::pair<ConcurrentSet<const KeepSpec*>*, std::string_view>, 2>{{
             {&unused_assumenosideeffect_rules, "-assumenosideeffects"},
             {&unused_assumevalues_rules, "-assumevalues"},
         }}) {
      for (const auto* keep_rule : UnorderedIterable(*keep_rules)) {
        unused_out.push_back(
            keep_rules::show_simple_keep_rule(*keep_rule, command));
      }
    }
    // Make output deterministic
    std::sort(unused_out.begin(), unused_out.end());
    std::ofstream ofs{unused_rule_path};
    for (const auto& s : unused_out) {
      ofs << s << "\n";
    }
  }
}

ProguardRuleRecorder process_proguard_rules(
    const ProguardMap& pg_map,
    const Scope& classes,
    const Scope& external_classes,
    const ProguardConfiguration& pg_config,
    bool keep_all_annotation_classes) {
  ProguardMatcher pg_matcher(pg_map, classes, external_classes);
  pg_matcher.process_proguard_rules(pg_config);
  if (keep_all_annotation_classes) {
    pg_matcher.mark_all_annotation_classes_as_keep();
  }
  return pg_matcher.steal_recorder();
}

namespace testing {

bool matches(const KeepSpec& ks, const DexClass* c) {
  MatchingStringsCache cache;
  ClassMatcher cm{ks, &cache};
  return cm.match(c);
}

} // namespace testing

} // namespace keep_rules
