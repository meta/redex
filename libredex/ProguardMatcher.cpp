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
#include <optional>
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

std::string build_member_regex(const MemberSpecification& member_spec) {
  string_builders::StaticStringBuilder<3> ss;
  ss << proguard_parser::form_member_regex(member_spec.name);
  ss << "\\:";
  ss << proguard_parser::form_type_regex(member_spec.descriptor);
  return ss.str();
}

/*
 * Precompiled regular expressions for one field or method specification.
 * Immutable after construction and safe to read from multiple threads.
 */
struct CompiledMemberSpec {
  const MemberSpecification* spec;
  boost::regex name_and_desc_regex;
  // Empty when `spec->annotationType` is empty or contains no wildcard
  // metacharacters (in which case exact string comparison is used).
  std::optional<boost::regex> annotation_regex;
  // Optional exact descriptor allowlist for conditional `-if` member-type
  // bindings; non-owning, outlives the matcher.
  const UnorderedSet<std::string>* bound_descriptors{nullptr};

  explicit CompiledMemberSpec(
      const MemberSpecification& member_spec,
      const UnorderedSet<std::string>* bound_descriptors = nullptr)
      : spec(&member_spec),
        name_and_desc_regex(build_member_regex(member_spec)),
        bound_descriptors(bound_descriptors) {
    if (!member_spec.annotationType.empty() &&
        proguard_parser::has_special_char(member_spec.annotationType)) {
      annotation_regex.emplace(
          proguard_parser::form_type_regex(member_spec.annotationType));
    }
  }

  template <class DexMember>
  bool has_annotation(const DexMember* member) const {
    const auto* annos = member->get_anno_set();
    if (annos == nullptr) {
      return false;
    }
    if (!annotation_regex) {
      for (const auto& anno : annos->get_annotations()) {
        if (get_deobfuscated_name(anno->type())->str() ==
            spec->annotationType) {
          return true;
        }
      }
      return false;
    }
    for (const auto& anno : annos->get_annotations()) {
      if (boost::regex_match(get_deobfuscated_name(anno->type())->c_str(),
                             *annotation_regex)) {
        return true;
      }
    }
    return false;
  }

  bool matches_field(const DexField* field) const {
    if (bound_descriptors != nullptr) {
      const auto& signature = field->get_deobfuscated_name();
      auto colon = signature.find(':');
      if (colon == std::string::npos ||
          bound_descriptors->count(signature.substr(colon + 1)) == 0u) {
        return false;
      }
    }
    // Check for annotation guards.
    if (!spec->annotationType.empty() && !has_annotation(field)) {
      return false;
    }
    // Check for access match.
    if (!access_matches(spec->requiredSetAccessFlags,
                        spec->requiredUnsetAccessFlags,
                        field->get_access())) {
      return false;
    }
    // Match field name against regex.
    const auto* dequalified_name_cstr =
        extract_field_name_cstr(field->get_deobfuscated_name());
    return boost::regex_match(dequalified_name_cstr, name_and_desc_regex);
  }

  bool matches_method(const DexMethod* method) const {
    if (bound_descriptors != nullptr) {
      auto signature = method->get_deobfuscated_name().str();
      auto colon = signature.find(':');
      if (colon == std::string_view::npos ||
          bound_descriptors->count(std::string(signature.substr(colon + 1))) ==
              0u) {
        return false;
      }
    }
    // Check to see if the method match is guarded by an annotation match.
    if (!spec->annotationType.empty() && !has_annotation(method)) {
      return false;
    }
    if (!access_matches(spec->requiredSetAccessFlags,
                        spec->requiredUnsetAccessFlags,
                        method->get_access())) {
      return false;
    }
    const auto* dequalified_name_cstr =
        extract_method_name_and_type_cstr(method->get_deobfuscated_name());
    return boost::regex_match(dequalified_name_cstr, name_and_desc_regex);
  }
};

/*
 * Precompiled field and method specifications for a single keep rule.
 * Immutable after construction and safe to read from multiple threads.
 */
struct CompiledMemberSpecs {
  std::vector<CompiledMemberSpec> fields;
  std::vector<CompiledMemberSpec> methods;

  explicit CompiledMemberSpecs(
      const ClassSpecification& class_spec,
      const conditional::BoundMemberTypes* bound_types = nullptr) {
    fields.reserve(class_spec.fieldSpecifications.size());
    for (size_t i = 0; i < class_spec.fieldSpecifications.size(); ++i) {
      const UnorderedSet<std::string>* bound =
          (bound_types != nullptr && !bound_types->method &&
           i == bound_types->index)
              ? &bound_types->descriptors
              : nullptr;
      fields.emplace_back(class_spec.fieldSpecifications[i], bound);
    }
    methods.reserve(class_spec.methodSpecifications.size());
    for (size_t i = 0; i < class_spec.methodSpecifications.size(); ++i) {
      const UnorderedSet<std::string>* bound =
          (bound_types != nullptr && bound_types->method &&
           i == bound_types->index)
              ? &bound_types->descriptors
              : nullptr;
      methods.emplace_back(class_spec.methodSpecifications[i], bound);
    }
  }

  bool empty() const { return fields.empty() && methods.empty(); }

  bool all_field_keeps_match(const DexClass* cls) const {
    return std::all_of(fields.begin(), fields.end(),
                       [&](const CompiledMemberSpec& compiled) {
                         auto match = [&](const DexField* field) {
                           return compiled.matches_field(field);
                         };
                         return std::any_of(cls->get_ifields().begin(),
                                            cls->get_ifields().end(), match) ||
                                std::any_of(cls->get_sfields().begin(),
                                            cls->get_sfields().end(), match);
                       });
  }

  bool all_method_keeps_match(const DexClass* cls) const {
    return std::all_of(methods.begin(), methods.end(),
                       [&](const CompiledMemberSpec& compiled) {
                         auto match = [&](const DexMethod* method) {
                           return compiled.matches_method(method);
                         };
                         return std::any_of(cls->get_vmethods().begin(),
                                            cls->get_vmethods().end(), match) ||
                                std::any_of(cls->get_dmethods().begin(),
                                            cls->get_dmethods().end(), match);
                       });
  }
};

bool classname_contains_wildcard(const std::string& classname) {
  for (char ch : classname) {
    if (ch == '*' || ch == '?' || ch == '!' || ch == '%' || ch == ',') {
      return true;
    }
  }
  return false;
}

// True when `ClassMatcher::match(cls)` is guaranteed to hold for every class
// without inspecting its name, access flags, annotations, or hierarchy, and
// without evaluating member conditions (`-keepclasseswithmembers`).
bool is_unconditional_blanket_rule(const KeepSpec& rule) {
  if (rule.mark_conditionally) {
    return false;
  }
  const auto& cs = rule.class_spec;
  if (cs.setAccessFlags != DexAccessFlags(0) ||
      cs.unsetAccessFlags != DexAccessFlags(0) || !cs.annotationType.empty() ||
      !cs.extendsClassName.empty() || !cs.extendsAnnotationType.empty()) {
    return false;
  }
  bool has_wildcard_all = false;
  for (const auto& cn : cs.classNames) {
    if (cn.negated) {
      return false;
    }
    if (cn.name == "*" || cn.name == "**") {
      has_wildcard_all = true;
    }
  }
  return has_wildcard_all;
}

bool check_mark_conditionally(const KeepSpec& keep_rule,
                              const CompiledMemberSpecs& compiled_members,
                              const DexClass* cls) {
  const auto& class_spec = keep_rule.class_spec;
  if (class_spec.fieldSpecifications.empty() &&
      class_spec.methodSpecifications.empty()) {
    std::cerr << "WARNING: A keepclasseswithmembers rule for class "
              << class_spec.class_names_str()
              << " has no field or member specifications.\n";
  }
  return compiled_members.all_field_keeps_match(cls) &&
         compiled_members.all_method_keeps_match(cls);
}

/*
 * Dense index over all classes in scope (app classes first, then external
 * classes) with precomputed non-external superclass indices for fast,
 * lock-free hierarchy propagation.
 */
struct ScopeClassIndex {
  std::vector<DexClass*> all_classes;
  UnorderedMap<const DexClass*, uint32_t> class_to_idx;
  // Index of each non-external class's non-external superclass, or -1 if none.
  std::vector<int32_t> super_idx;
  uint32_t num_app_classes{0};
  uint32_t num_scope_classes{0};
  // End index of out-of-scope non-external superclasses reachable from
  // `m_classes` (before any extra classes added via `get_or_add`).
  uint32_t num_scope_and_super_classes{0};

  ScopeClassIndex(const Scope& classes, const Scope& external_classes) {
    all_classes.reserve(classes.size() + external_classes.size());
    class_to_idx.reserve(classes.size() + external_classes.size());
    for (auto* cls : classes) {
      if (cls == nullptr) {
        continue;
      }
      auto [it, inserted] =
          class_to_idx.emplace(cls, static_cast<uint32_t>(all_classes.size()));
      if (inserted) {
        all_classes.push_back(cls);
      }
    }
    num_app_classes = static_cast<uint32_t>(all_classes.size());
    for (auto* cls : external_classes) {
      if (cls == nullptr) {
        continue;
      }
      auto [it, inserted] =
          class_to_idx.emplace(cls, static_cast<uint32_t>(all_classes.size()));
      if (inserted) {
        all_classes.push_back(cls);
      }
    }
    num_scope_classes = static_cast<uint32_t>(all_classes.size());
    super_idx.assign(all_classes.size(), -1);
    for (uint32_t i = 0; i < num_app_classes; ++i) {
      link_super_chain(i);
    }
    num_scope_and_super_classes = static_cast<uint32_t>(all_classes.size());
  }

  // Looks up an existing class index or registers an out-of-scope class found
  // via `find_single_class`. Must be called on a single thread.
  uint32_t get_or_add(DexClass* cls) {
    auto it = class_to_idx.find(cls);
    if (it != class_to_idx.end()) {
      return it->second;
    }
    auto idx = static_cast<uint32_t>(all_classes.size());
    all_classes.push_back(cls);
    class_to_idx.emplace(cls, idx);
    super_idx.push_back(-1);
    if (!cls->is_external()) {
      link_super_chain(idx);
    }
    return idx;
  }

 private:
  void link_super_chain(uint32_t start_idx) {
    uint32_t cur = start_idx;
    while (true) {
      DexClass* cls = all_classes[cur];
      if (cls->is_external()) {
        return;
      }
      auto* super_type = cls->get_super_class();
      if (super_type == nullptr) {
        return;
      }
      auto* super_cls = type_class(super_type);
      if (super_cls == nullptr || super_cls->is_external()) {
        return;
      }
      auto it = class_to_idx.find(super_cls);
      if (it != class_to_idx.end()) {
        super_idx[cur] = static_cast<int32_t>(it->second);
        return;
      }
      auto next_idx = static_cast<uint32_t>(all_classes.size());
      all_classes.push_back(super_cls);
      class_to_idx.emplace(super_cls, next_idx);
      super_idx.push_back(-1);
      super_idx[cur] = static_cast<int32_t>(next_idx);
      cur = next_idx;
    }
  }
};

/*
 * Result of Stage 1 (class-level matching and superclass propagation) for one
 * ProGuard rule.
 */
struct RuleClassMatches {
  const KeepSpec* spec{nullptr};
  bool is_unconditional_blanket{false};
  bool run_parallel{false};
  std::optional<CompiledMemberSpecs> compiled_members;
  // Deduplicated indices of directly matched classes (empty when
  // `is_unconditional_blanket` is true, in which case all eligible scope
  // classes match).
  std::vector<uint32_t> direct_classes;
  // Deduplicated indices of classes whose members should be matched against
  // this rule (for KEEP/KEEP_NATIVE, includes non-external superclasses of
  // `direct_classes`). Empty when `is_unconditional_blanket` is true or the
  // rule has no member specifications.
  std::vector<uint32_t> member_classes;

  const CompiledMemberSpecs& members() {
    if (!compiled_members) {
      compiled_members.emplace(spec->class_spec);
    }
    return *compiled_members;
  }
};

/*
 * This class contains the logic for matching against a single keep rule.
 */
class KeepRuleMatcher {
 public:
  KeepRuleMatcher(RuleType rule_type,
                  const KeepSpec& keep_rule,
                  const CompiledMemberSpecs* compiled_members,
                  ClassLocks& class_locks,
                  const KeepSpec* origin = nullptr)
      : m_rule_type(rule_type),
        m_keep_rule(keep_rule),
        m_origin((origin != nullptr) ? origin : &keep_rule),
        m_compiled_members(compiled_members),
        m_class_locks(class_locks) {}

  ~KeepRuleMatcher() {
    TRACE(PGR, 3, "%s matched %zu classes and %zu members",
          show_keep(m_keep_rule).c_str(), m_class_matches, m_member_matches);
  }

  void apply_class_match(DexClass* cls);

  void apply_member_matches(DexClass* cls);

  template <class DexMember>
  void apply_rule(DexMember*);

  void keep_descriptor_classes();

  void apply_field_keeps(const DexClass* cls);

  void apply_method_keeps(const DexClass* cls);

  template <class Container>
  void keep_fields(const Container& fields,
                   const CompiledMemberSpec& field_matcher);

  template <class Container>
  void keep_methods(const CompiledMemberSpec& method_matcher,
                    const Container& methods);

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
  const CompiledMemberSpecs* m_compiled_members;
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
        m_external_classes(external_classes),
        m_class_index(classes, external_classes) {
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
  std::vector<RuleClassMatches> collect_class_matches(
      KeepSpecSet::iterator keep_rules_begin,
      KeepSpecSet::iterator keep_rules_end,
      RuleType rule_type,
      bool process_external);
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
  ScopeClassIndex m_class_index;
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

template <class Container>
void KeepRuleMatcher::keep_fields(const Container& fields,
                                  const CompiledMemberSpec& field_matcher) {
  for (DexField* field : fields) {
    if (!field_matcher.matches_field(field)) {
      continue;
    }
    if (rule_type_is_keep(m_rule_type)) {
      apply_keep_modifiers(m_keep_rule, field);
    }
    if (m_rule_type == RuleType::ASSUME_NO_SIDE_EFFECTS ||
        m_rule_type == RuleType::ASSUME_VALUES) {
      apply_assume_field_return_value(*field_matcher.spec, field);
    }
    apply_rule(field);
  }
}

void KeepRuleMatcher::apply_field_keeps(const DexClass* cls) {
  if (m_compiled_members == nullptr) {
    return;
  }
  for (const auto& field_matcher : m_compiled_members->fields) {
    keep_fields(cls->get_ifields(), field_matcher);
    keep_fields(cls->get_sfields(), field_matcher);
  }
}

template <class Container>
void KeepRuleMatcher::keep_methods(const CompiledMemberSpec& method_matcher,
                                   const Container& methods) {
  for (DexMethod* method : methods) {
    if (method_matcher.matches_method(method)) {
      bool could_delete = can_delete(method);
      switch (m_rule_type) {
      case RuleType::KEEP:
      case RuleType::KEEP_NATIVE: {
        apply_keep_modifiers(m_keep_rule, method);
        break;
      }
      case RuleType::ASSUME_NO_SIDE_EFFECTS:
      case RuleType::ASSUME_VALUES:
        apply_assume_method_return_value(*method_matcher.spec, method);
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

void KeepRuleMatcher::apply_method_keeps(const DexClass* cls) {
  if (m_compiled_members == nullptr) {
    return;
  }
  for (const auto& method_matcher : m_compiled_members->methods) {
    keep_methods(method_matcher, cls->get_vmethods());
    keep_methods(method_matcher, cls->get_dmethods());
  }
}

// Once a match has been made against a class i.e. the class name
// matches, the annotations match, the extends clause matches and the
// access modifier filters match, apply the class-level keep control bits.
//
// This function runs concurrently for different rules; see `ClassLocks` for
// how it writes the keep state of each class it reaches.
void KeepRuleMatcher::apply_class_match(DexClass* cls) {
  switch (m_rule_type) {
  case RuleType::WHY_ARE_YOU_KEEPING: {
    auto lock = m_class_locks.lock(cls);
    cls->rstate.set_whyareyoukeeping();
    break;
  }
  case RuleType::KEEP:
  case RuleType::KEEP_NATIVE: {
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
        TRACE(
            PGR, 2, "whyareyoukeeping Class %s kept by %s",
            java_names::internal_to_external(cls->get_deobfuscated_name().str())
                .c_str(),
            show_keep(m_keep_rule).c_str());
      }
    }
    break;
  }
  case RuleType::ASSUME_NO_SIDE_EFFECTS:
  case RuleType::ASSUME_VALUES:
    ++m_class_matches;
    break;
  }
}

void KeepRuleMatcher::apply_member_matches(DexClass* cls) {
  {
    auto lock = m_class_locks.lock(cls);
    apply_field_keeps(cls);
    apply_method_keeps(cls);
  }
  if (rule_type_is_keep(m_rule_type)) {
    keep_descriptor_classes();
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

std::vector<RuleClassMatches> ProguardMatcher::collect_class_matches(
    KeepSpecSet::iterator keep_rules_begin,
    KeepSpecSet::iterator keep_rules_end,
    RuleType rule_type,
    bool process_external) {
  const auto num_rules =
      static_cast<size_t>(std::distance(keep_rules_begin, keep_rules_end));
  std::vector<RuleClassMatches> results(num_rules);
  for (size_t r = 0; r < num_rules; ++r) {
    results[r].spec = *(keep_rules_begin + static_cast<ptrdiff_t>(r));
  }

  const bool walk_superclasses = rule_type_is_keep(rule_type);
  auto matches_class_and_condition = [process_external,
                                      rule_type](ClassMatcher& class_match,
                                                 RuleClassMatches& entry,
                                                 DexClass* cls) -> bool {
    // Skip external classes unless requested.
    if (cls == nullptr || (!process_external && cls->is_external())) {
      return false;
    }
    if (!class_match.match(cls)) {
      return false;
    }
    if (rule_type_is_keep(rule_type) && entry.spec->mark_conditionally) {
      return check_mark_conditionally(*entry.spec, entry.members(), cls);
    }
    return true;
  };

  // Slow wildcard rules scan every class in parallel, writing only to their
  // own `RuleClassMatches::direct_classes` slot (no locks on ReferencedState).
  auto wq = workqueue_foreach<size_t>([&](size_t r) {
    auto& entry = results[r];
    ClassMatcher class_match(*entry.spec, &m_matching_strings_cache);
    const uint32_t limit = process_external ? m_class_index.num_scope_classes
                                            : m_class_index.num_app_classes;
    for (uint32_t idx = 0; idx < limit; ++idx) {
      if (matches_class_and_condition(class_match, entry,
                                      m_class_index.all_classes[idx])) {
        entry.direct_classes.push_back(idx);
      }
    }
  });

  for (size_t r = 0; r < num_rules; ++r) {
    auto& entry = results[r];
    const auto& keep_rule = *entry.spec;

    if (is_unconditional_blanket_rule(keep_rule)) {
      entry.is_unconditional_blanket = true;
      entry.run_parallel = true;
      continue;
    }

    ClassMatcher class_match(keep_rule, &m_matching_strings_cache);

    bool has_negation = std::any_of(keep_rule.class_spec.classNames.begin(),
                                    keep_rule.class_spec.classNames.end(),
                                    [](const auto& v) { return v.negated; });

    if (!has_negation) {
      bool class_with_wildcard = false;
      for (const auto& className : keep_rule.class_spec.classNames) {
        if (classname_contains_wildcard(className.name)) {
          class_with_wildcard = true;
          break;
        }
      }
      if (!class_with_wildcard) {
        // This case is very fast. Process it immediately in the main thread.
        for (const auto& className : keep_rule.class_spec.classNames) {
          DexClass* cls = find_single_class(className.name);
          if (matches_class_and_condition(class_match, entry, cls)) {
            entry.direct_classes.push_back(m_class_index.get_or_add(cls));
          }
        }
        continue;
      }

      // This is also very fast. Process it in the main thread, too.
      const auto& extendsClassName = keep_rule.class_spec.extendsClassName;
      if (!extendsClassName.empty() &&
          !classname_contains_wildcard(extendsClassName)) {
        DexClass* super = find_single_class(extendsClassName);
        if (super != nullptr) {
          auto children = get_all_children(m_hierarchy, super->get_type());
          if (matches_class_and_condition(class_match, entry, super)) {
            entry.direct_classes.push_back(m_class_index.get_or_add(super));
          }
          for (auto const* type : children) {
            auto* child = type_class(type);
            if (matches_class_and_condition(class_match, entry, child)) {
              entry.direct_classes.push_back(m_class_index.get_or_add(child));
            }
          }
        }
        continue;
      }
    }

    TRACE(PGR, 2, "Slow rule: %s", show_keep(keep_rule).c_str());
    entry.run_parallel = true;
    wq.add_item(r);
  }

  wq.run_all();

  // Deduplicate direct matches and propagate member applicability up the
  // non-external superclass chain once per rule.
  std::vector<uint32_t> direct_stamp(m_class_index.all_classes.size(), 0);
  std::vector<uint32_t> member_stamp(m_class_index.all_classes.size(), 0);
  for (size_t r = 0; r < num_rules; ++r) {
    auto& entry = results[r];
    const bool has_member_specs =
        !entry.spec->class_spec.fieldSpecifications.empty() ||
        !entry.spec->class_spec.methodSpecifications.empty();
    if (entry.is_unconditional_blanket) {
      if (has_member_specs) {
        entry.members();
      }
      continue;
    }
    if (entry.direct_classes.empty()) {
      continue;
    }
    const auto stamp = static_cast<uint32_t>(r + 1);
    std::vector<uint32_t> unique_direct;
    unique_direct.reserve(entry.direct_classes.size());
    for (uint32_t idx : entry.direct_classes) {
      if (direct_stamp[idx] != stamp) {
        direct_stamp[idx] = stamp;
        unique_direct.push_back(idx);
      }
    }
    entry.direct_classes = std::move(unique_direct);

    if (!has_member_specs) {
      continue;
    }
    entry.members();
    if (!walk_superclasses) {
      entry.member_classes = entry.direct_classes;
      continue;
    }
    entry.member_classes.reserve(entry.direct_classes.size());
    for (uint32_t start_idx : entry.direct_classes) {
      int32_t cur = static_cast<int32_t>(start_idx);
      while (cur >= 0) {
        if (member_stamp[cur] == stamp) {
          break;
        }
        member_stamp[cur] = stamp;
        entry.member_classes.push_back(static_cast<uint32_t>(cur));
        cur = m_class_index.super_idx[cur];
      }
    }
  }

  return results;
}

void ProguardMatcher::process_keep(KeepSpecSet::iterator keep_rules_begin,
                                   KeepSpecSet::iterator keep_rules_end,
                                   RuleType rule_type,
                                   bool process_external) {
  Timer t("Process keep for " + to_string(rule_type));

  auto matches = collect_class_matches(keep_rules_begin, keep_rules_end,
                                       rule_type, process_external);

  ClassLocks class_locks;
  const uint32_t blanket_limit = process_external
                                     ? m_class_index.num_scope_classes
                                     : m_class_index.num_app_classes;

  auto apply_entry = [&](const RuleClassMatches& entry) {
    const CompiledMemberSpecs* compiled =
        entry.compiled_members ? &*entry.compiled_members : nullptr;
    KeepRuleMatcher rule_matcher(rule_type, *entry.spec, compiled, class_locks);
    if (entry.is_unconditional_blanket) {
      for (uint32_t idx = 0; idx < blanket_limit; ++idx) {
        auto* cls = m_class_index.all_classes[idx];
        rule_matcher.apply_class_match(cls);
        if (compiled != nullptr) {
          rule_matcher.apply_member_matches(cls);
        }
      }
      // If any out-of-scope non-external superclass exists for an app class,
      // apply member matches there too.
      if (rule_type_is_keep(rule_type) && compiled != nullptr) {
        for (uint32_t idx = m_class_index.num_scope_classes;
             idx < m_class_index.num_scope_and_super_classes;
             ++idx) {
          rule_matcher.apply_member_matches(m_class_index.all_classes[idx]);
        }
      }
    } else {
      for (uint32_t idx : entry.direct_classes) {
        rule_matcher.apply_class_match(m_class_index.all_classes[idx]);
      }
      for (uint32_t idx : entry.member_classes) {
        rule_matcher.apply_member_matches(m_class_index.all_classes[idx]);
      }
    }
    classify_rules(rule_matcher, rule_type, entry.spec);
  };

  auto wq =
      workqueue_foreach<size_t>([&](size_t r) { apply_entry(matches[r]); });
  for (size_t r = 0; r < matches.size(); ++r) {
    if (matches[r].run_parallel) {
      wq.add_item(r);
    } else {
      apply_entry(matches[r]);
    }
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
  std::vector<CompiledMemberSpecs> compiled_effects;
  compiled_effects.reserve(effects.size());
  for (const auto& effect : effects) {
    compiled_effects.emplace_back(effect->class_spec, bound_types);
  }
  constexpr size_t CHUNK = 4096;
  auto scan = [&](size_t chunk) {
    std::vector<std::unique_ptr<ClassMatcher>> class_matchers(effects.size());
    std::vector<std::unique_ptr<KeepRuleMatcher>> rule_matchers(effects.size());
    auto apply = [&](DexClass* cls, size_t group) {
      if (!class_matchers[group]) {
        class_matchers[group] = std::make_unique<ClassMatcher>(
            *effects[group], &m_matching_strings_cache);
        rule_matchers[group] = std::make_unique<KeepRuleMatcher>(
            RuleType::KEEP, *effects[group], &compiled_effects[group],
            class_locks, origin);
      }
      if (!class_matchers[group]->match(cls)) {
        return;
      }
      if (effects[group]->mark_conditionally &&
          !check_mark_conditionally(*effects[group], compiled_effects[group],
                                    cls)) {
        return;
      }
      rule_matchers[group]->apply_class_match(cls);
      if (compiled_effects[group].empty()) {
        return;
      }
      DexClass* class_to_mark = cls;
      while (class_to_mark != nullptr && !class_to_mark->is_external()) {
        rule_matchers[group]->apply_member_matches(class_to_mark);
        auto* typ = class_to_mark->get_super_class();
        if (typ == nullptr) {
          break;
        }
        class_to_mark = type_class(typ);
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

namespace detail {

namespace {

template <class DexEntity>
bool resolve_keep_matches(DexEntity* entity,
                          const std::vector<KeepMatch>& keeps,
                          bool forbid_obfuscation) {
  if (keeps.empty()) {
    return false;
  }
  const bool was_deletable = can_delete(entity);
  const bool had_keep = impl::KeepState::has_keep(entity);
  bool allow_shrinking = !had_keep || impl::KeepState::allowshrinking(entity);
  bool allow_obfuscation =
      (!had_keep || impl::KeepState::allowobfuscation(entity)) &&
      !forbid_obfuscation;
  bool any_includedescriptorclasses = false;
  bool any_regular_root = false;

  for (const auto& match : keeps) {
    always_assert(match.spec != nullptr);
    const KeepSpec& spec = *match.spec;
    if (!spec.allowshrinking) {
      allow_shrinking = false;
      if (!match.is_blanket_native) {
        any_regular_root = true;
      }
    }
    if (!spec.allowobfuscation) {
      allow_obfuscation = false;
    }
    if (match.source == KeepMatchSource::Direct &&
        spec.includedescriptorclasses) {
      any_includedescriptorclasses = true;
    }
  }

  if (allow_shrinking) {
    impl::KeepState::set_allowshrinking(entity);
  } else {
    impl::KeepState::unset_allowshrinking(entity);
  }
  if (allow_obfuscation) {
    impl::KeepState::set_allowobfuscation(entity);
  } else {
    impl::KeepState::unset_allowobfuscation(entity);
  }
  if (any_includedescriptorclasses) {
    impl::KeepState::set_includedescriptorclasses(entity);
  }

  for (const auto& match : keeps) {
    impl::KeepState::set_has_keep(
        entity, (match.origin != nullptr) ? match.origin : match.spec);
  }

  return was_deletable && !can_delete(entity) && !any_regular_root;
}

template <class SetFn, class UnsetFn>
void resolve_assume_values(const std::vector<AssumeValueMatch>& assume_values,
                           const DexType* value_type,
                           SetFn&& set_fn,
                           UnsetFn&& unset_fn) {
  if (assume_values.empty()) {
    return;
  }
  std::vector<const AssumeValueMatch*> ordered;
  ordered.reserve(assume_values.size());
  for (const auto& entry : assume_values) {
    ordered.push_back(&entry);
  }
  std::stable_sort(ordered.begin(), ordered.end(),
                   [](const AssumeValueMatch* a, const AssumeValueMatch* b) {
                     return a->order < b->order;
                   });

  std::optional<AssumeReturnValue> resolved;
  for (const auto* entry : ordered) {
    switch (entry->value.value_type) {
    case AssumeReturnValue::ValueBool:
      always_assert(type::is_boolean(value_type));
      if (!resolved) {
        resolved = entry->value;
      }
      break;
    case AssumeReturnValue::ValueNull:
      // A primitive or void member cannot hold null; the rule gives it no
      // value (clearing any earlier assumed value).
      if (type::is_object(value_type)) {
        if (!resolved) {
          resolved = entry->value;
        }
      } else {
        resolved.reset();
      }
      break;
    case AssumeReturnValue::ValueNone:
      resolved.reset();
      break;
    }
  }
  if (resolved) {
    set_fn(*resolved);
  } else {
    unset_fn();
  }
}

} // namespace

void resolve_class_matches(DexClass* cls, const ClassMatchSet& matches) {
  if (matches.whyareyoukeeping) {
    cls->rstate.set_whyareyoukeeping();
  }
  if (resolve_keep_matches(cls, matches.keeps,
                           /* forbid_obfuscation */ false)) {
    g_redex->blanket_native_root_classes.insert(cls);
  }
  if (cls->rstate.report_whyareyoukeeping()) {
    for (const auto& match : matches.keeps) {
      if (match.source == KeepMatchSource::Descriptor) {
        TRACE(PGR, 2, "whyareyoukeeping %s kept by %s", SHOW(cls),
              show_keep(*match.spec).c_str());
      } else {
        TRACE(
            PGR, 2, "whyareyoukeeping Class %s kept by %s",
            java_names::internal_to_external(cls->get_deobfuscated_name().str())
                .c_str(),
            show_keep(*match.spec).c_str());
      }
    }
  }
  if (matches.keep_annotation) {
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

void resolve_field_matches(DexField* field, const MemberMatchSet& matches) {
  if (matches.whyareyoukeeping) {
    field->rstate.set_whyareyoukeeping();
  }
  resolve_keep_matches(field, matches.keeps, /* forbid_obfuscation */ false);
  if (field->rstate.report_whyareyoukeeping()) {
    for (const auto& match : matches.keeps) {
      TRACE(PGR, 2, "whyareyoukeeping %s kept by %s", SHOW(field),
            show_keep(*match.spec).c_str());
    }
  }
  if (matches.assume_no_side_effects) {
    field->rstate.set_assumenosideeffects();
  }
  resolve_assume_values(
      matches.assume_values,
      field->get_type(),
      [field](AssumeReturnValue& val) { g_redex->set_field_value(field, val); },
      [field]() { g_redex->unset_field_value(field); });
}

void resolve_method_matches(DexMethod* method, const MemberMatchSet& matches) {
  if (matches.whyareyoukeeping) {
    method->rstate.set_whyareyoukeeping();
  }
  const bool is_init = method->get_name()->str() == "<init>";
  if (resolve_keep_matches(method, matches.keeps,
                           /* forbid_obfuscation */ is_init)) {
    g_redex->blanket_native_root_methods.insert(method);
  }
  if (method->rstate.report_whyareyoukeeping()) {
    for (const auto& match : matches.keeps) {
      TRACE(PGR, 2, "whyareyoukeeping %s kept by %s", SHOW(method),
            show_keep(*match.spec).c_str());
    }
  }
  if (matches.assume_no_side_effects) {
    method->rstate.set_assumenosideeffects();
  }
  resolve_assume_values(
      matches.assume_values,
      method->get_proto()->get_rtype(),
      [method](AssumeReturnValue& val) {
        g_redex->set_return_value(method, val);
      },
      [method]() { g_redex->unset_return_value(method); });
}

} // namespace detail

} // namespace keep_rules
