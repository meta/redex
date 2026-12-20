/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <boost/regex.hpp>
#include <fstream>
#include <iostream>
#include <memory>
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

bool rule_type_is_assume(RuleType rule_type) {
  return rule_type == RuleType::ASSUME_NO_SIDE_EFFECTS ||
         rule_type == RuleType::ASSUME_VALUES;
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

/*
 * Result of Stage 1 (class-level matching and superclass propagation) for one
 * ProGuard rule across all rule kinds (including evaluated `-if` consequents).
 */
struct IndexedRule {
  uint32_t idx{0};
  RuleType rule_type{RuleType::KEEP};
  const KeepSpec* spec{nullptr};
  // Persistent KeepSpec pointer recorded in keep reasons and used/unused
  // rule reports; equals `spec` for ordinary rules, or the source conditional
  // rule's `keep_spec` for temporary resolved conditional effects.
  const KeepSpec* origin{nullptr};
  // Additional conditional source origins sharing a deduplicated constant
  // effect so used/unused reports retain every source rule.
  std::vector<const KeepSpec*> extra_origins;
  // Owned temporary resolved effect and optional bound member types for
  // conditional `-if` rules (kept alive through Stage 3).
  std::unique_ptr<KeepSpec> owned_spec;
  std::unique_ptr<conditional::BoundMemberTypes> owned_bound_types;
  bool process_external{false};
  // Monotonic configuration order offset for assume-value member specs.
  size_t assume_field_order_base{0};
  size_t assume_method_order_base{0};
  bool is_unconditional_blanket{false};
  // When true, `candidate_classes` holds pre-selected class indices produced
  // by conditional rule evaluation; Stage 1 filters only those candidates
  // through `ClassMatcher` and `check_mark_conditionally`.
  bool has_preselected_candidates{false};
  std::vector<uint32_t> candidate_classes;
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
      compiled_members.emplace(spec->class_spec, owned_bound_types.get());
    }
    return *compiled_members;
  }
};

struct DescriptorHit {
  DexClass* cls{nullptr};
  uint32_t rule_idx{0};
};

struct AppendDescriptorHits {
  void operator()(std::vector<DescriptorHit>& src,
                  std::vector<DescriptorHit>* dst) const {
    dst->insert(dst->end(), src.begin(), src.end());
  }
};

/*
 * Matches all ProGuard rules (including evaluated `-if` conditional rules) in
 * three lock-free stages:
 *   1. Class-level matching and non-external superclass propagation
 *      (read-only over IR).
 *   2. Per-class parallel member matching, single-point member resolution
 *      (`detail::resolve_field_matches` / `detail::resolve_method_matches`),
 *      and collection of `includedescriptorclasses` hits.
 *   3. Per-class parallel single-point class resolution
 *      (`detail::resolve_class_matches`), combining direct matches, descriptor
 *      class matches, and annotation class keeping.
 */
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

  void process_proguard_rules(const ProguardConfiguration& pg_config,
                              bool keep_all_annotation_classes);

  DexClass* find_single_class(const std::string& descriptor) const;

  ProguardRuleRecorder steal_recorder() { return std::move(m_recorder); }

 private:
  void append_conditional_effects_for_names(
      std::vector<std::unique_ptr<KeepSpec>>& effects,
      const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names,
      const std::vector<size_t>& groups,
      const KeepSpec* origin,
      std::vector<IndexedRule>& rules);
  void append_conditional_rules(const ProguardConfiguration& pg_config,
                                std::vector<IndexedRule>& rules);
  std::vector<IndexedRule> build_rule_table(
      const ProguardConfiguration& pg_config);
  void collect_class_matches(std::vector<IndexedRule>& rules);

  const ProguardMap& m_pg_map;
  const Scope& m_classes;
  const Scope& m_external_classes;
  ScopeClassIndex m_class_index;
  ClassHierarchy m_hierarchy;
  ProguardRuleRecorder m_recorder;
  MatchingStringsCache m_matching_strings_cache;
};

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

void ProguardMatcher::append_conditional_effects_for_names(
    std::vector<std::unique_ptr<KeepSpec>>& effects,
    const std::vector<std::vector<ClassSpecification::ClassNameSpec>>& names,
    const std::vector<size_t>& groups,
    const KeepSpec* origin,
    std::vector<IndexedRule>& rules) {
  std::vector<std::vector<uint32_t>> per_group(effects.size());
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
    constexpr size_t CHUNK = 4096;
    const size_t num_app = m_class_index.num_app_classes;
    const size_t chunks = (num_app + CHUNK - 1) / CHUNK;
    std::vector<std::vector<std::vector<uint32_t>>> chunk_hits(
        chunks, std::vector<std::vector<uint32_t>>(effects.size()));
    auto scan = [&](size_t chunk) {
      auto& local = chunk_hits[chunk];
      const size_t begin = chunk * CHUNK;
      const size_t end = std::min((chunk + 1) * CHUNK, num_app);
      for (size_t idx = begin; idx < end; ++idx) {
        DexClass* cls = m_class_index.all_classes.at(idx);
        if (cls->is_external()) {
          continue;
        }
        std::set<size_t> applied;
        for (auto binding : matcher.match(cls->get_deobfuscated_name().str())) {
          size_t g = groups[binding];
          if (applied.insert(g).second) {
            local.at(g).push_back(static_cast<uint32_t>(idx));
          }
        }
      }
    };
    if (chunks < 2) {
      if (chunks != 0u) {
        scan(0);
      }
    } else {
      workqueue_run_for<size_t>(0, chunks, scan);
    }
    for (auto& local : chunk_hits) {
      for (size_t g = 0; g < effects.size(); ++g) {
        per_group[g].insert(per_group[g].end(), local[g].begin(),
                            local[g].end());
      }
    }
  } else {
    for (size_t i = 0; i < names.size(); ++i) {
      for (const auto& name : names[i]) {
        auto* cls = find_single_class(name.name);
        if (cls == nullptr || cls->is_external()) {
          continue;
        }
        per_group[groups[i]].push_back(m_class_index.get_or_add(cls));
      }
    }
  }

  for (size_t g = 0; g < effects.size(); ++g) {
    IndexedRule entry;
    entry.idx = static_cast<uint32_t>(rules.size());
    entry.rule_type = RuleType::KEEP;
    entry.owned_spec = std::move(effects[g]);
    entry.spec = entry.owned_spec.get();
    entry.origin = origin;
    entry.process_external = false;
    entry.has_preselected_candidates = true;
    entry.candidate_classes = std::move(per_group[g]);
    rules.push_back(std::move(entry));
  }
}

void ProguardMatcher::append_conditional_rules(
    const ProguardConfiguration& pg_config, std::vector<IndexedRule>& rules) {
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
  UnorderedMap<const KeepSpec*, uint32_t, ResolvedEffectHash,
               ResolvedEffectEqual>
      fired_constant;
  // Activation uses presence in the input scope, including dead triggers.
  // Bindings use R8 source numbering and external type names; ... has no index.
  for (const auto& rule : pg_config.conditional_rules) {
    const auto* origin = rule.keep_spec.get();
    auto [bindings, exceeded] =
        rule.condition().match(index, rule.keep_template().constant(),
                               &rule.keep_template().used_captures());
    auto class_capture = rule.condition().class_capture();
    if (exceeded) {
      ++m_recorder.conditional_binding_limit_rules;
      std::cerr << "Warning: conditional ProGuard binding limit exceeded at "
                << rule.keep_spec->source_filename << ':'
                << rule.keep_spec->source_line
                << "; applying conservative keep: "
                << show_keep(*rule.keep_spec) << '\n';
      std::vector<std::unique_ptr<KeepSpec>> effects;
      effects.push_back(rule.keep_template().conservative());
      auto names =
          std::exchange(effects[0]->class_spec.classNames, {{"*", false}});
      m_recorder.conditional_effects += effects.size();
      append_conditional_effects_for_names(effects, {names}, {0}, origin,
                                           rules);
    } else if (bindings.empty()) {
      m_recorder.unused_keep_rules.insert(origin);
    } else if (rule.keep_template().constant()) {
      auto [it, inserted] =
          fired_constant.emplace(origin, static_cast<uint32_t>(rules.size()));
      if (inserted) {
        IndexedRule entry;
        entry.idx = static_cast<uint32_t>(rules.size());
        entry.rule_type = RuleType::KEEP;
        entry.spec = origin;
        entry.origin = origin;
        entry.process_external = false;
        rules.push_back(std::move(entry));
        ++m_recorder.conditional_effects;
      } else {
        rules.at(it->second).extra_origins.push_back(origin);
      }
    } else if (class_capture &&
               rule.keep_template().targets_matched_classes(*class_capture)) {
      auto effect = rule.keep_template().resolve(bindings.front().captures);
      effect->class_spec.classNames = {{"*", false}};
      IndexedRule entry;
      entry.idx = static_cast<uint32_t>(rules.size());
      entry.rule_type = RuleType::KEEP;
      entry.owned_spec = std::move(effect);
      entry.spec = entry.owned_spec.get();
      entry.origin = origin;
      entry.process_external = false;
      entry.has_preselected_candidates = true;
      entry.candidate_classes.reserve(bindings.size());
      for (const auto& binding : bindings) {
        if (!binding.cls->is_external()) {
          entry.candidate_classes.push_back(
              m_class_index.get_or_add(binding.cls));
        }
      }
      rules.push_back(std::move(entry));
      ++m_recorder.conditional_effects;
    } else if (auto bound_types =
                   rule.keep_template().bind_member_types(bindings)) {
      auto effect = rule.keep_template().resolve(bindings.front().captures);
      auto& spec = effect->class_spec;
      if (bound_types->method) {
        spec.methodSpecifications[bound_types->index].descriptor = "(...)***";
      } else {
        spec.fieldSpecifications[bound_types->index].descriptor = "***";
      }
      ++m_recorder.conditional_class_scans;
      IndexedRule entry;
      entry.idx = static_cast<uint32_t>(rules.size());
      entry.rule_type = RuleType::KEEP;
      entry.owned_spec = std::move(effect);
      entry.spec = entry.owned_spec.get();
      entry.origin = origin;
      entry.owned_bound_types = std::make_unique<conditional::BoundMemberTypes>(
          std::move(*bound_types));
      entry.process_external = false;
      rules.push_back(std::move(entry));
      ++m_recorder.conditional_effects;
    } else {
      std::vector<std::unique_ptr<KeepSpec>> effects;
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
      m_recorder.conditional_effects += effects.size();
      append_conditional_effects_for_names(effects, names, groups, origin,
                                           rules);
    }
  }
}

std::vector<IndexedRule> ProguardMatcher::build_rule_table(
    const ProguardConfiguration& pg_config) {
  std::vector<IndexedRule> rules;
  size_t total = pg_config.whyareyoukeeping_rules.size() +
                 pg_config.keep_rules.size() +
                 pg_config.conditional_rules.size() +
                 pg_config.assumenosideeffects_rules.size() +
                 pg_config.assumevalues_rules.size();
  rules.reserve(total);

  size_t field_order = 0;
  size_t method_order = 0;
  auto append_range = [&](KeepSpecSet::iterator begin,
                          KeepSpecSet::iterator end,
                          RuleType rule_type,
                          bool process_external) {
    for (auto it = begin; it != end; ++it) {
      IndexedRule entry;
      entry.idx = static_cast<uint32_t>(rules.size());
      entry.rule_type = rule_type;
      entry.spec = *it;
      entry.origin = *it;
      entry.process_external = process_external;
      if (rule_type_is_assume(rule_type)) {
        entry.assume_field_order_base = field_order;
        entry.assume_method_order_base = method_order;
        field_order += entry.spec->class_spec.fieldSpecifications.size();
        method_order += entry.spec->class_spec.methodSpecifications.size();
      }
      rules.push_back(std::move(entry));
    }
  };

  append_range(pg_config.whyareyoukeeping_rules.begin(),
               pg_config.whyareyoukeeping_rules.end(),
               RuleType::WHY_ARE_YOU_KEEPING, /* process_external */ false);

  auto keep_rules_native_begin =
      pg_config.keep_rules_native_begin.value_or(pg_config.keep_rules.end());
  append_range(pg_config.keep_rules.begin(), keep_rules_native_begin,
               RuleType::KEEP, /* process_external */ false);
  append_conditional_rules(pg_config, rules);
  append_range(keep_rules_native_begin, pg_config.keep_rules.end(),
               RuleType::KEEP_NATIVE, /* process_external */ false);

  append_range(pg_config.assumenosideeffects_rules.begin(),
               pg_config.assumenosideeffects_rules.end(),
               RuleType::ASSUME_NO_SIDE_EFFECTS, /* process_external */ true);
  append_range(pg_config.assumevalues_rules.begin(),
               pg_config.assumevalues_rules.end(), RuleType::ASSUME_VALUES,
               /* process_external */ true);

  return rules;
}

void ProguardMatcher::collect_class_matches(std::vector<IndexedRule>& rules) {
  Timer t("Collect class-level ProGuard matches");

  auto matches_class_and_condition =
      [](ClassMatcher& class_match, IndexedRule& entry, DexClass* cls) -> bool {
    // Skip external classes unless requested.
    if (cls == nullptr || (!entry.process_external && cls->is_external())) {
      return false;
    }
    if (!class_match.match(cls)) {
      return false;
    }
    if (rule_type_is_keep(entry.rule_type) && entry.spec->mark_conditionally) {
      return check_mark_conditionally(*entry.spec, entry.members(), cls);
    }
    return true;
  };

  // Slow wildcard rules (and large conditional candidate sets) scan eligible
  // classes in parallel, writing only to their own
  // `IndexedRule::direct_classes` slot (no locks on ReferencedState).
  auto wq = workqueue_foreach<size_t>([&](size_t r) {
    auto& entry = rules[r];
    ClassMatcher class_match(*entry.spec, &m_matching_strings_cache);
    if (entry.has_preselected_candidates) {
      for (uint32_t idx : entry.candidate_classes) {
        if (matches_class_and_condition(class_match, entry,
                                        m_class_index.all_classes.at(idx))) {
          entry.direct_classes.push_back(idx);
        }
      }
      return;
    }
    const uint32_t limit = entry.process_external
                               ? m_class_index.num_scope_classes
                               : m_class_index.num_app_classes;
    for (uint32_t idx = 0; idx < limit; ++idx) {
      if (matches_class_and_condition(class_match, entry,
                                      m_class_index.all_classes.at(idx))) {
        entry.direct_classes.push_back(idx);
      }
    }
  });

  for (size_t r = 0; r < rules.size(); ++r) {
    auto& entry = rules[r];
    const auto& keep_rule = *entry.spec;

    if (entry.has_preselected_candidates) {
      if (entry.candidate_classes.empty()) {
        continue;
      }
      if (entry.candidate_classes.size() >= 4096) {
        wq.add_item(r);
      } else {
        ClassMatcher class_match(keep_rule, &m_matching_strings_cache);
        for (uint32_t idx : entry.candidate_classes) {
          if (matches_class_and_condition(class_match, entry,
                                          m_class_index.all_classes.at(idx))) {
            entry.direct_classes.push_back(idx);
          }
        }
      }
      continue;
    }

    if (is_unconditional_blanket_rule(keep_rule)) {
      entry.is_unconditional_blanket = true;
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
    wq.add_item(r);
  }

  wq.run_all();

  // Deduplicate direct matches and propagate member applicability up the
  // non-external superclass chain once per rule.
  std::vector<uint32_t> direct_stamp(m_class_index.all_classes.size(), 0);
  std::vector<uint32_t> member_stamp(m_class_index.all_classes.size(), 0);
  for (size_t r = 0; r < rules.size(); ++r) {
    auto& entry = rules[r];
    const bool has_member_specs =
        !entry.spec->class_spec.fieldSpecifications.empty() ||
        !entry.spec->class_spec.methodSpecifications.empty();
    const bool has_any_class_match =
        entry.is_unconditional_blanket
            ? ((entry.process_external ? m_class_index.num_scope_classes
                                       : m_class_index.num_app_classes) > 0)
            : !entry.direct_classes.empty();
    if (has_any_class_match && rule_type_is_keep(entry.rule_type) &&
        entry.spec->allowoptimization) {
      std::cerr << "WARNING: 'allowoptimization' keep modifier is NOT "
                   "implemented: "
                << show_keep(*entry.spec) << '\n';
    }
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
    if (!rule_type_is_keep(entry.rule_type)) {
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
}

void ProguardMatcher::process_proguard_rules(
    const ProguardConfiguration& pg_config, bool keep_all_annotation_classes) {
  auto rules = build_rule_table(pg_config);
  collect_class_matches(rules);

  const size_t num_rules = rules.size();
  auto rule_used = std::make_unique<std::atomic<uint8_t>[]>(num_rules);
  for (size_t r = 0; r < num_rules; ++r) {
    rule_used[r].store(0, std::memory_order_relaxed);
  }
  auto mark_rule_used = [&](uint32_t r) {
    if (rule_used[r].load(std::memory_order_relaxed) == 0) {
      rule_used[r].store(1, std::memory_order_relaxed);
    }
  };

  // Scatter per-rule class matches into per-class rule lists (keeping
  // unconditional blanket rules out of per-class lists).
  const size_t initial_num_classes = m_class_index.all_classes.size();
  std::vector<std::vector<uint32_t>> class_direct_rules(initial_num_classes);
  std::vector<std::vector<uint32_t>> class_member_rules(initial_num_classes);
  std::vector<uint32_t> blanket_app_direct_rules;
  std::vector<uint32_t> blanket_app_member_rules;
  std::vector<uint32_t> blanket_all_member_rules;

  for (uint32_t r = 0; r < num_rules; ++r) {
    const auto& entry = rules[r];
    const bool keeps_class =
        entry.rule_type == RuleType::WHY_ARE_YOU_KEEPING ||
        (rule_type_is_keep(entry.rule_type) &&
         (entry.spec->mark_classes || entry.spec->mark_conditionally));
    const bool has_members = entry.compiled_members.has_value();

    if (entry.is_unconditional_blanket) {
      if (keeps_class && m_class_index.num_app_classes > 0) {
        blanket_app_direct_rules.push_back(r);
        if (entry.rule_type == RuleType::KEEP) {
          mark_rule_used(r);
        }
      }
      if (rule_type_is_assume(entry.rule_type) &&
          m_class_index.num_scope_classes > 0) {
        mark_rule_used(r);
      }
      if (has_members) {
        if (entry.process_external) {
          blanket_all_member_rules.push_back(r);
        } else {
          blanket_app_member_rules.push_back(r);
        }
      }
      continue;
    }

    if (!entry.direct_classes.empty()) {
      if (keeps_class) {
        for (uint32_t cls_idx : entry.direct_classes) {
          class_direct_rules[cls_idx].push_back(r);
        }
        if (entry.rule_type == RuleType::KEEP) {
          mark_rule_used(r);
        }
      }
      if (rule_type_is_assume(entry.rule_type)) {
        mark_rule_used(r);
      }
    }
    for (uint32_t cls_idx : entry.member_classes) {
      class_member_rules[cls_idx].push_back(r);
    }
  }

  // Stage 2: per-class lock-free member matching, single-point member
  // resolution, and descriptor-class collection.
  std::vector<DescriptorHit> descriptor_hits;
  {
    Timer t("Resolve member ProGuard matches");
    std::vector<uint32_t> member_work;
    member_work.reserve(initial_num_classes);
    for (uint32_t cls_idx = 0; cls_idx < initial_num_classes; ++cls_idx) {
      const bool gets_blanket_app =
          !blanket_app_member_rules.empty() &&
          (cls_idx < m_class_index.num_app_classes ||
           (cls_idx >= m_class_index.num_scope_classes &&
            cls_idx < m_class_index.num_scope_and_super_classes));
      const bool gets_blanket_all = !blanket_all_member_rules.empty() &&
                                    cls_idx < m_class_index.num_scope_classes;
      if (!class_member_rules[cls_idx].empty() || gets_blanket_app ||
          gets_blanket_all) {
        member_work.push_back(cls_idx);
      }
    }

    descriptor_hits = workqueue_reduce<uint32_t, std::vector<DescriptorHit>,
                                       AppendDescriptorHits>(
        [&](uint32_t cls_idx, std::vector<DescriptorHit>& local_descriptors) {
          // `const DexClass*` so `get_{v,d}methods`/`get_{i,s}fields` permit
          // external classes matched by `-assumenosideeffects`/`-assumevalues`.
          const DexClass* cls = m_class_index.all_classes[cls_idx];
          std::vector<uint32_t> applicable;
          applicable.reserve(class_member_rules[cls_idx].size() +
                             blanket_app_member_rules.size() +
                             blanket_all_member_rules.size());
          applicable.insert(applicable.end(),
                            class_member_rules[cls_idx].begin(),
                            class_member_rules[cls_idx].end());
          if (cls_idx < m_class_index.num_app_classes ||
              (cls_idx >= m_class_index.num_scope_classes &&
               cls_idx < m_class_index.num_scope_and_super_classes)) {
            applicable.insert(applicable.end(),
                              blanket_app_member_rules.begin(),
                              blanket_app_member_rules.end());
          }
          if (cls_idx < m_class_index.num_scope_classes) {
            applicable.insert(applicable.end(),
                              blanket_all_member_rules.begin(),
                              blanket_all_member_rules.end());
          }
          std::sort(applicable.begin(), applicable.end());

          std::vector<const DexType*> desc_types;
          auto process_field = [&](DexField* field) {
            detail::MemberMatchSet matches;
            for (uint32_t r : applicable) {
              const auto& entry = rules[r];
              const auto& field_specs = entry.compiled_members->fields;
              if (field_specs.empty()) {
                continue;
              }
              bool matched_rule = false;
              for (size_t i = 0; i < field_specs.size(); ++i) {
                if (!field_specs[i].matches_field(field)) {
                  continue;
                }
                matched_rule = true;
                if (rule_type_is_assume(entry.rule_type)) {
                  matches.assume_values.push_back(
                      {entry.assume_field_order_base + i,
                       field_specs[i].spec->return_value});
                } else {
                  break;
                }
              }
              if (!matched_rule) {
                continue;
              }
              switch (entry.rule_type) {
              case RuleType::WHY_ARE_YOU_KEEPING:
                matches.whyareyoukeeping = true;
                break;
              case RuleType::KEEP:
                mark_rule_used(r);
                [[fallthrough]];
              case RuleType::KEEP_NATIVE:
                matches.keeps.push_back(
                    {entry.spec, entry.rule_type == RuleType::KEEP_NATIVE,
                     detail::KeepMatchSource::Direct, entry.origin});
                if (entry.spec->includedescriptorclasses) {
                  desc_types.clear();
                  gather_descriptor_types(field, desc_types);
                  for (const auto* type : desc_types) {
                    if (auto* desc_cls =
                            type_class(type::get_element_type_if_array(type))) {
                      local_descriptors.push_back({desc_cls, r});
                    }
                  }
                }
                break;
              case RuleType::ASSUME_NO_SIDE_EFFECTS:
                mark_rule_used(r);
                matches.assume_no_side_effects = true;
                break;
              case RuleType::ASSUME_VALUES:
                mark_rule_used(r);
                break;
              }
            }
            if (!matches.keeps.empty() || matches.whyareyoukeeping ||
                matches.assume_no_side_effects ||
                !matches.assume_values.empty()) {
              detail::resolve_field_matches(field, matches);
            }
          };

          for (DexField* field : cls->get_ifields()) {
            process_field(field);
          }
          for (DexField* field : cls->get_sfields()) {
            process_field(field);
          }

          auto process_method = [&](DexMethod* method) {
            detail::MemberMatchSet matches;
            for (uint32_t r : applicable) {
              const auto& entry = rules[r];
              const auto& method_specs = entry.compiled_members->methods;
              if (method_specs.empty()) {
                continue;
              }
              bool matched_rule = false;
              for (size_t i = 0; i < method_specs.size(); ++i) {
                if (!method_specs[i].matches_method(method)) {
                  continue;
                }
                matched_rule = true;
                if (rule_type_is_assume(entry.rule_type)) {
                  matches.assume_values.push_back(
                      {entry.assume_method_order_base + i,
                       method_specs[i].spec->return_value});
                } else {
                  break;
                }
              }
              if (!matched_rule) {
                continue;
              }
              switch (entry.rule_type) {
              case RuleType::WHY_ARE_YOU_KEEPING:
                matches.whyareyoukeeping = true;
                break;
              case RuleType::KEEP:
                mark_rule_used(r);
                [[fallthrough]];
              case RuleType::KEEP_NATIVE:
                matches.keeps.push_back(
                    {entry.spec, entry.rule_type == RuleType::KEEP_NATIVE,
                     detail::KeepMatchSource::Direct, entry.origin});
                if (entry.spec->includedescriptorclasses) {
                  desc_types.clear();
                  gather_descriptor_types(method, desc_types);
                  for (const auto* type : desc_types) {
                    if (auto* desc_cls =
                            type_class(type::get_element_type_if_array(type))) {
                      local_descriptors.push_back({desc_cls, r});
                    }
                  }
                }
                break;
              case RuleType::ASSUME_NO_SIDE_EFFECTS:
                mark_rule_used(r);
                matches.assume_no_side_effects = true;
                break;
              case RuleType::ASSUME_VALUES:
                mark_rule_used(r);
                break;
              }
            }
            if (!matches.keeps.empty() || matches.whyareyoukeeping ||
                matches.assume_no_side_effects ||
                !matches.assume_values.empty()) {
              detail::resolve_method_matches(method, matches);
            }
          };

          for (DexMethod* method : cls->get_vmethods()) {
            process_method(method);
          }
          for (DexMethod* method : cls->get_dmethods()) {
            process_method(method);
          }
        },
        member_work);
  }

  // Stage 3: group descriptor-class matches and run per-class lock-free
  // single-point class resolution.
  {
    Timer t("Resolve class ProGuard matches");
    std::vector<std::vector<uint32_t>> class_descriptor_rules(
        m_class_index.all_classes.size());
    for (const auto& hit : descriptor_hits) {
      uint32_t cls_idx = m_class_index.get_or_add(hit.cls);
      if (cls_idx >= class_descriptor_rules.size()) {
        class_descriptor_rules.resize(m_class_index.all_classes.size());
        class_direct_rules.resize(m_class_index.all_classes.size());
      }
      class_descriptor_rules[cls_idx].push_back(hit.rule_idx);
    }

    const size_t total_classes = m_class_index.all_classes.size();
    std::vector<uint32_t> class_work;
    class_work.reserve(total_classes);
    for (uint32_t cls_idx = 0; cls_idx < total_classes; ++cls_idx) {
      auto& desc_rules = class_descriptor_rules[cls_idx];
      if (!desc_rules.empty()) {
        std::sort(desc_rules.begin(), desc_rules.end());
        desc_rules.erase(std::unique(desc_rules.begin(), desc_rules.end()),
                         desc_rules.end());
      }
      const bool is_app = cls_idx < m_class_index.num_app_classes;
      const bool gets_blanket_direct =
          is_app && !blanket_app_direct_rules.empty();
      const bool gets_anno = keep_all_annotation_classes && is_app &&
                             is_annotation(m_class_index.all_classes[cls_idx]);
      if (!class_direct_rules[cls_idx].empty() || !desc_rules.empty() ||
          gets_blanket_direct || gets_anno) {
        class_work.push_back(cls_idx);
      }
    }

    auto wq = workqueue_foreach<uint32_t>([&](uint32_t cls_idx) {
      DexClass* cls = m_class_index.all_classes[cls_idx];
      detail::ClassMatchSet matches;
      const bool is_app = cls_idx < m_class_index.num_app_classes;

      auto add_direct_rule = [&](uint32_t r) {
        const auto& entry = rules[r];
        if (entry.rule_type == RuleType::WHY_ARE_YOU_KEEPING) {
          matches.whyareyoukeeping = true;
        } else if (rule_type_is_keep(entry.rule_type)) {
          matches.keeps.push_back(
              {entry.spec, entry.rule_type == RuleType::KEEP_NATIVE,
               detail::KeepMatchSource::Direct, entry.origin});
        }
      };

      if (is_app && !blanket_app_direct_rules.empty()) {
        std::vector<uint32_t> merged;
        merged.reserve(class_direct_rules[cls_idx].size() +
                       blanket_app_direct_rules.size());
        std::merge(class_direct_rules[cls_idx].begin(),
                   class_direct_rules[cls_idx].end(),
                   blanket_app_direct_rules.begin(),
                   blanket_app_direct_rules.end(), std::back_inserter(merged));
        for (uint32_t r : merged) {
          add_direct_rule(r);
        }
      } else {
        for (uint32_t r : class_direct_rules[cls_idx]) {
          add_direct_rule(r);
        }
      }

      for (uint32_t r : class_descriptor_rules[cls_idx]) {
        const auto& entry = rules[r];
        matches.keeps.push_back(
            {entry.spec, entry.rule_type == RuleType::KEEP_NATIVE,
             detail::KeepMatchSource::Descriptor, entry.origin});
      }

      if (keep_all_annotation_classes && is_app && is_annotation(cls)) {
        matches.keep_annotation = true;
      }

      detail::resolve_class_matches(cls, matches);
    });
    for (uint32_t cls_idx : class_work) {
      wq.add_item(cls_idx);
    }
    wq.run_all();
  }

  // Record used and unused rules for reporting. Multiple conditional effects
  // can share one source `origin`, so mark an origin used if any of its
  // effects matched.
  UnorderedMap<const KeepSpec*, bool> keep_origin_used;
  for (size_t r = 0; r < num_rules; ++r) {
    const auto& entry = rules[r];
    const bool used = rule_used[r].load(std::memory_order_relaxed) != 0;
    switch (entry.rule_type) {
    case RuleType::KEEP: {
      auto record_origin = [&](const KeepSpec* orig) {
        auto [it, inserted] = keep_origin_used.emplace(orig, used);
        if (!inserted && used) {
          it->second = true;
        }
      };
      record_origin(entry.origin);
      for (const auto* extra : entry.extra_origins) {
        record_origin(extra);
      }
      break;
    }
    case RuleType::ASSUME_NO_SIDE_EFFECTS:
      if (used) {
        m_recorder.used_assumenosideeffect_rules.insert(entry.origin);
      } else {
        m_recorder.unused_assumenosideeffect_rules.insert(entry.origin);
      }
      break;
    case RuleType::ASSUME_VALUES:
      if (used) {
        m_recorder.used_assumevalues_rules.insert(entry.origin);
      } else {
        m_recorder.unused_assumevalues_rules.insert(entry.origin);
      }
      break;
    case RuleType::WHY_ARE_YOU_KEEPING:
    case RuleType::KEEP_NATIVE:
      break;
    }
  }
  for (const auto& [orig, used] : UnorderedIterable(keep_origin_used)) {
    if (used) {
      m_recorder.used_keep_rules.insert(orig);
    } else {
      m_recorder.unused_keep_rules.insert(orig);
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
  pg_matcher.process_proguard_rules(pg_config, keep_all_annotation_classes);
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
